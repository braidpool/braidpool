use crate::config::PoolNetwork;
use crate::error::StratumErrors;
use crate::template_creator::calculate_merkle_root;
use crate::utils::compute_block_hash;
use crate::{SwarmHandler, TemplateId, EXTRANONCE1_SIZE, EXTRANONCE2_SIZE, EXTRANONCE_SEPARATOR};
use bitcoin::absolute::Time;
use bitcoin::consensus::{serialize, Decodable};
use bitcoin::hashes::Hash;
use bitcoin::io::Cursor;
use bitcoin::Transaction;
use bitcoin::{block::Header as BlockHeader, BlockHash, TxMerkleNode, Txid, Witness};
use futures::{lock::Mutex, FutureExt};
use num::ToPrimitive;
use rand::RngCore;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::time::UNIX_EPOCH;
use std::{collections::HashMap, net::SocketAddr, sync::Arc};
use tokio::{
    io::{AsyncWriteExt, BufReader},
    net::{
        tcp::{OwnedReadHalf, OwnedWriteHalf},
        TcpListener,
    },
    sync::{mpsc, RwLock},
};
use tokio_stream::StreamExt;
use tokio_util::codec::{FramedRead, LinesCodec};
#[allow(unused_imports)]
use tracing::{debug, error, info, trace, warn};

pub const DISCONNECT_SIGNAL: &str = "!!!_INTERNAL_DISCONNECT_SIGNAL_!!!";
/// Bounded capacity of each miner's outbound channel.
/// Referenced at both channel-creation and queue-depth calculation sites so they stay in sync.
const DOWNSTREAM_CHANNEL_CAPACITY: usize = 1024;
const PREFIX_EXHAUSTION_WARNING_THRESHOLD: u16 = 60000;
const PREFIX_MAX_VALUE: u16 = u16::MAX; // Maximum prefix value in audit mode
const PREFIX_BYTES_SIZE: usize = 2; // Size of prefix in bytes
const COMMITMENT_SIZE: usize = 5; // Size of bead hash commitment in bytes
const DEFAULT_VERSION_ROLLING_MASK: u32 = 0x1FFFE000; // BIP 310 default mask
const UPSTREAM_EXTRANONCE1_SIZE: usize = 4; // Standard upstream extranonce1 size
const COMMITMENT_HISTORY_SIZE: usize = 5; // Number of historical commitments to track
const REGTEST_SHARE_DIFFICULTY: f64 = 0.01; // Difficulty for the regtest testing network

#[derive(Debug, Clone)]
pub struct BlockSubmissionRequest {
    /// The template ID that this submission is for
    pub template_id: TemplateId,
    /// Fully constructed block header (includes version, prevhash, merkle root, time, bits, nonce)
    pub header: BlockHeader,
    /// Complete coinbase transaction
    pub coinbase_transaction: bitcoin::Transaction,
}

/// Represents the `getblocktemplate` RPC response from Bitcoin Core.
///
/// Based on [BIP-0022](https://github.com/bitcoin/bips/blob/master/bip-0022.mediawiki) and
/// [Bitcoin Core implementation](https://github.com/bitcoin/bitcoin/blob/master/src/rpc/mining.cpp).
///
/// Contains all fields necessary for constructing a valid mining job, including
/// block version, previous block hash, transactions, coinbase data, target, and
/// various consensus limits.
#[derive(Debug, Deserialize, Serialize, Clone)]
pub struct BlockTemplate {
    pub version: bitcoin::block::Version,
    pub rules: Option<Vec<String>>,
    pub vbavailable: Option<Vec<(String, i32)>>,
    pub vbrequired: Option<u32>,
    pub previousblockhash: BlockHash,
    pub transactions: Vec<Transaction>,
    pub coinbaseaux: Option<Vec<(String, String)>>,
    pub coinbasevalue: Option<u64>,
    pub longpollid: Option<String>,
    pub target: bitcoin::Target,
    pub mintime: Option<u32>,
    pub mutable: Option<Vec<String>>,
    pub noncerange: Option<String>,
    pub sigoplimit: Option<u32>,
    pub sizelimit: Option<usize>,
    pub weightlimit: Option<bitcoin::blockdata::Weight>,
    pub curtime: u32,
    pub bits: bitcoin::CompactTarget,
    pub height: bitcoin::absolute::Height,
    pub default_witness_commitment: Option<Witness>,
}
impl Default for BlockTemplate {
    fn default() -> Self {
        Self {
            version: bitcoin::block::Version::TWO,
            rules: None,
            vbavailable: None,
            vbrequired: None,
            previousblockhash: BlockHash::all_zeros(),
            transactions: Vec::new(),
            coinbaseaux: None,
            coinbasevalue: None,
            longpollid: None,
            target: bitcoin::Target::MAX,
            mintime: None,
            mutable: None,
            noncerange: None,
            sigoplimit: None,
            sizelimit: None,
            weightlimit: None,
            curtime: 1759998900,
            bits: bitcoin::CompactTarget::from_consensus(0),
            height: bitcoin::absolute::Height::ZERO,
            default_witness_commitment: None,
        }
    }
}
#[derive(Debug, Clone)]
/// Configuration parameters for the Stratum server.
///
/// Defines network binding details, difficulty settings,
/// and optional solo mining payout address.
pub struct StratumServerConfig {
    /// Hostname or IP address to bind the Stratum server.
    pub hostname: String,
    /// Initial mining difficulty assigned to new clients as per in the `braidpool_spec.md`.
    pub start_difficulty: u64,
    /// Minimum allowed mining difficulty as per in the `braidpool_spec.md`.
    pub minimum_difficulty: u64,
    /// Optional maximum allowed mining difficulty.
    pub maximum_difficulty: Option<u64>,
    /// Optional payout address for solo mining mode.
    pub solo_address: Option<String>,
    /// Indicates audit mode.
    pub audit_mode: bool,
    /// Audit mode miner weak difficulty
    pub audit_miner_difficulty: Option<f64>,
    /// Maximum number of simultaneous downstream miner connections.
    /// New connections are rejected once this limit is reached.
    pub max_downstream_connections: usize,
}

impl Default for StratumServerConfig {
    fn default() -> Self {
        Self {
            hostname: String::from("0.0.0.0"),
            //Placeholders can be changed in default
            start_difficulty: 1,
            minimum_difficulty: 1,
            maximum_difficulty: None,
            solo_address: None,
            audit_mode: false,
            audit_miner_difficulty: None,
            max_downstream_connections: crate::MAX_DOWNSTREAM_CONNECTIONS,
        }
    }
}
/// Represents a standard `Client → Server` Stratum request.
///
/// Covers common methods such as:
/// - `mining.authorize`
/// - `mining.configure`
/// - `mining.set_difficulty`
#[derive(Clone, Serialize, Deserialize, Debug, PartialEq, Eq)]
pub struct StandardRequest {
    pub id: u64,
    pub method: String,
    pub params: serde_json::Value,
}
/// Possible responses from the Stratum server.
///
/// Encapsulates both standard JSON-RPC responses and
/// protocol-specific responses such as difficulty suggestions.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum StratumResponses {
    //For standard requests
    StandardResponse {
        std_response: StandardResponse,
    },
    //For difficulty request since it is `notified request` not necessarily and stratum supported method
    SuggestDifficultyResponse {
        suggest_difficulty_resp: SuggestDifficultyResponse,
    },
    PendingUpstreamResponse,
}
/// Response represents a Stratum response message from the server to the client
/// We use Value in result to allow for different types of responses.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StandardResponse {
    pub id: Option<u64>,
    pub result: Option<Value>,
    pub error: Option<String>,
}
impl StandardResponse {
    pub fn new_ok(id: Option<u64>, result: Value) -> Self {
        StandardResponse {
            id,
            result: Some(result),
            error: None,
        }
    }
}
///`Notfication` method responses specific to `mining.notify` and `mining.set_difficulty` responses
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JobNotificationResponse {
    pub method: String,
    pub params: serde_json::Value,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuggestDifficultyResponse {
    pub method: String,
    pub params: Vec<u64>,
}
/// Per-connection share accounting logged at disconnect.
///
/// Covers the Braidpool submit path only. Audit-mode submissions return early
/// via `validate_and_forward_upstream_share` before any counter is incremented;
/// audit-mode stats are tracked separately via the audit DAG and `MinerStatsView`.
#[derive(Debug, Default, Clone, Copy)]
pub struct ShareCounters {
    pub accepted: u64,
    pub stale: u64,
    pub invalid: u64,
}

/// Persists client-specific information for each downstream connected to the stratum service.
///
/// Populated during `mining.subscribe`, `mining.configure`, or `mining.authorize`.
#[derive(Debug, Clone)]
pub struct DownstreamClient {
    ///Authorized or not
    pub authorized: bool,
    ///Downstream miner IP
    pub downstream_ip: String,
    /// Did the mine subscribe already
    pub subscribed: bool,
    ///Diffculty suggested or not
    pub suggest_difficulty_done: bool,
    ///Configuration done so that all the phases are tracked and thus template can be supplied to downstream
    pub channel_configured: bool,
    /// The unique identifier assigned to this downstream connection/channel.
    connection_id: u32,
    /// The extranonce1 value assigned to this downstream miner.
    extranonce1: Vec<u8>,
    // Stores the extranonce commitment history for audit mode
    pub extranonce_history: VecDeque<Vec<u8>>,
    /// `extranonce1` to be sent to the Downstream in the SV1 `mining.subscribe` message response.
    //extranonce1: Vec<u8>,
    //extranonce2_size: usize,
    /// Version rolling mask bits `HexU32Be` used in case of considering SV2 for cross checking purposes
    version_rolling_mask: Option<String>,
    /// Minimum version rolling mask bits size
    version_rolling_min_bit: Option<u32>,
    /// The expected size of the extranonce2 field provided by the miner.
    extranonce2_len: usize,
    /// Unique 2-byte prefix for this miner's extranonce partitioning which is currently supported by audit mode only,
    /// although this will be appended into the extranonce1 field while sending to the miner, but we are appending
    /// this to extranonce2 while submitting to the upstream pool.
    pub extranonce2_prefix: Option<Vec<u8>>,
    /// The size of extranonce2 that the miner rolls, after prefix is subtracted
    pub miner_extranonce2_size: usize,
    /// Optional per-connection monitoring target (stricter than share/weak target).
    /// Used to sample miner health at a higher rate than the share target.
    pub monitor_target: Option<bitcoin::Target>,
    /// channel for sending valid block submissions from miners to the block submission handler.
    pub block_submission_tx: Option<mpsc::UnboundedSender<BlockSubmissionRequest>>,
    /// Indicates whether this downstream client is operating in proxy/audit mode (connected via an upstream pool).
    pub is_proxy_mode: bool,
    // Payout address used in the audit mode
    pub payout_address: Option<String>,
    // Refers to the miner difficulty in audit mode
    pub audit_miner_difficulty: Option<f64>,
    /// Network this connection mines on, deciding which block hash proof-of-work is checked against
    pub network: PoolNetwork,
    /// Accepted, stale, and invalid share counts for this connection.
    pub share_counters: ShareCounters,
}
impl DownstreamClient {
    /// A helper function to keep connection_id immutable after assignment
    pub fn connection_id(&self) -> u32 {
        self.connection_id
    }

    fn regtest_share_difficulty(&self) -> Option<f64> {
        (!self.is_proxy_mode
            && matches!(
                self.network,
                PoolNetwork::Bitcoin(bitcoin::Network::Regtest)
            ))
        .then_some(REGTEST_SHARE_DIFFICULTY)
    }

    /// Handles an incoming Stratum `Client2Server` request from a downstream miner.
    ///
    /// Routes the request to the appropriate handler based on its `method`:
    /// - `mining.configure`
    /// - `mining.subscribe`
    /// - `mining.authorize`
    /// - `mining.submit`
    /// - `mining.set_difficulty`
    ///
    /// Sends the corresponding response back to the client and, if the client
    /// has been both authorized and subscribed, triggers sending the latest
    /// block template via the `notification_sender`.
    ///
    /// # Returns
    /// A `StratumResponses` variant on success, or a `StratumErrors` on failure.
    pub async fn handle_client_to_server_request(
        &mut self,
        client_request: StandardRequest,
        global_job_store: Arc<Mutex<GlobalJobStore>>,
        response_message_sender: mpsc::Sender<String>,
        notification_sender: mpsc::Sender<NotifyCmd>,
        peer_addr: String,
        swarm_handler: Arc<Mutex<SwarmHandler>>,
        audit_dag: Option<Arc<Mutex<crate::audit::AuditDAG>>>,
        upstream_share_tx: Option<mpsc::Sender<crate::upstream_pool::UpstreamShare>>,
        connection_mapping: Arc<RwLock<ConnectionMapping>>,
        upstream_configure_tx: Option<mpsc::Sender<(Value, u64, mpsc::Sender<Value>)>>,
    ) -> Result<StratumResponses, StratumErrors> {
        let req_params = client_request.params;
        let method = client_request.method.clone();
        let client_request_id = client_request.id;
        let connection_id_hex = format!("{:x}", self.connection_id());
        let response_or_error = match method.as_ref() {
            "mining.configure" => {
                self.handle_configure(&req_params, client_request_id, upstream_configure_tx)
                    .await
            }
            "mining.subscribe" => {
                Self::handle_subscribe(self, &req_params, client_request_id).await
            }
            "mining.authorize" => {
                self.handle_authorize(
                    &req_params,
                    client_request_id,
                    connection_mapping.clone(),
                    peer_addr.clone(),
                )
                .await
            }
            "mining.submit" => {
                let upstream_diff = {
                    let mapping = connection_mapping.read().await;
                    mapping.upstream_difficulty
                };
                Self::handle_submit(
                    self,
                    &req_params,
                    global_job_store,
                    client_request_id,
                    swarm_handler,
                    audit_dag,
                    upstream_share_tx,
                    upstream_diff,
                )
                .await
            }
            "mining.suggest_difficulty" => {
                // In audit mode, ignore Braidpool's suggested difficulty and use the upstream pool's difficulty instead
                if self.is_proxy_mode {
                    let upstream_diff = {
                        let mapping = connection_mapping.read().await;
                        mapping.upstream_difficulty
                    };
                    if let Some(diff) = upstream_diff {
                        info!(
                            connection_id = %connection_id_hex,
                            suggested = ?req_params,
                            upstream_diff = %diff,
                            "Audit mode, suggest_difficulty is taking place using upstream difficulty"
                        );
                        Ok(StratumResponses::SuggestDifficultyResponse {
                            suggest_difficulty_resp: SuggestDifficultyResponse {
                                method: "mining.set_difficulty".to_string(),
                                params: vec![diff as u64],
                            },
                        })
                    } else {
                        error!(
                            connection_id = %connection_id_hex,
                            "Audit mode: no upstream difficulty available, rejecting suggest_difficulty"
                        );
                        Err(StratumErrors::UpstreamNotReady {
                            error: "Upstream pool difficulty not available yet".to_string(),
                        })
                    }
                } else {
                    // For normal Braidpool interactions
                    self.suggest_difficulty(&req_params).await
                }
            }
            method => Err(StratumErrors::InvalidMethod {
                method: method.to_string(),
            }),
        };
        match response_or_error {
            Ok(stratum_response) => {
                match &stratum_response {
                    StratumResponses::PendingUpstreamResponse => {
                        info!(
                            "Share forwarded to upstream, response pending (request_id={})",
                            client_request_id
                        );
                        return Ok(stratum_response);
                    }
                    _ => {}
                }
                let response_json_string = match stratum_response.clone() {
                    StratumResponses::StandardResponse { std_response } => {
                        serde_json::to_string(&std_response).map_err(|e| {
                            error!(error = %e, "Failed to serialize standard response");
                            StratumErrors::InvalidMethod {
                                method: "serialization_error".to_string(),
                            }
                        })?
                    }
                    StratumResponses::SuggestDifficultyResponse {
                        suggest_difficulty_resp,
                    } => serde_json::to_string(&suggest_difficulty_resp).unwrap(),
                    StratumResponses::PendingUpstreamResponse => {
                        // Already handled above, this shouldn't be reached
                        return Ok(stratum_response);
                    }
                };
                debug!(
                    connection_id = %connection_id_hex,
                    method = %client_request.method,
                    response = %response_json_string,
                    "Sending response to downstream"
                );
                match response_message_sender.send(response_json_string).await {
                    Ok(_) => {
                        debug!(
                            connection_id = %connection_id_hex,
                            "Response sent to writer task"
                        );
                    }
                    Err(error) => {
                        error!(
                            connection_id = %connection_id_hex,
                            error = %error,
                            "Failed to send response to writer task"
                        );
                    }
                };

                if method == "mining.subscribe" {
                    let upstream_diff = {
                        let mapping = connection_mapping.read().await;
                        mapping.upstream_difficulty
                    };
                    let miner_difficulty = if self.is_proxy_mode {
                        upstream_diff.map(|diff| self.audit_miner_difficulty.unwrap_or(diff))
                    } else {
                        self.regtest_share_difficulty().or(upstream_diff)
                    };
                    if let Some(miner_difficulty) = miner_difficulty {
                        let set_difficulty_msg = serde_json::json!({
                            "method": "mining.set_difficulty",
                            "params": [miner_difficulty]
                        });
                        if let Err(e) = response_message_sender
                            .send(serde_json::to_string(&set_difficulty_msg).unwrap())
                            .await
                        {
                            error!("Failed to send difficulty to miner: {}", e);
                        } else {
                            info!(
                                "Sent difficulty {} to miner {}",
                                miner_difficulty, peer_addr
                            );
                        }
                    }
                }
                //Sending the initial latest available template to the recently subscribed and authorized
                //downstream connection
                if self.authorized == true
                    && self.subscribed == true
                    //TODO:Updating our rust_cpuminer according to these 
                    // && self.channel_configured == true
                    // && self.suggest_difficulty_done == true
                    && method != "mining.submit"
                {
                    let notification_sent_res = notification_sender
                        .send(NotifyCmd::SendLatestTemplateToNewDownstream {
                            new_downstream_addr: peer_addr.clone(),
                            requested_at: std::time::Instant::now(),
                        })
                        .await;
                    match notification_sent_res {
                        Ok(_) => {
                            debug!(
                                connection_id = %connection_id_hex,
                                peer_addr = %peer_addr,
                                "Requested latest template for new peer"
                            );
                        }
                        Err(error) => {
                            error!(
                                connection_id = %connection_id_hex,
                                error = %error,
                                peer_addr = %peer_addr,
                                "Failed to request latest template for new downstream"
                            );
                        }
                    }
                }
                Ok(stratum_response)
            }
            Err(error) => {
                error!(
                    connection_id = %connection_id_hex,
                    error = %error,
                    method = "handle_client_to_server_request",
                    "Failed to process client request"
                );
                Err(error)
            }
        }
    }
    /// Handles a `mining.submit` request from a downstream miner.
    ///
    /// Validates the submitted share by:
    /// 1. Extracting and parsing worker name, job ID, extranonce2, ntime, and nonce.
    /// 2. Looking up the corresponding mining job from the shared `GlobalJobStore`.
    /// 3. Rebuilding the coinbase transaction and computing the updated Merkle root.
    /// 4. Constructing the block header from the submitted values.
    /// 5. Verifying the header against the required PoW target.
    /// # Example Request
    /// ```
    /// use serde_json::json;
    /// let sample_request = json!({"id": 5, "method": "mining.submit",
    ///  "params": [
    ///      "bc1qnp980s5fpp8l94p5cvttmtdqy8rvrq74qly2yrfmzkdsntqzlc5qkc4rkq.bitaxe",
    ///      "2",
    ///      "09000000",
    ///      "6891e02b",
    ///      "91e70222",
    ///      "034ea000"
    ///  ]});
    /// ```
    ///
    /// # Return
    ///  `StratumError` or `Stratum Response`
    pub async fn handle_submit(
        &mut self,
        submit_work_params: &Value,
        global_job_store: Arc<Mutex<GlobalJobStore>>,
        client_request_id: u64,
        swarm_handler: Arc<Mutex<SwarmHandler>>,
        audit_dag: Option<Arc<Mutex<crate::audit::AuditDAG>>>,
        upstream_share_tx: Option<mpsc::Sender<crate::upstream_pool::UpstreamShare>>,
        upstream_difficulty: Option<f64>,
    ) -> Result<StratumResponses, StratumErrors> {
        let connection_id_hex = format!("{:x}", self.connection_id());
        let param_array = match submit_work_params.as_array() {
            Some(param_array) => param_array,
            None => {
                self.share_counters.invalid += 1;
                return Err(StratumErrors::InvalidMethodParams {
                    method: "mining.submit".to_string(),
                });
            }
        };
        if param_array.len() < 5 {
            self.share_counters.invalid += 1;
            return Err(StratumErrors::InvalidMethodParams {
                method: "mining.submit".to_string(),
            });
        }
        let worker_name_res: Result<&str, StratumErrors> = match param_array.get(0) {
            Some(worker_name) => worker_name
                .as_str()
                .ok_or(StratumErrors::InvalidMethodParams {
                    method: "mining.submit: worker_name must be a string".to_string(),
                }),
            None => Err(StratumErrors::ParamNotFound {
                param: "worker_name".to_string(),
                method: "mining.submit".to_string(),
            }),
        };
        let worker_name = match worker_name_res {
            Ok(name) => name,
            Err(error) => {
                self.share_counters.invalid += 1;
                return Err(error);
            }
        };
        debug!(
            connection_id = %connection_id_hex,
            worker = %worker_name,
            "Mining worker connected"
        );
        if !self.authorized {
            warn!(
                "Miner {} tried to submit without authorization",
                worker_name
            );
            self.share_counters.invalid += 1;
            return Err(StratumErrors::InvalidMethodParams {
                method: "mining.submit".to_string(),
            });
        }

        // Parse hex job_id (sent by miner)
        let job_id_str = match param_array.get(1).and_then(|v| v.as_str()) {
            Some(id_str) => id_str,
            None => {
                self.share_counters.invalid += 1;
                return Err(StratumErrors::ParamNotFound {
                    param: "job_id".to_string(),
                    method: "mining.submit".to_string(),
                });
            }
        };

        let extranonce2: &str = match param_array.get(2).and_then(|v| v.as_str()) {
            Some(extra) => extra,
            None => {
                self.share_counters.invalid += 1;
                return Err(StratumErrors::ParamNotFound {
                    param: "extranonce2".to_string(),
                    method: "mining.submit".to_string(),
                });
            }
        };
        let expected_hex_len = self.miner_extranonce2_size * 2;
        if extranonce2.len() != expected_hex_len {
            error!(
                "Miner {} submitted extranonce2 '{}' with wrong length: expected {} hex chars, got {}",
                worker_name,
                extranonce2,
                expected_hex_len,
                extranonce2.len()
            );
            self.share_counters.invalid += 1;
            return Err(StratumErrors::InvalidMethodParams {
                method: format!(
                    "mining.submit: extranonce2 must be {} hex chars ({} bytes), got {}",
                    expected_hex_len,
                    self.miner_extranonce2_size,
                    extranonce2.len()
                ),
            });
        }

        debug!(
            worker = %worker_name,
            miner_extranonce2 = %extranonce2,
            extranonce1 = %hex::encode(&self.extranonce1),
            prefix_in_extranonce1 = ?self.extranonce2_prefix.as_ref().map(|p| hex::encode(p)),
            "Extranonce2 prefix handled via extranonce1; using miner-submitted extranonce2 unchanged"
        );

        if hex::decode(extranonce2).is_err() {
            error!(
                "Miner {} submitted invalid hex extranonce2: '{}'",
                worker_name, extranonce2
            );
            return Err(StratumErrors::InvalidMethodParams {
                method: "mining.submit: extranonce2 is not valid hex".to_string(),
            });
        }

        let ntime: &str = match param_array.get(3).and_then(|v| v.as_str()) {
            Some(nt) => nt,
            None => {
                self.share_counters.invalid += 1;
                return Err(StratumErrors::ParamNotFound {
                    param: "ntime".to_string(),
                    method: "mining.submit".to_string(),
                });
            }
        };

        let nonce: &str = match param_array.get(4).and_then(|v| v.as_str()) {
            Some(n) => n,
            None => {
                self.share_counters.invalid += 1;
                return Err(StratumErrors::ParamNotFound {
                    param: "nonce".to_string(),
                    method: "mining.submit".to_string(),
                });
            }
        };

        let rolled_version_bits: Option<&str> = param_array.get(5).and_then(|v| v.as_str());

        //Acquiring lock on the mining map and fetching the submitted job from the memory
        let (submitted_job, template_id) = {
            let job_mapping = global_job_store.lock().await;

            // Try string lookup first (upstream jobs)
            if let Ok((job, tid)) = job_mapping.get_by_string_job_id(job_id_str) {
                debug!(
                    jobid = job_id_str,
                    mode = "upstream",
                    "Found job by string ID"
                );
                (job, tid)
            } else {
                // Fall back to numeric parsing (Braidpool jobs)
                let numeric_job_id = match job_id_str.parse::<u64>() {
                    Ok(id) => id,
                    Err(_) => {
                        match u64::from_str_radix(job_id_str, 16) {
                            Ok(id) => id,
                            Err(e) => {
                                self.share_counters.invalid += 1;
                                return Err(StratumErrors::JobIdCouldNotBeParsed {
                                    method: "mining.submit".to_string(),
                                    error: format!("Invalid job_id (not valid decimal, hex, or upstream): {}, {}", job_id_str, e),
                                });
                            }
                        }
                    }
                };
                info!(
                    jobid = numeric_job_id,
                    mode = "braidpool",
                    "Found job by numeric ID"
                );
                let job = match job_mapping.get_by_job_id(numeric_job_id) {
                    Ok(j) => j.clone(),
                    Err(e) => {
                        self.share_counters.stale += 1;
                        return Err(e);
                    }
                };
                let templateid = match job_mapping.template_id_from_job_id(numeric_job_id) {
                    Some(id) => id,
                    None => {
                        self.share_counters.stale += 1;
                        return Err(StratumErrors::MiningJobNotFound {
                            job_id: Some(numeric_job_id),
                            template_id: None,
                        });
                    }
                };
                (job, templateid)
            }
        };

        if submitted_job.is_upstream_job {
            return self
                .validate_and_forward_upstream_share(
                    &connection_id_hex,
                    worker_name,
                    job_id_str,
                    extranonce2,
                    ntime,
                    nonce,
                    rolled_version_bits,
                    &submitted_job,
                    client_request_id,
                    audit_dag,
                    upstream_share_tx,
                    upstream_difficulty,
                )
                .await;
        }

        let ntime_u32 = match u32::from_str_radix(ntime, 16) {
            Ok(v) => v,
            Err(e) => {
                error!(connection_id = %connection_id_hex, error = %e, ntime = %ntime, "Failed to parse ntime");
                self.share_counters.invalid += 1;
                return Err(StratumErrors::InvalidMethodParams {
                    method: "mining.submit".to_string(),
                });
            }
        };
        let nonce_u32 = match u32::from_str_radix(nonce, 16) {
            Ok(v) => v,
            Err(e) => {
                error!(connection_id = %connection_id_hex, error = %e, nonce = %nonce, "Failed to parse nonce");
                self.share_counters.invalid += 1;
                return Err(StratumErrors::InvalidMethodParams {
                    method: "mining.submit".to_string(),
                });
            }
        };

        //Building the coinbase and then eventually the block and testing for the validation against the
        //mainnet/regtest/cpunet/testnet difficulty or the weakshare local difficulty .
        let extranonce_1_hex = hex::encode(self.extranonce1.clone());
        //Reconstructing the entire coinbase with miner submission and extranonce 1
        let coinbase_tx_hex = format!(
            "{}{}{}{}",
            submitted_job.coinbase1,
            extranonce_1_hex,
            extranonce2.to_ascii_lowercase(),
            submitted_job.coinbase2
        );
        let coinbase_bytes = match hex::decode(&coinbase_tx_hex) {
            Ok(bytes) => bytes,
            Err(e) => {
                error!(connection_id = %connection_id_hex, error = %e, "Failed to decode coinbase hex");
                self.share_counters.invalid += 1;
                return Err(StratumErrors::InvalidCoinbase);
            }
        };

        // Log the coinbase transaction in hex
        debug!(
            connection_id = %connection_id_hex,
            coinbase_hex = %hex::encode(&coinbase_bytes),
            "Reconstructed coinbase transaction"
        );

        let mut coinbase_cursor = Cursor::new(coinbase_bytes);
        let mut coinbase_tx: Transaction = match bitcoin::Transaction::consensus_decode(
            &mut coinbase_cursor,
        ) {
            Ok(tx) => tx,
            Err(e) => {
                error!(connection_id = %connection_id_hex, error = %e, "Failed to decode coinbase transaction");
                self.share_counters.invalid += 1;
                return Err(StratumErrors::InvalidCoinbase);
            }
        };

        //computing merkle new merkle path due to updated coinbase transaction
        let mut merkle_branches_bytes: Vec<Vec<u8>> = Vec::new();
        for merkle_branch in submitted_job.coinbase_merkle_path.clone() {
            let mut merkle_branch_bytes: [u8; 32] = [0u8; 32];
            //Computing hex of merkle branch in big-endian as expected by the miner
            if let Err(e) = hex::decode_to_slice(&merkle_branch, &mut merkle_branch_bytes) {
                error!(connection_id = %connection_id_hex, error = %e, merkle_branch = %merkle_branch, "Failed to decode merkle branch hex");
                self.share_counters.invalid += 1;
                return Err(StratumErrors::InvalidCoinbase);
            }
            merkle_branches_bytes.push(Vec::from(merkle_branch_bytes));
        }
        let merkle_root_bytes =
            calculate_merkle_root(coinbase_tx.compute_txid(), merkle_branches_bytes.as_slice());
        //Computing the newly constructed merkle root via the merkle path
        let merkle_root = TxMerkleNode::from_byte_array(merkle_root_bytes);

        //Applying version mask received during mining.configure
        // Job version
        let header_version =
            bitcoin::block::Version::to_consensus(submitted_job.blocktemplate.version.clone());
        let mut final_masked_version =
            bitcoin::block::Version::to_consensus(submitted_job.blocktemplate.version);

        if let Some(mask_hex) = self.version_rolling_mask.as_ref() {
            let rolled_version_bits: &str = match param_array.get(5).and_then(|v| v.as_str()) {
                Some(n) => n,
                None => {
                    self.share_counters.invalid += 1;
                    return Err(StratumErrors::ParamNotFound {
                        param: "rolled_version_bits".to_string(),
                        method: "mining.submit".to_string(),
                    });
                }
            };

            let mut rolled_version = [0u8; 4];
            match hex::decode_to_slice(rolled_version_bits, &mut rolled_version) {
                Ok(_) => (),
                Err(e) => {
                    self.share_counters.invalid += 1;
                    return Err(StratumErrors::VersionRollingHexParseError {
                        error: e.to_string(),
                    });
                }
            }
            let version_bits = i32::from_be_bytes(rolled_version);

            let mut mask_bytes = [0u8; 4];
            if let Err(e) = hex::decode_to_slice(mask_hex, &mut mask_bytes) {
                self.share_counters.invalid += 1;
                return Err(StratumErrors::VersionRollingHexParseError {
                    error: e.to_string(),
                });
            }
            let mask_version_bits = i32::from_be_bytes(mask_bytes);

            let precondition = version_bits & !mask_version_bits;
            if precondition != 0 {
                self.share_counters.invalid += 1;
                return Err(StratumErrors::MaskNotValid {
                    error: "version_bits & !mask_version_bits must be equal to Zero".to_string(),
                });
            }
            //According to BIP 310 can be seen from extended configurations to downstream during mining.configure
            final_masked_version =
                (header_version & !mask_version_bits) | (version_bits & mask_version_bits);
        }
        //Computing the block header
        let header = BlockHeader {
            version: bitcoin::blockdata::block::Version::from_consensus(final_masked_version),
            prev_blockhash: submitted_job.blocktemplate.previousblockhash,
            merkle_root: merkle_root,
            time: ntime_u32,
            bits: submitted_job.blocktemplate.bits,
            nonce: nonce_u32,
        };
        let compact_target = submitted_job.blocktemplate.bits;
        let target = bitcoin::Target::from_compact(compact_target);
        debug!(
            connection_id = %connection_id_hex,
            target = %hex::encode(target.to_be_bytes()),
            "Mining target"
        );
        debug!(
            connection_id = %connection_id_hex,
            block_hash = %compute_block_hash(&header,self.network),
            "Block hash computed"
        );

        // Print each header field in big-endian hex just before PoW validation
        let coinbase_txid_be_hex = hex::encode(coinbase_tx.compute_txid().to_byte_array());
        let version_be_hex = {
            let v = header.version.to_consensus() as u32;
            hex::encode(v.to_be_bytes())
        };
        let prevhash_be_hex = hex::encode(header.prev_blockhash.to_byte_array());
        let merkle_root_be_hex = hex::encode(header.merkle_root.to_byte_array());
        let time_be_hex = hex::encode(header.time.to_be_bytes());
        let bits_be_hex = hex::encode(header.bits.to_consensus().to_be_bytes());
        let nonce_be_hex = hex::encode(header.nonce.to_be_bytes());

        debug!(
            connection_id = %connection_id_hex,
            coinbase_txid = %coinbase_txid_be_hex,
            version = %version_be_hex,
            prev_blockhash = %prevhash_be_hex,
            merkle_root = %merkle_root_be_hex,
            time = %time_be_hex,
            bits = %bits_be_hex,
            nonce = %nonce_be_hex,
            "Block header fields for submission"
        );
        //Pushing back the witness comittment
        let witness = match &submitted_job.coinbase_witness_commitment {
            Some(w) => w.to_vec(),
            None => {
                error!(
                    connection_id = %connection_id_hex,
                    job_id = job_id_str,
                    "Job missing witness commitment"
                );
                self.share_counters.invalid += 1;
                return Err(StratumErrors::InvalidCoinbase);
            }
        };
        let witness_bytes = match witness.get(0) {
            Some(w) => w,
            None => {
                error!(connection_id = %connection_id_hex, "Witness commitment is empty");
                self.share_counters.invalid += 1;
                return Err(StratumErrors::InvalidCoinbase);
            }
        };
        match coinbase_tx.input.get_mut(0) {
            Some(input) => input.witness.push(witness_bytes),
            None => {
                error!(connection_id = %connection_id_hex, "Coinbase transaction has no inputs");
                self.share_counters.invalid += 1;
                return Err(StratumErrors::InvalidCoinbase);
            }
        };
        let coinbase_tx_for_submission = coinbase_tx.clone();
        let mut block_transactions = vec![coinbase_tx];
        block_transactions.extend(submitted_job.blocktemplate.transactions.clone());

        // Construct and log the complete block using rust-bitcoin's Block struct
        let complete_block = bitcoin::Block {
            header,
            txdata: block_transactions,
        };
        // For cpunet, use custom block_hash calculation; otherwise use standard validate_pow
        let pow_result = if self.network.is_cpunet() {
            // Cpunet uses a modified block hash with "cpunet\0" suffix
            let block_hash = self.network.block_hash(&header);
            if target.is_met_by(block_hash) {
                Ok(block_hash)
            } else {
                Err(bitcoin::block::ValidationError::BadProofOfWork)
            }
        } else {
            header.validate_pow(target)
        };

        match pow_result {
            Ok(block_hash) => {
                debug!(
                    connection_id = %connection_id_hex,
                    target = %target,
                    hash = %block_hash,
                    is_cpunet = self.network.is_cpunet(),
                    "Header meets target"
                );

                // If valid block found, send to submission channel
                if let Some(ref submission_tx) = self.block_submission_tx {
                    let submission = BlockSubmissionRequest {
                        template_id: template_id.clone(),
                        header: header.clone(),
                        coinbase_transaction: coinbase_tx_for_submission.clone(),
                    };

                    match submission_tx.send(submission) {
                        Ok(_) => {
                            debug!(
                                connection_id = %connection_id_hex,
                                template_id = %template_id,
                                "Block sent to submission handler"
                            );
                        }
                        Err(e) => {
                            error!(
                                connection_id = %connection_id_hex,
                                error = %e,
                                template_id = %template_id,
                                "Failed to send block submission"
                            );
                        }
                    }
                } else {
                    warn!(
                        connection_id = %connection_id_hex,
                        context = "block_submission",
                        template_id = %template_id,
                        "Channel unavailable - cannot forward valid block"
                    );
                }
            }
            Err(e) => {
                warn!(
                    connection_id = %connection_id_hex,
                    error = %e,
                    target = %target,
                    "Header does not meet target"
                );
                self.share_counters.invalid += 1;
                return Ok(StratumResponses::StandardResponse {
                    std_response: StandardResponse::new_ok(Some(client_request_id), json!(false)),
                });
            }
        }
        //Passing both the extranonces for committment in uncommitted metadata
        let extranonce_2_raw_value = match u64::from_str_radix(extranonce2, 16) {
            Ok(v) => v,
            Err(e) => {
                error!(connection_id = %connection_id_hex, error = %e, extranonce2 = %extranonce2, "Failed to parse extranonce2");
                self.share_counters.invalid += 1;
                return Err(StratumErrors::InvalidMethodParams {
                    method: "mining.submit".to_string(),
                });
            }
        };
        let extranonce_1_hex_str = hex::encode(self.extranonce1.clone());
        let extranonce_1_raw_value = match u64::from_str_radix(&extranonce_1_hex_str, 16) {
            Ok(v) => v,
            Err(e) => {
                error!(connection_id = %connection_id_hex, error = %e, extranonce1 = %extranonce_1_hex_str, "Failed to parse extranonce1");
                return Err(StratumErrors::InvalidMethodParams {
                    method: "mining.submit".to_string(),
                });
            }
        };
        // All miner-input validation passed — the share is accepted.
        self.share_counters.accepted += 1;
        match swarm_handler
            .lock()
            .await
            .propagate_valid_bead(
                complete_block,
                extranonce_2_raw_value,
                &self.downstream_ip,
                submitted_job.job_sent_time,
                worker_name,
                extranonce_1_raw_value,
            )
            .await
        {
            Ok(_) => {
                info!(
                    connection_id = %connection_id_hex,
                    job_id = job_id_str,
                    template_id = %template_id,
                    peer = %self.downstream_ip,
                    "Candidate block submitted"
                );
            }
            Err(error) => {
                error!(
                    connection_id = %connection_id_hex,
                    peer = %self.downstream_ip,
                    error = %error,
                    "Failed to propagate/persist self-mined bead"
                );
                // node-side failure after valid PoW — not a miner counter
                return Err(error);
            }
        };
        Ok(StratumResponses::StandardResponse {
            std_response: StandardResponse::new_ok(Some(client_request_id), json!(true)),
        })
    }

    /// Validate an upstream job share and create a bead then forward to the upstream pool if valid
    async fn validate_and_forward_upstream_share(
        &self,
        connection_id_hex: &str,
        worker_name: &str,
        job_id_str: &str,
        extranonce2: &str,
        ntime: &str,
        nonce: &str,
        rolled_version_bits: Option<&str>,
        submitted_job: &JobDetails,
        client_request_id: u64,
        audit_dag: Option<Arc<Mutex<crate::audit::AuditDAG>>>,
        upstream_share_tx: Option<mpsc::Sender<crate::upstream_pool::UpstreamShare>>,
        upstream_difficulty: Option<f64>,
    ) -> Result<StratumResponses, StratumErrors> {
        let ntime_u32 =
            u32::from_str_radix(ntime, 16).map_err(|e| StratumErrors::InvalidMethodParams {
                method: format!("mining.submit: invalid ntime hex: {}", e),
            })?;

        let nonce_u32 =
            u32::from_str_radix(nonce, 16).map_err(|e| StratumErrors::InvalidMethodParams {
                method: format!("mining.submit: invalid nonce hex: {}", e),
            })?;

        let raw_bytes = submitted_job
            .blocktemplate
            .previousblockhash
            .to_byte_array();
        let mut prevhash_for_header = [0u8; 32];

        for chunk_idx in 0..8 {
            let offset = chunk_idx * 4;
            prevhash_for_header[offset] = raw_bytes[offset + 3];
            prevhash_for_header[offset + 1] = raw_bytes[offset + 2];
            prevhash_for_header[offset + 2] = raw_bytes[offset + 1];
            prevhash_for_header[offset + 3] = raw_bytes[offset];
        }

        let base_version = submitted_job.blocktemplate.version.to_consensus();
        let final_version = if let Some(rolled_hex) = rolled_version_bits {
            let rolled = u32::from_str_radix(rolled_hex, 16).unwrap_or(0) as i32;
            let mask = self
                .version_rolling_mask
                .as_ref()
                .and_then(|s| u32::from_str_radix(s, 16).ok())
                .unwrap_or(DEFAULT_VERSION_ROLLING_MASK) as i32;
            (base_version & !mask) | (rolled & mask)
        } else {
            base_version
        };

        let mut valid_header = None;
        let mut valid_block_hash = None;
        let mut used_extranonce1 = vec![];
        let mut meets_upstream = false;
        let mut candidates = vec![self.extranonce1.clone()];
        candidates.extend(self.extranonce_history.iter().cloned());
        let miner_difficulty = if self.is_proxy_mode {
            self.audit_miner_difficulty.or(upstream_difficulty)
        } else {
            self.regtest_share_difficulty()
        }
        .unwrap_or(100.0);
        let miner_target = Self::target_from_difficulty(miner_difficulty);
        let upstream_target = upstream_difficulty
            .map(|d| Self::target_from_difficulty(d))
            .unwrap_or_else(|| bitcoin::Target::from_compact(submitted_job.blocktemplate.bits));

        for (idx, extranonce1_candidate) in candidates.iter().enumerate() {
            let coinbase_tx_hex = format!(
                "{}{}{}{}",
                submitted_job.coinbase1,
                hex::encode(extranonce1_candidate),
                extranonce2.to_ascii_lowercase(),
                submitted_job.coinbase2
            );
            let coinbase_bytes = match hex::decode(&coinbase_tx_hex) {
                Ok(b) => b,
                Err(_) => continue,
            };
            let mut cursor = Cursor::new(coinbase_bytes);
            let coinbase_tx: Transaction = match bitcoin::Transaction::consensus_decode(&mut cursor)
            {
                Ok(tx) => tx,
                Err(_) => continue,
            };

            let mut merkle_branches_bytes: Vec<Vec<u8>> = Vec::new();
            for merkle_branch in &submitted_job.coinbase_merkle_path {
                let mut bytes = [0u8; 32];
                if hex::decode_to_slice(merkle_branch, &mut bytes).is_err() {
                    continue;
                }
                merkle_branches_bytes.push(bytes.to_vec());
            }
            let merkle_root_bytes =
                calculate_merkle_root(coinbase_tx.compute_txid(), &merkle_branches_bytes);
            let merkle_root = TxMerkleNode::from_byte_array(merkle_root_bytes);
            let header = BlockHeader {
                version: bitcoin::block::Version::from_consensus(final_version),
                prev_blockhash: BlockHash::from_byte_array(prevhash_for_header),
                merkle_root,
                time: ntime_u32,
                bits: submitted_job.blocktemplate.bits,
                nonce: nonce_u32,
            };
            let header_bytes = bitcoin::consensus::serialize(&header);
            let block_hash_d = bitcoin::hashes::sha256d::Hash::hash(&header_bytes);
            let block_hash = bitcoin::BlockHash::from_byte_array(block_hash_d.to_byte_array());

            if Self::validate_share_against_target(block_hash, &miner_target) {
                valid_header = Some(header);
                valid_block_hash = Some(block_hash);
                used_extranonce1 = extranonce1_candidate.clone();
                meets_upstream = Self::validate_share_against_target(block_hash, &upstream_target);
                let miner_target = miner_target.to_be_bytes();
                let miner_target_hex = hex::encode(miner_target);
                let upstream_target_hex = hex::encode(upstream_target.to_be_bytes());
                debug!(
                    connection_id = %connection_id_hex,
                    worker = %worker_name,
                    job_id = %job_id_str,
                    block_hash = %block_hash,
                    miner_target = %miner_target_hex,
                    upstream_target = %upstream_target_hex,
                    meets_miner_diff = true,
                    meets_upstream_diff = %meets_upstream,
                    "Share difficulty validation results"
                );
                if idx > 0 {
                    debug!(
                        "Valid upstream share found using extranonce1 (Depth: {})",
                        idx
                    );
                }
                break;
            }
        }

        if let (Some(header), Some(block_hash)) = (valid_header, valid_block_hash) {
            let share_id = block_hash;
            let upstream_ext1_size = used_extranonce1
                .len()
                .checked_sub(PREFIX_BYTES_SIZE + COMMITMENT_SIZE)
                .ok_or_else(|| StratumErrors::InvalidMethodParams {
                    method: "mining.submit: extranonce1 too short for audit mode".to_string(),
                })?;

            if upstream_ext1_size != 4 && upstream_ext1_size != 8 {
                return Err(StratumErrors::InvalidMethodParams {
                    method: format!(
                        "mining.submit: unsupported upstream ext1 size: {}",
                        upstream_ext1_size
                    ),
                });
            }

            let bead = {
                let payout_address = self
                    .payout_address
                    .as_ref()
                    .ok_or_else(|| StratumErrors::InvalidMethodParams {
                        method: "mining.submit: payout address not set".to_string(),
                    })?
                    .parse::<bitcoin::Address<bitcoin::address::NetworkUnchecked>>()
                    .map_err(|e| {
                        error!(
                            worker = %worker_name,
                            error = %e,
                            "Invalid payout address during share submission"
                        );
                        StratumErrors::InvalidMethodParams {
                            method: format!("mining.submit: invalid payout address: {}", e),
                        }
                    })?
                    .require_network(bitcoin::Network::Bitcoin)
                    .map_err(|e| {
                        error!(
                            worker = %worker_name,
                            error = ?e,
                            "Payout address network mismatch, please use mainnet address"
                        );
                        StratumErrors::InvalidMethodParams {
                            method: format!("mining.submit: address is for wrong network: {:?}", e),
                        }
                    })?
                    .to_string();

                let (parent_hash_set, time_hash_set) = {
                    let mut parents: Vec<crate::utils::BeadHash> = Vec::new();
                    let mut timestamps = crate::committed_metadata::TimeVec(Vec::new());

                    if let Some(ref dag_mutex) = audit_dag {
                        let dag = dag_mutex.lock().await;
                        let mut pairs: Vec<(crate::utils::BeadHash, bitcoin::absolute::Time)> = dag
                            .active_parents
                            .iter()
                            .map(|&(_, block_hash, parent_time)| {
                                (crate::utils::BeadHash::from(block_hash), parent_time)
                            })
                            .collect();
                        pairs.sort_by_key(|(hash, _)| *hash);
                        for (hash, time) in pairs {
                            parents.push(hash);
                            timestamps.0.push(time);
                        }
                    }
                    if parents.is_empty() {
                        info!(worker = %worker_name, "Genesis bead, no parents exist");
                    }
                    (parents, timestamps)
                };

                let weak_target = miner_target.to_compact_lossy();
                let min_target = upstream_difficulty
                    .map(|d| Self::target_from_difficulty(d).to_compact_lossy())
                    .unwrap_or(submitted_job.blocktemplate.bits);
                debug!(
                    worker = %worker_name,
                    weak_target_bits = %format!("{:08x}", weak_target.to_consensus()),
                    min_target_bits = %format!("{:08x}", min_target.to_consensus()),
                    upstream_difficulty = ?upstream_difficulty,
                    "Calculated bead difficulty targets"
                );
                let public_key =
                    "020202020202020202020202020202020202020202020202020202020202020202"
                        .parse::<bitcoin::PublicKey>()
                        .unwrap();
                let job_time = bitcoin::absolute::Time::from_consensus(submitted_job.job_sent_time)
                    .map_err(|e| {
                        error!(
                            worker = %worker_name,
                            error = %e,
                            "Invalid job timestamp"
                        );
                        StratumErrors::InvalidMethodParams {
                            method: format!("mining.submit: invalid job timestamp: {}", e),
                        }
                    })?;

                let committed_metadata = crate::committed_metadata::CommittedMetadata {
                    comm_pub_key: public_key,
                    miner_ip: self.downstream_ip.clone(),
                    start_timestamp: job_time,
                    transaction_ids: crate::committed_metadata::TxIdVec(Vec::new()),
                    parents: parent_hash_set,
                    parent_bead_timestamps: time_hash_set,
                    payout_address: payout_address,
                    min_target,
                    weak_target,
                };

                let broadcast_time = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map_err(|e| e.to_string())
                    .and_then(|d| {
                        let ts: u32 = d
                            .as_secs()
                            .try_into()
                            .map_err(|e: std::num::TryFromIntError| e.to_string())?;
                        Time::from_consensus(ts).map_err(|e| e.to_string())
                    })
                    .map_err(|e| StratumErrors::ErrorFetchingCurrentUNIXTimestamp { error: e })?;

                let (extranonce_1_raw_value, extranonce_2_raw_value) = {
                    let upstream_bytes = &used_extranonce1[..upstream_ext1_size];

                    let extra_nonce_1: u64 = if upstream_ext1_size == 8 {
                        u64::from_be_bytes(upstream_bytes.try_into().unwrap())
                    } else {
                        u32::from_be_bytes(upstream_bytes.try_into().unwrap()) as u64
                    };

                    let audit_portion = &used_extranonce1[upstream_ext1_size..];
                    let miner_roll_bytes = hex::decode(extranonce2).map_err(|e| {
                        StratumErrors::InvalidMethodParams {
                            method: format!("mining.submit: invalid extranonce2 hex: {}", e),
                        }
                    })?;
                    let mut nonce2_buf = [0u8; 8];
                    let audit_len = audit_portion.len().min(PREFIX_BYTES_SIZE + COMMITMENT_SIZE);
                    nonce2_buf[..audit_len].copy_from_slice(&audit_portion[..audit_len]);
                    let roll_len = miner_roll_bytes
                        .len()
                        .min(std::mem::size_of::<u64>() - audit_len);
                    nonce2_buf[audit_len..audit_len + roll_len]
                        .copy_from_slice(&miner_roll_bytes[..roll_len]);
                    let extra_nonce_2 = u64::from_be_bytes(nonce2_buf);

                    debug!(
                        worker = %worker_name,
                        upstream_ext1_size = %upstream_ext1_size,
                        upstream_ext1 = %hex::encode(upstream_bytes),
                        extra_nonce_1 = %format!("{:016x}", extra_nonce_1),
                        audit_portion = %hex::encode(audit_portion),
                        miner_roll = %extranonce2,
                        extra_nonce_2 = %format!("{:016x}", extra_nonce_2),
                        "Packed extranonce values for bead metadata"
                    );

                    (extra_nonce_1, extra_nonce_2)
                };

                let placeholder_sig_bytes = [0u8; 64];
                let sig = bitcoin::ecdsa::Signature {
                    signature: bitcoin::secp256k1::ecdsa::Signature::from_compact(
                        &placeholder_sig_bytes,
                    )
                    .expect("Valid placeholder signature"),
                    sighash_type: bitcoin::EcdsaSighashType::All,
                };

                let uncommitted_metadata = crate::uncommitted_metadata::UnCommittedMetadata {
                    broadcast_timestamp: broadcast_time,
                    extra_nonce_1: extranonce_1_raw_value,
                    extra_nonce_2: extranonce_2_raw_value,
                    signature: sig,
                };

                let bead = crate::bead::Bead {
                    committed_metadata,
                    block_header: header,
                    uncommitted_metadata,
                };

                debug!(
                    worker = %worker_name,
                    block_hash = %bead.block_header.block_hash(),
                    parent_count = %bead.committed_metadata.parents.len(),
                    parents = ?bead.committed_metadata.parents.iter().map(|p| format!("{:?}", p)).collect::<Vec<_>>(),
                    weak_target = %format!("{:08x}", bead.committed_metadata.weak_target.to_consensus()),
                    min_target = %format!("{:08x}", bead.committed_metadata.min_target.to_consensus()),
                    "Constructed audit mode bead"
                );
                bead
            };

            let audit_record = crate::audit::AuditRecord {
                share_id: share_id.clone(),
                timestamp: std::time::SystemTime::now(),
                miner_ip: self.downstream_ip.clone(),
                worker_name: worker_name.to_string(),
                job_id: job_id_str.to_string(),
                extranonce2: extranonce2.to_string(),
                nonce: nonce.to_string(),
                ntime: ntime.to_string(),
                audit_verified: false,
                audit_commitment: None,
                upstream_accepted: None,
                upstream_eligible: meets_upstream,
                bead_hash: block_hash,
            };

            if let Some(ref audit_dag_arc) = audit_dag {
                let mut dag = audit_dag_arc.lock().await;
                match dag
                    .add_and_record_bead(audit_record, bead, &used_extranonce1)
                    .await
                {
                    Ok((_, bead_added)) => {
                        if !bead_added {
                            warn!("Bead already in DAG, rejecting share and skipping upstream forward");
                            return Ok(StratumResponses::StandardResponse {
                                std_response: StandardResponse::new_ok(
                                    Some(client_request_id),
                                    json!(false),
                                ),
                            });
                        }
                        if meets_upstream {
                            if let Some(ref upstream_tx) = upstream_share_tx {
                                dag.mark_upstream_forwarded(&share_id);
                                drop(dag);
                                let full_extranonce2 = if let Some(ref prefix) =
                                    self.extranonce2_prefix
                                {
                                    let commitment_start = upstream_ext1_size + PREFIX_BYTES_SIZE;
                                    let commitment_end = commitment_start + COMMITMENT_SIZE;
                                    if used_extranonce1.len() < commitment_end {
                                        error!(
                                            worker = %worker_name,
                                            extranonce1_len = %used_extranonce1.len(),
                                            required = %commitment_end,
                                            "Extranonce1 too short"
                                        );
                                        return Err(StratumErrors::InvalidMethodParams {
                                            method: "mining.submit: malformed extranonce1"
                                                .to_string(),
                                        });
                                    }
                                    let commitment = hex::encode(
                                        &used_extranonce1[commitment_start..commitment_end],
                                    );
                                    format!("{}{}{}", hex::encode(prefix), commitment, extranonce2)
                                } else {
                                    extranonce2.to_string()
                                };
                                let upstream_share = crate::upstream_pool::UpstreamShare {
                                    worker_name: worker_name.to_string(),
                                    job_id: job_id_str.to_string(),
                                    extranonce2: full_extranonce2,
                                    ntime: ntime.to_string(),
                                    nonce: nonce.to_string(),
                                    version_bits: rolled_version_bits.map(String::from),
                                    original_request_id: client_request_id,
                                    share_id: share_id.clone(),
                                };
                                if let Err(e) = upstream_tx.send(upstream_share).await {
                                    error!("Failed to forward to upstream: {}", e);
                                    return Ok(StratumResponses::StandardResponse {
                                        std_response: StandardResponse::new_ok(
                                            Some(client_request_id),
                                            json!(false),
                                        ),
                                    });
                                } else {
                                    return Ok(StratumResponses::StandardResponse {
                                        std_response: StandardResponse::new_ok(
                                            Some(client_request_id),
                                            json!(true),
                                        ),
                                    });
                                }
                            }
                        }
                    }
                    Err(e) => {
                        warn!("Audit DAG rejected bead: {}", e);
                        return Ok(StratumResponses::StandardResponse {
                            std_response: StandardResponse::new_ok(
                                Some(client_request_id),
                                json!(false),
                            ),
                        });
                    }
                }
            }
            return Ok(StratumResponses::StandardResponse {
                std_response: StandardResponse::new_ok(Some(client_request_id), json!(true)),
            });
        } else {
            warn!("Share below minimum difficulty");
            return Ok(StratumResponses::StandardResponse {
                std_response: StandardResponse::new_ok(Some(client_request_id), json!(false)),
            });
        }
    }

    fn target_from_difficulty(difficulty: f64) -> bitcoin::Target {
        if difficulty <= 0.0 || !difficulty.is_finite() {
            return bitcoin::Target::from_compact(bitcoin::CompactTarget::from_consensus(
                0x1d00ffff,
            ));
        }

        let diff1_target =
            bitcoin::Target::from_compact(bitcoin::CompactTarget::from_consensus(0x1d00ffff));

        let mut diff1_f64: f64 = 0.0;
        let diff1_bytes = diff1_target.to_le_bytes();
        for (i, byte) in diff1_bytes.iter().enumerate() {
            diff1_f64 += (*byte as f64) * 256.0f64.powi(i as i32);
        }

        let new_target_val = diff1_f64 / difficulty;
        let mut le_bytes = [0u8; 32];
        let mut v = new_target_val;
        for i in (0..32).rev() {
            let power = 256.0f64.powi(i as i32);
            let byte_val = (v / power).floor();
            if byte_val >= 256.0 {
                le_bytes[i] = 0xff;
            } else {
                le_bytes[i] = byte_val as u8;
            }
            v -= le_bytes[i] as f64 * power;
        }
        bitcoin::Target::from_le_bytes(le_bytes)
    }

    fn validate_share_against_target(block_hash: BlockHash, target: &bitcoin::Target) -> bool {
        target.is_met_by(block_hash)
    }

    /// Processes a `mining.set_difficulty` request from the client.
    ///
    /// Attempts to read a new difficulty value from the first element of the
    /// provided `suggest_difficulty_params` JSON array. The value must be a valid `u64`.
    ///
    ///  # Arguments
    /// * `suggest_difficulty_params` – JSON array of method parameters, expected format: `[new_difficulty]`.
    ///  # Returns
    /// * `Ok(StratumResponses::SuggestDifficultyResponse)` with the parsed difficulty value.
    /// * `Err(StratumErrors::InvalidMethodParams)` if the parameter is missing or not a `u64`.
    pub async fn suggest_difficulty(
        &mut self,
        suggest_difficulty_params: &Value,
    ) -> Result<StratumResponses, StratumErrors> {
        if let Some(difficulty) = suggest_difficulty_params.get(0) {
            info!(
                connection_id = %format!("{:x}", self.connection_id()),
                params = ?suggest_difficulty_params,
                "Handling suggested difficulty"
            );
            let difficulty_u64 = difficulty
                .as_u64()
                .ok_or(StratumErrors::InvalidMethodParams {
                    method: "mining.set_difficulty".to_string(),
                })?;
            self.suggest_difficulty_done = true;
            Ok(StratumResponses::SuggestDifficultyResponse {
                suggest_difficulty_resp: SuggestDifficultyResponse {
                    method: "mining.set_difficulty".to_string(),
                    params: vec![difficulty_u64],
                },
            })
        } else {
            return Err(StratumErrors::InvalidMethodParams {
                method: "mining.set_difficulty".to_string(),
            });
        }
    }
    ///The result from an authorize request is usually true (successful), or false. The password may be omitted if the server does not require passwords.
    /// Handles the `mining.authorize` request from a downstream client.
    ///
    /// This method attempts to extract a username and password from the incoming
    /// JSON parameters array. If both values are present and valid, the client is
    /// marked as authorized and a positive (`true`) `StandardResponse` is returned.
    /// # Returns
    /// * `Ok(StratumResponses::StandardResponse)` with `true` if authorization succeeds.
    /// * `Err(StratumErrors::InvalidMethodParams)` if either parameter is missing or invalid.
    pub async fn handle_authorize(
        &mut self,
        authorize_request_params: &Value,
        client_request_id: u64,
        connection_mapping: Arc<RwLock<ConnectionMapping>>,
        peer_addr: String,
    ) -> Result<StratumResponses, StratumErrors> {
        let connection_id_hex = format!("{:x}", self.connection_id());
        debug!(
            connection_id = %connection_id_hex,
            params = ?authorize_request_params,
            "Authorization request"
        );
        let param_array = match authorize_request_params.as_array() {
            Some(param_array) => param_array,
            None => {
                return Err(StratumErrors::InvalidMethodParams {
                    method: "mining.authorize".to_string(),
                });
            }
        };
        let username_res: Result<&str, StratumErrors> = match param_array.get(0) {
            Some(user) => match user.as_str() {
                Some(username_str) => Ok(username_str),
                None => Err(StratumErrors::ParamNotFound {
                    param: "username must be a string".to_string(),
                    method: "mining.authorize".to_string(),
                }),
            },
            None => {
                return Err(StratumErrors::ParamNotFound {
                    param: "username".to_string(),
                    method: "mining.authorize".to_string(),
                });
            }
        };
        let username = match username_res {
            Ok(username_value) => username_value,
            Err(error) => {
                return Err(error);
            }
        };

        let bitcoin_address = if let Some(dot_pos) = username.rfind('.') {
            username[..dot_pos].to_string()
        } else {
            username.to_string()
        };

        self.payout_address = Some(bitcoin_address.clone());
        self.authorized = true;
        info!(
            connection_id = %connection_id_hex,
            username = %username,
            payout_address = %bitcoin_address,
            "Miner authorized"
        );
        let mut conn_map = connection_mapping.write().await;
        conn_map.register_worker(peer_addr.clone(), username.to_string());
        drop(conn_map);
        info!("Registered worker '{}' for peer {}", username, peer_addr);

        Ok(StratumResponses::StandardResponse {
            std_response: (StandardResponse {
                id: Some(client_request_id),
                result: Some(json!(true)),
                error: None,
            }),
        })
    }
    /// Handle the "mining.configure" message ) which handles the initial configuration/negotiation of features in a generic way. So that adding features in the future can be done without a necessity to add new messages to stratum protocol. as per introduced in BIP 310 - https://en.bitcoin.it/wiki/BIP_0310#Request_%22mining.configure%22 .
    ///
    /// Currently, the following extensions are defined:
    // "version-rolling"
    // "minimum-difficulty"
    // "subscribe-extranonce"
    pub async fn handle_configure(
        &mut self,
        config_req_params: &Value,
        client_request_id: u64,
        upstream_configure_tx: Option<mpsc::Sender<(Value, u64, mpsc::Sender<Value>)>>,
    ) -> Result<StratumResponses, StratumErrors> {
        let connection_id_hex = format!("{:x}", self.connection_id());
        info!(
            connection_id = %connection_id_hex,
            params = ?config_req_params,
            "Configuration handling is taking place"
        );

        match &upstream_configure_tx {
            Some(_) => debug!("Audit mode: upstream_configure_tx available"),
            None => warn!("No upstream_configure_tx, using local handling"),
        }
        if let Some(ref upstream_tx) = upstream_configure_tx {
            debug!("Forwarding mining.configure to upstream pool");
            let (response_tx, mut response_rx) = mpsc::channel(1);

            // Send configure request to upstream handler
            if let Err(e) = upstream_tx
                .send((config_req_params.clone(), client_request_id, response_tx))
                .await
            {
                error!("Failed to forward configure to upstream: {}", e);
                return Err(StratumErrors::UpstreamShareForwardFailed {
                    error: e.to_string(),
                });
            }

            // Wait for upstream response with some timeout
            match tokio::time::timeout(std::time::Duration::from_secs(10), response_rx.recv()).await
            {
                Ok(Some(response)) => {
                    info!("Received upstream configure response: {:?}", response);

                    // Store upstream's version rolling mask if present
                    if let Some(result) = response.get("result").and_then(|r| r.as_object()) {
                        if let Some(mask) =
                            result.get("version-rolling.mask").and_then(|m| m.as_str())
                        {
                            self.version_rolling_mask = Some(mask.to_string());
                            info!("Using upstream version_rolling_mask: {}", mask);
                        }
                        if let Some(min_bits) = result.get("version-rolling.min-bit-count") {
                            if let Some(count) = min_bits.as_u64() {
                                self.version_rolling_min_bit = Some(count as u32);
                            }
                        }
                    }

                    self.channel_configured = true;

                    // Forward upstream response to miner
                    return Ok(StratumResponses::StandardResponse {
                        std_response: StandardResponse {
                            id: Some(client_request_id),
                            result: response.get("result").cloned(),
                            error: response
                                .get("error")
                                .and_then(|e| e.as_str())
                                .map(String::from),
                        },
                    });
                }
                Ok(None) => {
                    error!("Upstream configure channel closed");
                    return Err(StratumErrors::UpstreamShareForwardFailed {
                        error: "Upstream channel closed".to_string(),
                    });
                }
                Err(_) => {
                    error!("Upstream configure request timed out");
                    return Err(StratumErrors::UpstreamShareForwardFailed {
                        error: "Timeout waiting for upstream response".to_string(),
                    });
                }
            }
        }

        let params = match config_req_params.as_array() {
            Some(param_array) => param_array,
            None => {
                return Err(StratumErrors::InvalidMethodParams {
                    method: "mining.configure".to_string(),
                });
            }
        };
        if params.len() != 2 {
            return Err(StratumErrors::InvalidMethodParams {
                method: "mining.configure".to_string(),
            });
        }

        let features = match params[0].as_array() {
            Some(feature_arr) => feature_arr,
            None => {
                return Err(StratumErrors::ParamNotFound {
                    param: "feature_array".to_string(),
                    method: "mining.configure".to_string(),
                })
            }
        };
        let feature_names: Vec<String> = match features
            .iter()
            .map(|f| f.as_str().map(|s| s.to_string()))
            .collect::<Option<Vec<String>>>(){
                Some(feature_arr)=>feature_arr,
                None=>{
                    return Err(StratumErrors::ConfigureFeatureStringConversion { error: "Json value could not be converted to string in while handling mining.configure ".to_string() })
                }
            };
        info!(
            connection_id = %connection_id_hex,
            features = ?feature_names,
            "Mining features requested"
        );
        let config_map = match params[1].as_object() {
            Some(con_map) => con_map,
            None => {
                return Err(StratumErrors::ParamNotFound {
                    param: "configuration_map".to_string(),
                    method: "mining.config".to_string(),
                });
            }
        };
        info!(
            connection_id = %connection_id_hex,
            config = ?config_map,
            "Configuration map processed"
        );
        //Possible `req_params` under the request sent to server via client
        #[allow(unused)]
        let minimum_difficulty = config_map.get("minimum-difficulty.value").or(None);
        //Rollable version bits required by downstream
        // BIP310: the mask is optional and defaults to the full mask "ffffffff".
        let default_version_rolling_mask = json!("ffffffff");
        // Version-rolling params count only when the miner requests the extension.
        let version_rolling_requested = feature_names.iter().any(|f| f == "version-rolling");
        let version_rolling_mask = match config_map.get("version-rolling.mask") {
            Some(mask) if version_rolling_requested => Some(mask),
            None if version_rolling_requested => Some(&default_version_rolling_mask),
            _ => None,
        };
        //Minimum bits rollable of version
        let version_rolling_min_bit_count = config_map
            .get("version-rolling.min-bit-count")
            .filter(|_| version_rolling_requested);
        let mut rollable_version_bits = None;
        if let Some(mask_value) = version_rolling_mask {
            let mut mask_bytes: [u8; 4] = [0u8; 4];
            let version_rolling_mask_str = match mask_value.as_str() {
                Some(version_str) => version_str,
                None => {
                    return Err(StratumErrors::VersionRollingStringParseError {
                        error: "Version rolling mask could not be converted to string from provided bytes".to_string(),
                    });
                }
            };
            match hex::decode_to_slice(version_rolling_mask_str, &mut mask_bytes) {
                Ok(_) => {}
                Err(error) => {
                    return Err(StratumErrors::VersionRollingHexParseError {
                        error: error.to_string(),
                    });
                }
            };
            //Intersecting with the bits provided by the pool and miner's suggested one
            // `0x1FFFE000` is a reasonable default as it allows all 16 version bits to be used in `hex`
            rollable_version_bits = Some(u32::from_be_bytes(mask_bytes) & 0x1FFFE000);
        }
        // BIP310 defines `version-rolling.min-bit-count` as an integer >= 0.
        let mut min_bit_count = None;
        if let Some(min_bit_count_value) = version_rolling_min_bit_count {
            match min_bit_count_value
                .as_u64()
                .and_then(|count| u32::try_from(count).ok())
            {
                Some(count) => min_bit_count = Some(count),
                None => {
                    return Err(StratumErrors::VersionrollingMinBitCountHexParseError {
                        error: "version-rolling.min-bit-count is not a non-negative integer"
                            .to_string(),
                    });
                }
            }
        }
        // Save only once the whole request is valid, so the state matches this reply.
        self.version_rolling_mask = rollable_version_bits.map(|bits| format!("{:08x}", bits));
        self.version_rolling_min_bit = min_bit_count;
        self.channel_configured = true;
        // version-rolling is true only when it was requested and a mask was negotiated.
        let mut result = json!({
            "minimum-difficulty": false,
            "version-rolling": self.version_rolling_mask.is_some(),
        });
        if let Some(mask) = &self.version_rolling_mask {
            info!("Set version_rolling_mask: {}", mask);
            result["version-rolling.mask"] = json!(mask);
            result["version-rolling.min-bit-count"] =
                json!(self.version_rolling_min_bit.unwrap_or(0));
        }
        Ok(StratumResponses::StandardResponse {
            std_response: StandardResponse {
                id: Some(client_request_id),
                result: Some(result),
                error: None,
            },
        })
    }
    /// Handles the `mining.subscribe` request as per the Stratum protocol specification.
    ///
    /// This request is used by a mining client to subscribe to a Stratum server
    /// and obtain session-specific identifiers for further communication.
    /// Optionally, the client may pass a subscription ID to resume a previous
    /// session, potentially reusing the same `extranonce1`.
    /// # Request Format
    /// ```json
    /// ["<optional-subscription-id>"]
    /// ```
    ///
    /// # Response Format
    /// Returns a JSON array containing:
    /// 1. **Subscriptions** – An array of `(method, subscription_id)` tuples defining active subscriptions.
    /// 2. **ExtraNonce1** – Hex-encoded, per-connection unique string used in coinbase transaction construction.
    /// 3. **ExtraNonce2_size** – The number of bytes reserved for the client's `ExtraNonce2` counter.
    ///
    /// Example Response:
    /// ```json
    /// [
    ///   [["mining.set_difficulty", "34"], ["mining.notify", "12"]],
    ///   "1a2b3c4d",
    ///   16
    /// ]
    /// ```
    pub async fn handle_subscribe(
        &mut self,
        subscribe_req_params: &Value,
        client_request_id: u64,
    ) -> Result<StratumResponses, StratumErrors> {
        info!(
            connection_id = %format!("{:x}", self.connection_id()),
            params = ?subscribe_req_params,
            "Miner subscribing"
        );
        //TODO: dummy testing subscription IDs must be unique though can be changed accordingly these are just dummy values
        let subscriptions: Vec<(String, String)> = vec![
            (String::from("mining.set_difficulty"), String::from("34")),
            (String::from("mining.notify"), String::from("12")),
        ];
        self.subscribed = true;
        let extranonce1_hex_str = hex::encode(&self.extranonce1);

        // In audit mode with prefix, tell miner their rollable size
        let extranonce2_size_for_miner = if self.extranonce2_prefix.is_some() {
            self.miner_extranonce2_size
        } else {
            self.extranonce2_len
        };
        info!(
            "Subscribe response: mode={}, extranonce1={}, extranonce2_size={}, prefix={:?}",
            if self.is_proxy_mode {
                "AUDIT"
            } else {
                "BRAIDPOOL"
            },
            extranonce1_hex_str,
            extranonce2_size_for_miner,
            self.extranonce2_prefix.as_ref().map(|p| hex::encode(p))
        );

        Ok(StratumResponses::StandardResponse {
            std_response: StandardResponse::new_ok(
                Some(client_request_id),
                json!([
                    subscriptions,
                    extranonce1_hex_str,
                    extranonce2_size_for_miner
                ]),
            ),
        })
    }
}

static NEXT_CONNECTION_ID: AtomicU32 = AtomicU32::new(0);

impl DownstreamClient {
    pub fn new(network: PoolNetwork) -> Self {
        //ExtraNonce1. - Hex-encoded, per-connection unique string which will be used for creating generation transactions later.
        //4 bytes
        let connection_id = NEXT_CONNECTION_ID.fetch_add(1, Ordering::SeqCst);
        let mut extranonce1_bytes = [0; UPSTREAM_EXTRANONCE1_SIZE];
        rand::thread_rng().fill_bytes(&mut extranonce1_bytes);
        let extranonce1_hex = hex::encode(&extranonce1_bytes); // FIXME should be connection_id
        debug!(
            connection_id = %format!("{:x}", connection_id),
            extranonce1 = %extranonce1_hex,
            "Generated extranonce1 for new downstream connection"
        );
        DownstreamClient {
            authorized: false,
            downstream_ip: "0.0.0.0".to_string(),
            subscribed: false,
            suggest_difficulty_done: false,
            channel_configured: false,
            connection_id,
            extranonce1: Vec::from(extranonce1_bytes),
            extranonce_history: VecDeque::new(),
            version_rolling_mask: None,
            version_rolling_min_bit: None,
            extranonce2_len: EXTRANONCE2_SIZE,
            extranonce2_prefix: None,
            miner_extranonce2_size: EXTRANONCE2_SIZE,
            monitor_target: None,
            block_submission_tx: None,
            network,
            is_proxy_mode: false,
            payout_address: None,
            audit_miner_difficulty: None,
            share_counters: ShareCounters::default(),
        }
    }
}
/// Represents the Stratum server instance, which maintains configuration
/// and manages downstream client connections.
///
/// # Fields
/// * `stratum_config` - The configuration settings for the Stratum server.
/// * `downstream_connection_mapping` - Thread-safe mapping of downstream
///   miner connections, wrapped in `Arc<RwLock<...>>` to allow concurrent reads
///   (e.g. RPC, Notifier) while stratum holds a write lock only for add/remove.
#[derive(Debug)]
pub struct Server {
    stratum_config: StratumServerConfig,
    downstream_connection_mapping: Arc<RwLock<ConnectionMapping>>,
    block_submission_tx: Option<mpsc::UnboundedSender<BlockSubmissionRequest>>,
    /// Network this server runs on, propagated to every downstream connection
    network: PoolNetwork,
    /// Set to true once the 80% capacity warning has fired; re-arms when count drops below threshold.
    capacity_warned: bool,
}
///Types for the `mining.notify` jobs to be sent to the fellow connected downstream nodes
/// `SendToAll` broadcasts the most recently received `job` to the downstream nodes .
/// `SendLatestTemplateToNewDownstream` sends the latest available template to the most recent connected node so that
/// it can start working as soon as it is connected to the stratum service via `braidpool` .
pub enum NotifyCmd {
    SendToAll {
        template: BlockTemplate,
        merkle_branch_coinbase: Vec<Vec<u8>>,
        template_id: TemplateId,
        template_ready_at: std::time::Instant,
    },
    SendLatestTemplateToNewDownstream {
        new_downstream_addr: String,
        requested_at: std::time::Instant,
    },
    SendUpstreamJob {
        job_notification: crate::stratum::JobNotification,
        ready_at: std::time::Instant,
    },
    BroadcastDifficulty {
        difficulty: f64,
    },
    UpdateExtranonce {
        new_bead_hash: bitcoin::BlockHash,
    },
}
/// Represents a `mining.notify` job message in the Stratum protocol.
///
/// This struct contains all the parameters sent by the mining pool to a miner
/// when a new mining job is assigned. Miners use these values to construct
/// a candidate block header and start hashing.
///
/// # Fields
/// - `job_id` — Unique identifier for the mining job.
/// - `prevhash` — Hash of the previous block header (in reversed byte order).
/// - `coinbase1` — First half of the coinbase transaction before the extranonce.
/// - `coinbase2` — Second half of the coinbase transaction after the extranonce.
/// - `merkle_branches` — List of Merkle branches used to compute the Merkle root.
/// - `version` — Block version in hex.
/// - `nbits` — Compact target representation in hex.
/// - `ntime` — Current time in seconds since epoch (in hex).
/// - `clean_jobs` — If `true`, miner should drop all previous jobs and start fresh.
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct JobNotification {
    pub job_id: String,
    pub prevhash: String,
    pub coinbase1: String,
    pub coinbase2: String,
    pub merkle_branches: Vec<String>,
    pub version: String,
    pub nbits: String,
    pub ntime: String,
    pub clean_jobs: bool,
    pub coinbase_witness_commitment: Option<Witness>,
    pub parsed_bits: Option<bitcoin::CompactTarget>,
}
///`JobDetails` which are required for tracking of the jobs available to each downstream node
/// which is required during the job validation during `mining.submit` from the downstream node .
#[derive(Debug, Clone)]
pub struct JobDetails {
    pub blocktemplate: BlockTemplate,
    pub coinbase1: String,
    pub coinbase2: String,
    pub coinbase_merkle_path: Vec<String>,
    pub coinbase_witness_commitment: Option<Witness>,
    //Unix timestamp at which current job was sent to downstream miner
    pub job_sent_time: u32,
    pub is_upstream_job: bool,
}

/// Global job store shared across all miner connections.
///
/// Templates are stored once as `Arc<JobDetails>` and shared by pointer — no per-miner
/// cloning of `BlockTemplate` data. At 10k miners and 150ms bead rate, this brings
/// per-template memory from ~5GB (cloned) down to ~500KB (one allocation + pointers).
///
/// Eviction: when `capacity` is reached, the oldest job_id entry is removed. Template
/// data is only freed once no remaining job_id references that template_id, which
/// prevents `get` from returning stale entries for in-flight submits.
pub struct GlobalJobStore {
    jobs: HashMap<TemplateId, Arc<JobDetails>>,
    job_id_to_template: HashMap<u64, TemplateId>,
    next_job_id: u64,
    capacity: usize,
}

impl GlobalJobStore {
    pub fn new(capacity: usize) -> Self {
        Self {
            jobs: HashMap::new(),
            job_id_to_template: HashMap::new(),
            next_job_id: 0,
            capacity: capacity.max(1),
        }
    }

    pub fn clear_upstream_jobs(&mut self) {
        let upstream_template_ids: Vec<TemplateId> = self
            .job_id_to_template
            .values()
            .filter(|tid| matches!(tid, TemplateId::Upstream(_)))
            .cloned()
            .collect();

        if upstream_template_ids.is_empty() {
            return;
        }

        info!(
            count = %upstream_template_ids.len(),
            "Clearing stale upstream jobs from store due to disconnect"
        );

        self.job_id_to_template
            .retain(|_, tid| !matches!(tid, TemplateId::Upstream(_)));
        for tid in upstream_template_ids {
            self.jobs.remove(&tid);
        }
    }

    /// Insert a job into the store. Returns the assigned numeric job_id.
    ///
    /// Uses `entry().or_insert()` so if `template_id` already exists the existing
    /// `Arc` is reused instead of creating a duplicate allocation.
    pub fn insert(&mut self, template_id: TemplateId, job: Arc<JobDetails>) -> u64 {
        let job_id = self.next_job_id;
        debug!(job_id = %job_id, template_id = %template_id, "Inserting job into GlobalJobStore");

        // Evict oldest job_id when at capacity; only free template data if unreferenced.
        // Use the actual minimum key rather than (next_job_id - capacity) because
        // clear_upstream_jobs() can create holes in job_id_to_template that would
        // cause the arithmetic approach to miss the eviction target entirely.
        if self.job_id_to_template.len() >= self.capacity {
            if let Some(oldest_id) = self.job_id_to_template.keys().min().copied() {
                if let Some(old_template_id) = self.job_id_to_template.remove(&oldest_id) {
                    let still_referenced = self
                        .job_id_to_template
                        .values()
                        .any(|tid| tid == &old_template_id);
                    if !still_referenced {
                        self.jobs.remove(&old_template_id);
                        debug!(template_id = %old_template_id, "Evicted template from GlobalJobStore");
                    }
                }
            }
        }

        self.jobs.entry(template_id.clone()).or_insert(job);
        self.job_id_to_template.insert(job_id, template_id);
        self.next_job_id += 1;
        job_id
    }

    /// Looks up an upstream job by its original string ID.
    /// Returns an `Arc` clone so callers can drop the store lock before accessing data.
    pub fn get_by_string_job_id(
        &self,
        job_id_str: &str,
    ) -> Result<(Arc<JobDetails>, TemplateId), StratumErrors> {
        let tid = TemplateId::Upstream(job_id_str.to_string());
        self.jobs
            .get(&tid)
            .cloned()
            .map(|job| (job, tid))
            .ok_or_else(|| StratumErrors::MiningJobNotFound {
                job_id: None,
                template_id: None,
            })
    }

    /// Get job by template_id.
    pub fn get_by_template_id(
        &self,
        template_id: &TemplateId,
    ) -> Result<Arc<JobDetails>, StratumErrors> {
        self.jobs
            .get(template_id)
            .cloned()
            .ok_or_else(|| StratumErrors::MiningJobNotFound {
                job_id: None,
                template_id: Some(template_id.clone()),
            })
    }

    /// Returns an `Arc` clone for the job, allowing callers to drop the store lock
    /// before accessing template data.
    pub fn get_by_job_id(&self, job_id: u64) -> Result<Arc<JobDetails>, StratumErrors> {
        let template_id = self.job_id_to_template.get(&job_id).ok_or_else(|| {
            StratumErrors::MiningJobNotFound {
                job_id: Some(job_id),
                template_id: None,
            }
        })?;
        let job = self.jobs.get(template_id).cloned().ok_or_else(|| {
            StratumErrors::MiningJobNotFound {
                job_id: Some(job_id),
                template_id: Some(template_id.clone()),
            }
        })?;
        Ok(job)
    }

    /// Get template_id from numeric job_id for mining.submit validation.
    pub fn template_id_from_job_id(&self, job_id: u64) -> Option<TemplateId> {
        self.job_id_to_template.get(&job_id).cloned()
    }

    /// Returns the highest job_id currently mapped to `template_id`, or `None` if no
    /// live entry exists for that template.
    ///
    /// Used by the resend path to reuse an existing job_id for a reconnecting miner
    /// instead of minting a new one. Minting would advance `next_job_id`, eventually
    /// evicting the job_id that already-connected miners are submitting against.
    pub fn latest_job_id_for(&self, template_id: &TemplateId) -> Option<u64> {
        self.job_id_to_template
            .iter()
            .filter(|(_, tid)| **tid == *template_id)
            .map(|(&id, _)| id)
            .max()
    }
}
/// Per-miner backpressure state owned by the Notifier task.
///
/// Keyed by peer_addr in `Notifier::miner_states`. Lives across `SendToAll`
/// invocations, unlike `ConnectionInfo` which is cloned from the snapshot each round
/// and would silently reset any counters written to it.
#[derive(Debug, Default)]
struct MinerState {
    /// Consecutive job-send failures since the last successful send.
    consecutive_send_failures: u32,
    /// If true, the next successful send must carry `clean_jobs=true`
    /// so the miner abandons stale work immediately.
    needs_clean_jobs: bool,
    /// Lifetime count of jobs dropped for this miner due to queue backpressure.
    jobs_dropped: u64,
}

///`Notifier` that will serve the purpose of notifying the downstream nodes with the lates available jobs
/// for mining to take place via `mining.notify`.
///
pub struct Notifier {
    ///`IpcGBT` notification receiver whenever new `template` is fethced or tip is updated .
    notification_receiver: mpsc::Receiver<NotifyCmd>,
    /// Global job store shared across all miner connections.
    pub job_store: Arc<Mutex<GlobalJobStore>>,
    /// Persistent per-miner backpressure state, keyed by peer_addr.
    miner_states: HashMap<String, MinerState>,
}
///Since the prev_block_hash received in `gbt` is in BigEndian format it must be converted to `Little endian`.
fn _to_little_endian(hex_str: &str) -> String {
    hex_str
        .as_bytes()
        .chunks(2)
        .filter_map(|chunk| std::str::from_utf8(chunk).ok())
        .rev()
        .collect::<Vec<&str>>()
        .join("")
}
///Since the prev_block_hash received in `gbt` is in BigEndian format it must be converted to `Little endian`.
pub fn reverse_four_byte_chunks(hash_hex: &str) -> Result<String, StratumErrors> {
    if hash_hex.len() != 64 {
        return Err(StratumErrors::PrevHashNotReversed {
            error: "Hash length is incorrect".to_string(),
        });
    }
    let bytes = hex::decode(hash_hex).map_err(|e| StratumErrors::PrevHashNotReversed {
        error: format!("Failed to decode hash hex: {}", e),
    })?;
    // Reverse the byte order in 4-byte chunks
    let mut reversed_bytes = Vec::with_capacity(bytes.len());
    for chunk in bytes.chunks(4).rev() {
        reversed_bytes.extend_from_slice(chunk);
    }

    Ok(hex::encode(reversed_bytes))
}
impl Notifier {
    ///Spawning a new notifier instance .
    pub fn new(
        notification_rx: mpsc::Receiver<NotifyCmd>,
        job_store: Arc<Mutex<GlobalJobStore>>,
    ) -> Self {
        Self {
            notification_receiver: notification_rx,
            job_store,
            miner_states: HashMap::new(),
        }
    }
    ///Constructing the mining.notify template following the corrsponding attributes to be sent as a job to the downstream miner for
    ///mining to take place .
    ///
    /// **Job ID**. This is included when miners submit a results so work can be matched with proper transactions.
    ///
    /// **Hash of previous block**. Used to build the header.
    ///
    /// **Generation transaction (part 1)**. The miner inserts ExtraNonce1 and ExtraNonce2 after this section of the transaction data.
    ///
    /// **Generation transaction (part 2)**. The mine10-3-2025-Forwarding-shares-to-peersr appends this after the first part of the transaction data and the two ExtraNonce values.
    ///
    /// **List of merkle branches**. The generation transaction is hashed against the merkle branches to build the final merkle root.
    ///
    /// **Bitcoin block version**. Used in the block header.
    ///
    /// **nBits**. The encoded network difficulty. Used in the block header.
    ///
    /// **nTime**. The current time. nTime rolling should be supported, but should not increase faster than actual time.
    ///
    /// **Clean Jobs**. If true, miners should abort their current work and immediately use the new job, even if it degrades hashrate in the short term. If false, they can still use the current job, but should move to the new one as soon as possible without impacting hashrate.
    pub async fn construct_job_notification(
        clean_job: bool,
        mut notified_template: BlockTemplate,
        template_id: TemplateId,
        merkle_coinbase_branch: Vec<Vec<u8>>,
    ) -> Result<JobNotification, StratumErrors> {
        debug!(
            template_id = %template_id,
            clean_job = %clean_job,
            "Constructing JobNotification"
        );

        let coinbase_transaction = match notified_template.transactions.get_mut(0) {
            Some(tx) => tx,
            None => {
                error!(template_id = %template_id, "Template missing coinbase transaction");
                return Err(StratumErrors::JobNotificationNotConstructed {
                    job_template: notified_template,
                });
            }
        };
        let coinbase_witness_commitment = match coinbase_transaction.input.get(0) {
            Some(input) => input.witness.clone(),
            None => {
                error!(template_id = %template_id, "Coinbase transaction has no inputs");
                return Err(StratumErrors::InvalidCoinbase);
            }
        };
        if let Some(input) = coinbase_transaction.input.get_mut(0) {
            input.witness.clear();
        };
        let deserialized_coinbase = serialize::<Transaction>(&coinbase_transaction);
        debug!(
            template_id = %template_id,
            coinbase = ?coinbase_transaction,
            "Deserialized coinbase"
        );
        //For splitting of the coinbase we check for the extranonce_seperator we had inserted while reconstructing the coinbase during the
        //fetching of the template via IPC .
        let separator_pos = match deserialized_coinbase
            .as_slice()
            .windows(EXTRANONCE1_SIZE + EXTRANONCE2_SIZE)
            .position(|window| window == EXTRANONCE_SEPARATOR)
        {
            Some(pos) => pos,
            None => return Err(StratumErrors::InvalidCoinbase),
        };
        let coinbase_1 = hex::encode(&deserialized_coinbase[..separator_pos]);
        let coinbase_2 = hex::encode(
            &deserialized_coinbase[separator_pos + (EXTRANONCE1_SIZE + EXTRANONCE2_SIZE)..],
        );
        debug!(prefix_len = %coinbase_1.len(), suffix_len = %coinbase_2.len(), "Split coinbase transaction");
        //Constructing merkle root via merkle path .
        let mut merkle_branches: Vec<String> = Vec::new();
        let mut txids_hashes: Vec<Txid> = vec![];
        for tx in notified_template.transactions {
            txids_hashes.push(tx.compute_txid());
        }
        if merkle_coinbase_branch.len() != 0 {
            for sibling_node in merkle_coinbase_branch.iter() {
                let sibling_hex = hex::encode(sibling_node);
                merkle_branches.push(sibling_hex);
            }
        }
        debug!(
            template_id = %template_id,
            merkle_branches = ?merkle_branches,
            "Merkle branches are"
        );
        //Stratum accepts the prev block hash to be in little endian instead of big endian
        //therefore byte by byte reversal is required here .
        let prev_block_hash = notified_template.previousblockhash.to_string();
        let prev_block_hash_little_endian = match reverse_four_byte_chunks(prev_block_hash.as_str())
        {
            Ok(reversed_hash) => reversed_hash,
            Err(error) => {
                return Err(error);
            }
        };
        let bitcoin_block_version = notified_template.version.to_consensus();
        let bits = notified_template.bits;
        let time = notified_template.curtime;
        //Adding support for segwit coinbase
        Ok(JobNotification {
            job_id: template_id.to_string(),
            prevhash: prev_block_hash_little_endian,
            coinbase1: coinbase_1,
            coinbase2: coinbase_2,
            merkle_branches: merkle_branches,
            //converting the i32 version to hex string
            version: hex::encode(bitcoin_block_version.to_be_bytes()),
            //String is acceptable
            nbits: format!("{:08x}", bits.to_consensus()),
            //ntime is to be hex encoded
            ntime: hex::encode(time.to_be_bytes()),
            clean_jobs: clean_job,
            coinbase_witness_commitment: Some(coinbase_witness_commitment),
            parsed_bits: None,
        })
    }
    async fn send_upstream_job_notification_to_miner(
        peer_addr: &str,
        connection_entry: &ConnectionInfo,
        job_notification: &crate::stratum::JobNotification,
        job_store: &Arc<Mutex<GlobalJobStore>>,
    ) -> Result<(), StratumErrors> {
        let mut job_store_guard = job_store.lock().await;
        let compact_bits = match job_notification.parsed_bits {
            Some(bits) => bits,
            None => {
                error!(
                    peer = %peer_addr,
                    job_id = %job_notification.job_id,
                    "Upstream job missing parsed_bits, attempting hex parse"
                );

                // Try fallback parse, but this indicates upstream handler issue
                bitcoin::CompactTarget::from_hex(&job_notification.nbits).map_err(|e| {
                    StratumErrors::InvalidMethodParams {
                        method: format!("Invalid nbits in upstream job: {}", e),
                    }
                })?
            }
        };
        let mut template = crate::stratum::BlockTemplate::default();
        template.bits = compact_bits;
        let version_u32 = u32::from_str_radix(&job_notification.version, 16).map_err(|e| {
            StratumErrors::InvalidMethodParams {
                method: format!("Invalid version hex: {}", e),
            }
        })?;
        template.version = bitcoin::block::Version::from_consensus(version_u32 as i32);
        match hex::decode(&job_notification.prevhash) {
            Ok(bytes) => {
                if bytes.len() == 32 {
                    let mut hash_bytes = [0u8; 32];
                    hash_bytes.copy_from_slice(&bytes);
                    template.previousblockhash = bitcoin::BlockHash::from_byte_array(hash_bytes);
                } else {
                    return Err(StratumErrors::InvalidMethodParams {
                        method: format!("Invalid prevhash length: {}", bytes.len()),
                    });
                }
            }
            Err(e) => {
                return Err(StratumErrors::InvalidMethodParams {
                    method: format!("Failed to decode prevhash: {}", e),
                });
            }
        }
        let unix_timestamp = u32::from_str_radix(&job_notification.ntime, 16).unwrap_or_else(|e| {
            warn!(
                peer = %peer_addr,
                ntime = %job_notification.ntime,
                error = %e,
                "Failed to parse ntime from upstream job, using current time as fallback"
            );
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_secs() as u32)
                .unwrap_or(0)
        });
        template.curtime = unix_timestamp;
        let template_id = TemplateId::from_upstream_string(&job_notification.job_id);
        // Skip insert if already cached — re-inserting burns a job_id slot
        // without adding data, exhausting capacity under frequent reconnects.
        if job_store_guard.get_by_template_id(&template_id).is_err() {
            let job_details = crate::stratum::JobDetails {
                blocktemplate: template,
                coinbase1: job_notification.coinbase1.clone(),
                coinbase2: job_notification.coinbase2.clone(),
                coinbase_merkle_path: job_notification.merkle_branches.clone(),
                coinbase_witness_commitment: job_notification.coinbase_witness_commitment.clone(),
                job_sent_time: unix_timestamp,
                is_upstream_job: true,
            };
            job_store_guard.insert(template_id, Arc::new(job_details));
        }
        // Wire job_id sent to the miner is the upstream's original string — unchanged
        let upstream_job_id = &job_notification.job_id;
        let job_notification_response = serde_json::json!({
            "method": "mining.notify",
            "params": [
                upstream_job_id,
                job_notification.prevhash,
                job_notification.coinbase1,
                job_notification.coinbase2,
                job_notification.merkle_branches,
                job_notification.version,
                job_notification.nbits,
                job_notification.ntime,
                job_notification.clean_jobs
            ]
        });
        let json_str = serde_json::to_string(&job_notification_response).map_err(|e| {
            StratumErrors::InvalidMethodParams {
                method: format!("Failed to serialize job notification: {}", e),
            }
        })?;
        connection_entry
            .sender
            .try_send(json_str.clone())
            .map_err(|e| StratumErrors::NotifyMessageNotSent {
                error: format!("Failed to send upstream job to {}: {}", peer_addr, e),
                msg: json_str,
                msg_type: "UpstreamJob".to_string(),
            })?;
        info!(
            "Sent upstream job {} to {} (bits: {})",
            upstream_job_id, peer_addr, job_notification.nbits
        );

        Ok(())
    }

    /// Builds an `Arc<JobDetails>` for a Braidpool-originated job.
    ///
    /// Strips the coinbase placeholder (index 0) from `template`, then wraps the
    /// result with wire fields from `notification` and the supplied timestamp.
    /// Both the broadcast path and the resend path use this so `is_upstream_job`
    /// and the construction logic live in one place.
    fn build_local_job_details(
        template: &BlockTemplate,
        notification: &JobNotification,
        unix_timestamp: u32,
    ) -> Arc<JobDetails> {
        let mut t = template.clone();
        t.transactions.remove(0);
        Arc::new(JobDetails {
            blocktemplate: t,
            coinbase1: notification.coinbase1.clone(),
            coinbase2: notification.coinbase2.clone(),
            coinbase_merkle_path: notification.merkle_branches.clone(),
            coinbase_witness_commitment: notification.coinbase_witness_commitment.clone(),
            job_sent_time: unix_timestamp,
            is_upstream_job: false,
        })
    }

    /// Broadcasts mining jobs to downstream miners.
    ///
    /// Handles two commands: new template → broadcast to all connected miners;
    /// miner reconnect → send current template to the reconnecting miner only.
    pub async fn run_notifier(
        &mut self,
        downstream_connection_map: Arc<RwLock<ConnectionMapping>>,
        latest_template_arc: &mut Arc<Mutex<BlockTemplate>>,
        latest_template_merkle_branch_arc: &mut Arc<Mutex<Vec<Vec<u8>>>>,
        latest_template_id: Arc<Mutex<TemplateId>>,
        upstream_cache: Option<Arc<tokio::sync::RwLock<crate::upstream_pool::UpstreamCache>>>,
        audit_dag: Option<Arc<Mutex<crate::audit::AuditDAG>>>,
    ) -> Result<(), StratumErrors> {
        debug!("Stratum notifier task started");
        while let Some(notification_command) = self.notification_receiver.recv().await {
            match notification_command {
                //Whenever a new template is received it is broadcasted across all the downstream nodes connected .
                NotifyCmd::SendToAll {
                    template,
                    merkle_branch_coinbase,
                    template_id,
                    template_ready_at,
                } => {
                    debug!(
                        template_id = %template_id,
                        "Received new block template"
                    );
                    let connection_snapshot = downstream_connection_map
                        .read()
                        .await
                        .downstream_channel_mapping
                        .clone();

                    // Prune state for peers that disconnected without hitting the
                    // jobs-dropped threshold (clean disconnect, no Closed error observed).
                    // Prevents stale jobs_dropped / flagged state from carrying over on reconnect.
                    self.miner_states.retain(|addr, state| {
                        if connection_snapshot.contains_key(addr) {
                            return true;
                        }
                        if state.jobs_dropped > 0 {
                            info!(
                                peer = %addr,
                                jobs_dropped = state.jobs_dropped,
                                "Discarding state for cleanly disconnected miner"
                            );
                        }
                        false
                    });

                    if connection_snapshot.is_empty() {
                        debug!("No miners connected, skipping job notification");
                        continue;
                    }

                    let clean_job = false;
                    let job_notification = match Self::construct_job_notification(
                        clean_job,
                        template.clone(),
                        template_id.clone(),
                        merkle_branch_coinbase.clone(),
                    )
                    .await
                    {
                        Ok(job) => job,
                        Err(e) => {
                            error!(
                                template_id = %template_id,
                                error = %e,
                                "Failed to construct job notification"
                            );
                            continue;
                        }
                    };

                    let unix_timestamp = {
                        let current_system_time = std::time::SystemTime::now();
                        match current_system_time.duration_since(UNIX_EPOCH) {
                            Ok(duration) => match duration.as_secs().to_u32() {
                                Some(ts) => ts,
                                None => {
                                    error!("System timestamp overflow");
                                    continue;
                                }
                            },
                            Err(error) => {
                                return Err(StratumErrors::ErrorFetchingCurrentUNIXTimestamp {
                                    error: error.to_string(),
                                })
                            }
                        }
                    };

                    let job_details =
                        Self::build_local_job_details(&template, &job_notification, unix_timestamp);

                    let numeric_job_id =
                        self.job_store.lock().await.insert(template_id, job_details);

                    for (peer_adr, connection_info) in &connection_snapshot {
                        let connection_id_hex = format!("{:x}", connection_info.connection_id);
                        let job_notification = job_notification.clone();
                        // Per-miner state persists across SendToAll rounds.
                        // ConnectionInfo is a snapshot clone and cannot hold this.
                        let miner_state = self.miner_states.entry(peer_adr.clone()).or_default();

                        // If this miner missed jobs, force a clean restart so
                        // it abandons stale work on the next successful delivery.
                        let clean_jobs_for_miner =
                            job_notification.clean_jobs || miner_state.needs_clean_jobs;

                        let job_notification_response = JobNotificationResponse {
                            method: "mining.notify".to_string(),
                            params: json!([
                                numeric_job_id.to_string(),
                                job_notification.prevhash,
                                job_notification.coinbase1,
                                job_notification.coinbase2,
                                job_notification.merkle_branches,
                                job_notification.version,
                                job_notification.nbits,
                                job_notification.ntime,
                                clean_jobs_for_miner,
                            ]),
                        };

                        let job_notification_json =
                            match serde_json::to_string(&job_notification_response) {
                                Ok(json) => json,
                                Err(e) => {
                                    error!(error = %e, "Failed to serialize job notification");
                                    continue;
                                }
                            };
                        match connection_info.sender.try_send(job_notification_json) {
                            Ok(_) => {
                                miner_state.consecutive_send_failures = 0;
                                miner_state.needs_clean_jobs = false;
                                let latency_us = template_ready_at.elapsed().as_micros();
                                let queue_depth =
                                    DOWNSTREAM_CHANNEL_CAPACITY - connection_info.sender.capacity();
                                debug!(
                                    connection_id = %connection_id_hex,
                                    peer = %peer_adr,
                                    job_id = %numeric_job_id,
                                    latency_us = %latency_us,
                                    queue_depth = %queue_depth,
                                    "mining.notify enqueued for miner"
                                );
                                trace!(
                                    connection_id = %connection_id_hex,
                                    peer = %peer_adr,
                                    job_id = %numeric_job_id,
                                    "Dispatched job to peer"
                                );
                            }
                            Err(mpsc::error::TrySendError::Full(_)) => {
                                miner_state.consecutive_send_failures += 1;
                                miner_state.needs_clean_jobs = true;
                                miner_state.jobs_dropped += 1;
                                warn!(
                                    connection_id = %connection_id_hex,
                                    peer = %peer_adr,
                                    consecutive_failures = miner_state.consecutive_send_failures,
                                    jobs_dropped = miner_state.jobs_dropped,
                                    "Job dropped — miner outbound queue full"
                                );
                                if miner_state.consecutive_send_failures
                                    >= crate::MAX_CONSECUTIVE_SEND_FAILURES
                                {
                                    warn!(
                                        connection_id = %connection_id_hex,
                                        peer = %peer_adr,
                                        jobs_dropped = miner_state.jobs_dropped,
                                        "Disconnecting slow miner after {} consecutive failures",
                                        crate::MAX_CONSECUTIVE_SEND_FAILURES
                                    );
                                    // Use control_tx — a separate low-traffic channel (cap 10) that
                                    // lands even when the data queue (cap 1024) is full.
                                    if connection_info
                                        .control_tx
                                        .try_send(ControlMsg::Disconnect)
                                        .is_err()
                                    {
                                        warn!(
                                            peer = %peer_adr,
                                            "Disconnect signal dropped — control channel full; socket will self-close on timeout"
                                        );
                                    }
                                    self.miner_states.remove(peer_adr);
                                }
                            }
                            Err(mpsc::error::TrySendError::Closed(_)) => {
                                if let Some(state) = self.miner_states.remove(peer_adr) {
                                    if state.jobs_dropped > 0 {
                                        info!(
                                            peer = %peer_adr,
                                            jobs_dropped = state.jobs_dropped,
                                            "Miner channel closed — lifetime jobs dropped"
                                        );
                                    }
                                }
                                debug!(peer = %peer_adr, "Miner channel closed during notify");
                            }
                        }
                    }
                }

                NotifyCmd::SendLatestTemplateToNewDownstream {
                    new_downstream_addr,
                    requested_at,
                } => {
                    if let Some(cache_lock) = &upstream_cache {
                        let cache = cache_lock.read().await;
                        if let Some(job_notification) = cache.get_latest_job() {
                            info!(
                                "Sending cached upstream job {} to new miner {}",
                                job_notification.job_id, new_downstream_addr
                            );

                            let connection_entry = {
                                let current_downstream_mapping =
                                    downstream_connection_map.read().await;
                                current_downstream_mapping
                                    .downstream_channel_mapping
                                    .get(&new_downstream_addr)
                                    .cloned()
                            };

                            if let Some(connection_entry) = connection_entry {
                                match Self::send_upstream_job_notification_to_miner(
                                    &new_downstream_addr,
                                    &connection_entry,
                                    &job_notification,
                                    &self.job_store,
                                )
                                .await
                                {
                                    Ok(_) => {
                                        let latency_us = requested_at.elapsed().as_micros();
                                        let queue_depth = DOWNSTREAM_CHANNEL_CAPACITY
                                            - connection_entry.sender.capacity();
                                        debug!(
                                            peer = %new_downstream_addr,
                                            job_id = %job_notification.job_id,
                                            latency_us = %latency_us,
                                            queue_depth = %queue_depth,
                                            "mining.notify (upstream) enqueued for new miner"
                                        );
                                    }
                                    Err(e) => {
                                        error!(
                                            peer = %new_downstream_addr,
                                            error = %e,
                                            "Failed to send cached upstream job"
                                        );
                                    }
                                }
                            } else {
                                warn!(
                                    peer = %new_downstream_addr,
                                    "Connection not found for new downstream"
                                );
                            }
                            continue;
                        }
                    }
                    let current_template_id = latest_template_id.lock().await.clone();
                    let connection_entry = {
                        let current_downstream_mapping = downstream_connection_map.read().await;
                        current_downstream_mapping
                            .downstream_channel_mapping
                            .get(&new_downstream_addr)
                            .cloned()
                    };
                    let connection_entry = match connection_entry {
                        Some(entry) => entry,
                        None => {
                            warn!(peer = %new_downstream_addr, "Mining peer not found in connection mapping — skipping");
                            continue;
                        }
                    };
                    let connection_id_hex = format!("{:x}", connection_entry.connection_id);

                    let is_empty_template = match current_template_id {
                        TemplateId::Braidpool(0) => true,
                        TemplateId::Upstream(ref s) if s == "0" => true,
                        _ => false,
                    };

                    if is_empty_template {
                        warn!(
                            connection_id = %connection_id_hex,
                            "No templates generated yet for new miner"
                        );
                        continue; // Skip but keep notifier running
                    }

                    // Hold both locks simultaneously (same order as ipc_template_consumer)
                    // so the (template, merkle-branch) pair is always consistent.
                    let (latest_template, latest_template_merkle_branch) = {
                        let template_guard = latest_template_arc.lock().await;
                        let merkle_guard = latest_template_merkle_branch_arc.lock().await;
                        (template_guard.clone(), merkle_guard.clone())
                    };
                    if latest_template.transactions.is_empty() {
                        warn!(
                            "Empty template for {}, will receive next upstream job",
                            new_downstream_addr
                        );
                        continue;
                    }
                    info!(
                        connection_id = %connection_id_hex,
                        template_id = %current_template_id,
                        "Sending existing latest template to new miner"
                    );

                    // construct_job_notification is needed in both branches below for the
                    // wire fields (prevhash, coinbase1/2, etc.) even when reusing a job_id.
                    let clean_job = false;
                    let job_notification = Self::construct_job_notification(
                        clean_job,
                        latest_template.clone(),
                        current_template_id.clone(),
                        latest_template_merkle_branch,
                    )
                    .await;

                    // Reuse the existing job_id for this template so reconnects don't
                    // evict slots that already-connected miners are actively submitting.
                    let existing_job_id = self
                        .job_store
                        .lock()
                        .await
                        .latest_job_id_for(&current_template_id);

                    let serialized_notification: Result<(u64, String), StratumErrors> =
                        match job_notification {
                            Ok(job) => {
                                let numeric_job_id = match existing_job_id {
                                    Some(id) => id,
                                    None => {
                                        // Template was never stored — broadcast arrived while
                                        // no miners were connected. Build and insert now.
                                        let unix_timestamp = {
                                            let current_system_time = std::time::SystemTime::now();
                                            match current_system_time.duration_since(UNIX_EPOCH) {
                                                Ok(duration) => match duration.as_secs().to_u32() {
                                                    Some(ts) => ts,
                                                    None => {
                                                        error!("System timestamp overflow for new miner notification");
                                                        continue;
                                                    }
                                                },
                                                Err(error) => {
                                                    return Err(StratumErrors::ErrorFetchingCurrentUNIXTimestamp {
                                                        error: error.to_string(),
                                                    })
                                                }
                                            }
                                        };
                                        let job_details = Self::build_local_job_details(
                                            &latest_template,
                                            &job,
                                            unix_timestamp,
                                        );
                                        self.job_store
                                            .lock()
                                            .await
                                            .insert(current_template_id, job_details)
                                    }
                                };
                                let job_notification_response = JobNotificationResponse {
                                    method: "mining.notify".to_string(),
                                    params: json!([
                                        numeric_job_id.to_string(),
                                        job.prevhash,
                                        job.coinbase1,
                                        job.coinbase2,
                                        job.merkle_branches,
                                        job.version,
                                        job.nbits,
                                        job.ntime,
                                        job.clean_jobs
                                    ]),
                                };
                                serde_json::to_string(&job_notification_response)
                                    .map(|serialized| (numeric_job_id, serialized))
                                    .map_err(|_| StratumErrors::JobNotificationNotConstructed {
                                        job_template: latest_template.clone(),
                                    })
                            }
                            Err(error) => Err(error),
                        };
                    let (numeric_job_id, job_notification) = match serialized_notification {
                        Ok(job) => job,
                        Err(error) => {
                            error!(
                                peer = %new_downstream_addr,
                                error = %error,
                                "Failed to build job notification for new miner — skipping"
                            );
                            continue;
                        }
                    };
                    // Fresh connection — queue should always be empty. try_send
                    // avoids blocking the Notifier task on a pathological new peer.
                    // Failures here are per-miner; log and continue so one bad
                    // new connection cannot kill notifications for everyone else.
                    match connection_entry.sender.try_send(job_notification) {
                        Ok(_) => {
                            let latency_us = requested_at.elapsed().as_micros();
                            let queue_depth =
                                DOWNSTREAM_CHANNEL_CAPACITY - connection_entry.sender.capacity();
                            debug!(
                                peer = %new_downstream_addr,
                                job_id = %numeric_job_id,
                                latency_us = %latency_us,
                                queue_depth = %queue_depth,
                                "mining.notify enqueued for new miner"
                            );
                        }
                        Err(mpsc::error::TrySendError::Full(_)) => {
                            warn!(
                                peer = %new_downstream_addr,
                                "New miner queue unexpectedly full on initial job send — skipping"
                            );
                        }
                        Err(mpsc::error::TrySendError::Closed(_)) => {
                            warn!(
                                peer = %new_downstream_addr,
                                "New miner disconnected before receiving initial job — skipping"
                            );
                        }
                    }
                }

                NotifyCmd::SendUpstreamJob {
                    job_notification,
                    ready_at,
                } => {
                    let compact_bits = match job_notification.parsed_bits {
                        Some(bits) => bits,
                        None => {
                            error!(
                                "Upstream job {} has no parsed bits, this would cause share spam, skipping...", 
                                job_notification.job_id
                            );
                            error!("   Raw nbits from upstream: '{}'", job_notification.nbits);
                            // Don't broadcast invalid jobs, miners would submit invalid shares
                            continue;
                        }
                    };
                    let mut base_template = crate::stratum::BlockTemplate::default();
                    base_template.bits = compact_bits;
                    if let Ok(version_u32) = u32::from_str_radix(&job_notification.version, 16) {
                        base_template.version =
                            bitcoin::block::Version::from_consensus(version_u32 as i32);
                    }
                    match hex::decode(&job_notification.prevhash) {
                        Ok(bytes) => {
                            if bytes.len() == 32 {
                                let mut hash_bytes = [0u8; 32];
                                hash_bytes.copy_from_slice(&bytes);
                                base_template.previousblockhash =
                                    bitcoin::BlockHash::from_byte_array(hash_bytes);
                            } else {
                                error!("Invalid upstream prevhash length: {}", bytes.len());
                                continue;
                            }
                        }
                        Err(e) => {
                            error!("Failed to decode upstream prevhash in notifier: {}", e);
                            continue;
                        }
                    }
                    let unix_timestamp = match u32::from_str_radix(&job_notification.ntime, 16) {
                        Ok(ts) => ts,
                        Err(e) => {
                            error!(
                                job_id = %job_notification.job_id,
                                ntime = %job_notification.ntime,
                                error = %e,
                                "Upstream job has malformed ntime, skipping broadcast to prevent invalid shares"
                            );
                            continue;
                        }
                    };
                    let current_system_time = std::time::SystemTime::now()
                        .duration_since(std::time::UNIX_EPOCH)
                        .map(|d| d.as_secs() as u32)
                        .unwrap_or(0);
                    base_template.curtime = unix_timestamp;

                    let downstream_channel_mapping = downstream_connection_map
                        .read()
                        .await
                        .downstream_channel_mapping
                        .clone();

                    // Prune state for peers that disconnected cleanly since the last SendToAll.
                    self.miner_states.retain(|addr, state| {
                        if downstream_channel_mapping.contains_key(addr) {
                            return true;
                        }
                        if state.jobs_dropped > 0 {
                            info!(
                                peer = %addr,
                                jobs_dropped = state.jobs_dropped,
                                "Discarding state for cleanly disconnected miner"
                            );
                        }
                        false
                    });

                    let miner_count = downstream_channel_mapping.len();
                    if miner_count == 0 {
                        debug!(
                            job_id = %job_notification.job_id,
                            "No miners connected, skipping upstream job broadcast"
                        );
                        continue;
                    }

                    let template_id = TemplateId::from_upstream_string(&job_notification.job_id);
                    let job_details = Arc::new(crate::stratum::JobDetails {
                        blocktemplate: base_template,
                        coinbase1: job_notification.coinbase1.clone(),
                        coinbase2: job_notification.coinbase2.clone(),
                        coinbase_merkle_path: job_notification.merkle_branches.clone(),
                        coinbase_witness_commitment: job_notification
                            .coinbase_witness_commitment
                            .clone(),
                        job_sent_time: current_system_time,
                        is_upstream_job: true,
                    });
                    self.job_store.lock().await.insert(template_id, job_details);

                    // Wire job_id sent to miners is the upstream's original string — unchanged
                    let upstream_job_id = &job_notification.job_id;

                    // Broadcast to all connected miners
                    for (peer_addr, downstream_channel) in &downstream_channel_mapping {
                        let miner_state = self.miner_states.entry(peer_addr.clone()).or_default();

                        // If this miner missed jobs, force a clean restart so it
                        // abandons stale work on the next successful delivery.
                        let clean_jobs_for_miner =
                            job_notification.clean_jobs || miner_state.needs_clean_jobs;

                        let job_notification_response = serde_json::json!({
                            "method": "mining.notify",
                            "params": [
                                upstream_job_id,
                                job_notification.prevhash,
                                job_notification.coinbase1,
                                job_notification.coinbase2,
                                job_notification.merkle_branches,
                                job_notification.version,
                                job_notification.nbits,
                                job_notification.ntime,
                                clean_jobs_for_miner
                            ]
                        });
                        let job_notification_str = match serde_json::to_string(
                            &job_notification_response,
                        ) {
                            Ok(s) => s,
                            Err(e) => {
                                error!(error = %e, "Failed to serialize upstream job notification");
                                continue;
                            }
                        };
                        match downstream_channel.sender.try_send(job_notification_str) {
                            Ok(_) => {
                                miner_state.consecutive_send_failures = 0;
                                miner_state.needs_clean_jobs = false;
                                let latency_us = ready_at.elapsed().as_micros();
                                let queue_depth = DOWNSTREAM_CHANNEL_CAPACITY
                                    - downstream_channel.sender.capacity();
                                debug!(
                                    peer = %peer_addr,
                                    job_id = %upstream_job_id,
                                    latency_us = %latency_us,
                                    queue_depth = %queue_depth,
                                    "mining.notify (upstream) enqueued for miner"
                                );
                                info!(
                                    peer = %peer_addr,
                                    job_id = %upstream_job_id,
                                    "Sent upstream job to miner"
                                );
                            }
                            Err(mpsc::error::TrySendError::Full(_)) => {
                                miner_state.consecutive_send_failures += 1;
                                miner_state.needs_clean_jobs = true;
                                miner_state.jobs_dropped += 1;
                                warn!(
                                    peer = %peer_addr,
                                    consecutive_failures = miner_state.consecutive_send_failures,
                                    jobs_dropped = miner_state.jobs_dropped,
                                    "Upstream job dropped — miner outbound queue full"
                                );
                                if miner_state.consecutive_send_failures
                                    >= crate::MAX_CONSECUTIVE_SEND_FAILURES
                                {
                                    warn!(
                                        peer = %peer_addr,
                                        jobs_dropped = miner_state.jobs_dropped,
                                        "Disconnecting slow miner after {} consecutive failures",
                                        crate::MAX_CONSECUTIVE_SEND_FAILURES
                                    );
                                    if downstream_channel
                                        .control_tx
                                        .try_send(ControlMsg::Disconnect)
                                        .is_err()
                                    {
                                        warn!(
                                            peer = %peer_addr,
                                            "Disconnect signal dropped — control channel full; socket will self-close on timeout"
                                        );
                                    }
                                    self.miner_states.remove(peer_addr);
                                }
                            }
                            Err(mpsc::error::TrySendError::Closed(_)) => {
                                if let Some(state) = self.miner_states.remove(peer_addr) {
                                    if state.jobs_dropped > 0 {
                                        info!(
                                            peer = %peer_addr,
                                            jobs_dropped = state.jobs_dropped,
                                            "Miner channel closed during upstream notify — lifetime jobs dropped"
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
                NotifyCmd::UpdateExtranonce { new_bead_hash } => {
                    info!(
                        bead_hash = %new_bead_hash,
                        "Updating extranonce1 for all miners with new bead commitment"
                    );
                    let (
                        old_commitment_bytes,
                        new_commitment,
                        upstream_ext1_bytes,
                        downstream_mapping,
                        assigned_prefixes,
                    ) = {
                        let mut mapping = downstream_connection_map.write().await;
                        let old = mapping.current_bead_commitment.clone();
                        mapping.update_bead_commitment(new_bead_hash);
                        let new = mapping.get_current_bead_commitment();
                        let upstream = if let Some(ref s) = mapping.upstream_extranonce1 {
                            match hex::decode(s) {
                                Ok(bytes) => Some(bytes),
                                Err(e) => {
                                    error!(error = %e, upstream = %s, "Failed to decode upstream extranonce");
                                    None
                                }
                            }
                        } else {
                            None
                        };
                        let downstream = mapping.downstream_channel_mapping.clone();
                        let prefixes = mapping.assigned_prefixes.clone();
                        (old, new, upstream, downstream, prefixes)
                    };

                    if let Some(ref audit_dag_arc) = audit_dag {
                        let mut dag = audit_dag_arc.lock().await;
                        for (peer_addr, miner_state) in dag.miner_states.iter_mut() {
                            if miner_state.current_commitment.commitment_bytes
                                != new_commitment.as_slice()
                            {
                                miner_state.previous_commitment =
                                    Some(miner_state.current_commitment.clone());
                                miner_state.current_commitment =
                                    crate::audit::AuditCommitment::from_hash_prefix(
                                        &new_commitment,
                                    );
                                debug!(
                                    peer = %peer_addr,
                                    old = %hex::encode(&old_commitment_bytes),
                                    new = %hex::encode(&new_commitment),
                                    "Updated miner commitment with fallback"
                                );
                            } else {
                                debug!(peer = %peer_addr, "Skipping duplicate commitment update");
                            }
                        }
                    }

                    if let Some(upstream_bytes) = upstream_ext1_bytes {
                        let mut failed_peers = Vec::new();
                        for (peer_addr, connection_entry) in downstream_mapping.iter() {
                            if let Some(&prefix_u16) = assigned_prefixes.get(peer_addr) {
                                let prefix_bytes = prefix_u16.to_be_bytes().to_vec();
                                let mut new_extranonce1 = upstream_bytes.clone();
                                new_extranonce1.extend_from_slice(&prefix_bytes);
                                new_extranonce1.extend_from_slice(&new_commitment);

                                let new_extranonce1_hex = hex::encode(&new_extranonce1);
                                if let Err(e) = connection_entry.control_tx.try_send(
                                    crate::stratum::ControlMsg::UpdateExtranonce(
                                        new_extranonce1.clone(),
                                    ),
                                ) {
                                    error!(peer = %peer_addr, "Failed to send internal control msg: {}. Flagging for disconnect.", e);
                                    failed_peers.push(peer_addr.clone());
                                    continue;
                                }
                                let set_extranonce_msg = serde_json::json!({
                                    "id": null,
                                    "method": "mining.set_extranonce",
                                    "params": [new_extranonce1_hex, 1]
                                });
                                if let Err(e) = connection_entry
                                    .sender
                                    .try_send(serde_json::to_string(&set_extranonce_msg).unwrap())
                                {
                                    error!(peer = %peer_addr, "Miner buffer full or closed. Disconnecting: {}", e);
                                    failed_peers.push(peer_addr.clone());
                                } else {
                                    info!(peer = %peer_addr, commitment = %hex::encode(&new_commitment), "Sent mining.set_extranonce");
                                }
                            }
                        }
                        if !failed_peers.is_empty() {
                            let mut mapping = downstream_connection_map.write().await;
                            for peer in failed_peers {
                                mapping.disconnect_peer(
                                    &peer,
                                    "Failed to update extranonce, stale connection",
                                );
                            }
                        }
                    } else {
                        warn!("Cannot update extranonce, upstream not configured");
                    }
                }

                NotifyCmd::BroadcastDifficulty { difficulty } => {
                    info!("Broadcasting difficulty {} to all miners", difficulty);

                    let set_difficulty_msg = serde_json::json!({
                        "method": "mining.set_difficulty",
                        "params": [difficulty]
                    });

                    let downstream_channel_mapping = downstream_connection_map
                        .read()
                        .await
                        .downstream_channel_mapping
                        .clone();

                    for (peer_addr, channel) in downstream_channel_mapping.iter() {
                        match channel
                            .sender
                            .try_send(serde_json::to_string(&set_difficulty_msg).unwrap())
                        {
                            Ok(_) => {
                                info!("Sent difficulty {} to {}", difficulty, peer_addr);
                            }
                            Err(mpsc::error::TrySendError::Full(_)) => {
                                warn!(
                                    peer = %peer_addr,
                                    "Difficulty update dropped — miner queue full"
                                );
                            }
                            Err(mpsc::error::TrySendError::Closed(_)) => {
                                warn!(
                                    peer = %peer_addr,
                                    "Difficulty update dropped — miner disconnected"
                                );
                            }
                        }
                    }
                }
            }
        }

        warn!("Notifier channel closed, exiting...");
        Ok(())
    }
}

#[derive(Debug, Clone)]
pub struct PrefixStats {
    pub total_assigned: usize,
    pub available_for_reuse: usize,
    pub next_new_prefix: u16,
    pub total_capacity: u16,
}

impl PrefixStats {
    pub fn utilization_percentage(&self) -> f64 {
        (self.total_assigned as f64 / self.total_capacity as f64) * 100.0
    }
}
pub enum ControlMsg {
    UpdateExtranonce(Vec<u8>),
    /// Force-close the miner's connection. Sent via the low-traffic control
    /// channel so it lands even when the data channel (capacity 1024) is full.
    Disconnect,
}

///Connection information associated with each downstream peer associated along with the mapped `Sender_channel` for sending downstream responses and communication.
#[derive(Debug, Clone)]
pub struct ConnectionInfo {
    pub connection_id: u32,
    pub sender: mpsc::Sender<String>,
    pub control_tx: mpsc::Sender<ControlMsg>,
}

#[derive(Debug, Clone)]
pub struct ConnectionMapping {
    pub downstream_channel_mapping: HashMap<String, ConnectionInfo>,
    pub upstream_extranonce1: Option<String>,
    pub upstream_extranonce2_size: Option<usize>,
    pub upstream_difficulty: Option<f64>,
    worker_to_peer: HashMap<String, String>,
    pub upstream_connected: bool,
    /// Counter for assigning unique extranonce2 prefixes in audit mode, wraps around at 65535 (2 bytes)
    next_extranonce2_prefix: u16,
    /// Track assigned prefixes to detect reuse, peer_addr -> prefix
    pub assigned_prefixes: HashMap<String, u16>,
    /// Pool of released prefixes available for reuse
    available_prefixes: std::collections::VecDeque<u16>,
    pub current_bead_commitment: Vec<u8>,
}

impl ConnectionMapping {
    pub fn new() -> Self {
        ConnectionMapping {
            downstream_channel_mapping: HashMap::new(),
            upstream_extranonce1: None,
            upstream_extranonce2_size: None,
            upstream_difficulty: None,
            worker_to_peer: HashMap::new(),
            upstream_connected: false,
            next_extranonce2_prefix: 1, // Start at 1, by design
            assigned_prefixes: HashMap::new(),
            available_prefixes: std::collections::VecDeque::new(),
            current_bead_commitment: vec![0u8; COMMITMENT_SIZE],
        }
    }

    pub fn update_bead_commitment(&mut self, bead_hash: bitcoin::BlockHash) {
        let hash_bytes = bead_hash.to_byte_array();
        self.current_bead_commitment = hash_bytes[..COMMITMENT_SIZE].to_vec();
        info!(
            commitment = %hex::encode(&self.current_bead_commitment),
            bead_hash = %bead_hash,
            "Updated global bead commitment"
        );
    }

    /// Get current bead commitment (used when assigning extranonce1 to new miners)
    pub fn get_current_bead_commitment(&self) -> Vec<u8> {
        self.current_bead_commitment.clone()
    }

    /// Allocate a unique 2-byte prefix for a new miner in audit mode
    pub fn allocate_extranonce2_prefix(&mut self) -> (Vec<u8>, usize) {
        // This will try to reuse a released prefix first
        let prefix = if let Some(reused_prefix) = self.available_prefixes.pop_front() {
            debug!(
                prefix = %hex::encode(reused_prefix.to_be_bytes()),
                available_count = %self.available_prefixes.len(),
                "Reusing released prefix"
            );
            reused_prefix
        } else {
            // Otherwise allocate a new prefix
            let new_prefix: u16 = self.next_extranonce2_prefix;
            self.next_extranonce2_prefix = self.next_extranonce2_prefix.wrapping_add(1);

            if self.next_extranonce2_prefix == 0 {
                warn!("Extranonce2 prefix wrapped around to 0, resetting to 1");
                self.next_extranonce2_prefix = 1;
            }

            if self.next_extranonce2_prefix > PREFIX_EXHAUSTION_WARNING_THRESHOLD
                && self.available_prefixes.is_empty()
            {
                warn!(
                    used_prefixes = %self.next_extranonce2_prefix,
                    total_capacity = PREFIX_MAX_VALUE,
                    "Approaching prefix exhaustion!"
                );
            }

            new_prefix
        };

        let prefix_bytes = prefix.to_be_bytes().to_vec();
        let miner_size = self
            .upstream_extranonce2_size
            .expect("Upstream extranonce2 size must be set before allocating prefix")
            .saturating_sub(PREFIX_BYTES_SIZE);

        debug!(
            prefix = %hex::encode(&prefix_bytes),
            miner_extranonce2_size = %miner_size,
            allocation_type = if self.available_prefixes.len() > 0 { "reused" } else { "new" },
            available_count = %self.available_prefixes.len(),
            "Allocated extranonce2 prefix"
        );

        (prefix_bytes, miner_size)
    }

    /// Track which prefix was assigned to which peer
    pub fn register_prefix(&mut self, peer_addr: String, prefix: u16) {
        if let Some(old_prefix) = self.assigned_prefixes.insert(peer_addr.clone(), prefix) {
            warn!(
                peer = %peer_addr,
                old_prefix = %hex::encode(old_prefix.to_be_bytes()),
                new_prefix = %hex::encode(prefix.to_be_bytes()),
                "Peer reconnected and received new prefix"
            );
        }
        debug!(
            peer = %peer_addr,
            prefix = %hex::encode(prefix.to_be_bytes()),
            total_assigned = %self.assigned_prefixes.len(),
            "Registered prefix assignment"
        );
    }

    /// Release a prefix back to the available pool when a miner disconnects
    fn release_prefix(&mut self, peer_addr: &str) {
        if let Some(prefix) = self.assigned_prefixes.remove(peer_addr) {
            if prefix < PREFIX_MAX_VALUE {
                self.available_prefixes.push_back(prefix);
                info!(
                    peer = %peer_addr,
                    prefix = %hex::encode(prefix.to_be_bytes()),
                    available_count = %self.available_prefixes.len(),
                    "Released prefix for reuse"
                );
            } else {
                warn!(
                    peer = %peer_addr,
                    prefix = %hex::encode(prefix.to_be_bytes()),
                    "Prefix too high, not reusing (near wrap-around range)"
                );
            }
        }
    }

    // Returns statistics about prefix usage
    pub fn get_prefix_stats(&self) -> PrefixStats {
        PrefixStats {
            total_assigned: self.assigned_prefixes.len(),
            available_for_reuse: self.available_prefixes.len(),
            next_new_prefix: self.next_extranonce2_prefix,
            total_capacity: PREFIX_MAX_VALUE,
        }
    }

    pub fn set_upstream_connected(&mut self, connected: bool) {
        self.upstream_connected = connected;
        if connected {
            info!("Upstream marked as connected");
        } else {
            warn!("Upstream marked as disconnected");
        }
    }

    pub fn remove_peer(&mut self, peer_addr: &str) {
        // Release the prefix before removing peer
        self.release_prefix(peer_addr);

        // Remove from channel mapping
        self.downstream_channel_mapping.remove(peer_addr);

        // Remove all workers associated with this peer
        self.worker_to_peer
            .retain(|_worker_name, mapped_peer| mapped_peer != peer_addr);

        debug!(
            peer = %peer_addr,
            remaining_peers = %self.downstream_channel_mapping.len(),
            available_prefixes = %self.available_prefixes.len(),
            "Removed peer and associated workers"
        );
    }

    pub async fn disconnect_all_with_message(&mut self, reason: &str) {
        let peers: Vec<(String, ConnectionInfo)> =
            self.downstream_channel_mapping.drain().collect();

        for (peer_addr, connection_info) in peers {
            // Release prefix before disconnecting
            self.release_prefix(&peer_addr);

            // Send stratum error before closing
            let error_msg = serde_json::json!({
                "id": null,
                "result": null,
                "error": [20, reason, null]
            });
            let _ = connection_info
                .sender
                .try_send(serde_json::to_string(&error_msg).unwrap());

            // Then send disconnect signal
            let _ = connection_info
                .sender
                .try_send(DISCONNECT_SIGNAL.to_string());
            info!(
                peer = %peer_addr,
                connection_id = %connection_info.connection_id,
                reason = %reason,
                "Sent shutdown notice to miner"
            );
        }

        debug!(
            available_prefixes = %self.available_prefixes.len(),
            "All miners disconnected, prefixes released"
        );
        // Clear worker mappings
        self.worker_to_peer.clear();
    }

    pub fn disconnect_peer(&mut self, peer_addr: &str, reason: &str) {
        // Release prefix
        self.release_prefix(peer_addr);

        if let Some(connection_info) = self.downstream_channel_mapping.remove(peer_addr) {
            info!(
                peer = %peer_addr,
                connection_id = %connection_info.connection_id,
                reason = %reason,
                "Disconnecting miner..."
            );

            // Signal the socket task to exit via the low-traffic control channel.
            // This lands even when the data channel (capacity 1024) is full.
            let _ = connection_info.control_tx.try_send(ControlMsg::Disconnect);

            // Drop the connection info, closes the channel
            drop(connection_info);

            info!(peer = %peer_addr, "Miner disconnected (Disconnect sent & Channel Dropped)");
        } else {
            warn!(peer = %peer_addr, "Peer not found in connection mapping");
        }

        // cleanup workers
        self.worker_to_peer
            .retain(|_worker_name, mapped_peer| mapped_peer != peer_addr);
    }

    pub fn set_upstream_extranonce(&mut self, extranonce1: String, extranonce2_size: usize) {
        self.upstream_extranonce1 = Some(extranonce1);
        self.upstream_extranonce2_size = Some(extranonce2_size);
        info!("ConnectionMapping updated with upstream extranonce");
    }

    pub fn set_upstream_difficulty(&mut self, difficulty: f64) {
        self.upstream_difficulty = Some(difficulty);
        info!(
            "ConnectionMapping updated with upstream difficulty: {}",
            difficulty
        );
    }

    pub fn get_channels(&self) -> &HashMap<String, ConnectionInfo> {
        &self.downstream_channel_mapping
    }

    pub fn register_worker(&mut self, peer_addr: String, worker_name: String) {
        self.worker_to_peer.insert(worker_name, peer_addr);
    }

    pub fn get_peer_for_worker(&self, worker_name: &str) -> Option<&String> {
        self.worker_to_peer.get(worker_name)
    }

    pub fn get_channel_for_worker(&self, worker_name: &str) -> Option<&mpsc::Sender<String>> {
        self.get_peer_for_worker(worker_name)
            .and_then(|peer| self.downstream_channel_mapping.get(peer))
            .map(|info| &info.sender)
    }

    pub fn new_connection(
        &mut self,
        peer_addr: String,
        connection_id: u32,
        peer_msg_sender: mpsc::Sender<String>,
        control_tx: mpsc::Sender<ControlMsg>,
    ) {
        self.downstream_channel_mapping.insert(
            peer_addr,
            ConnectionInfo {
                connection_id,
                sender: peer_msg_sender,
                control_tx,
            },
        );
    }
}
//Containing all the functionality for a stratum service
impl Server {
    ///`Spawning` new stratum server along with custom_config or default config .
    pub fn new(
        server_config: StratumServerConfig,
        connection_mapping_arc: Arc<RwLock<ConnectionMapping>>,
        block_submission_tx: Option<mpsc::UnboundedSender<BlockSubmissionRequest>>,
        network: PoolNetwork,
    ) -> Self {
        debug!(config = ?server_config, network = %network, "Initializing stratum server");

        Self {
            stratum_config: server_config,
            downstream_connection_mapping: connection_mapping_arc,
            block_submission_tx,
            network,
            capacity_warned: false,
        }
    }
    /// Starts and runs the Stratum server, handling incoming miner connections.
    ///
    /// This asynchronous function continuously listens on the provided `TcpListener`
    /// for new TCP connections from downstream miners. Each connection is managed in a separate
    /// task, allowing concurrent processing of multiple miners.
    ///
    /// # Returns
    /// * `Ok(())` – Runs indefinitely; returns only if the listener loop is broken or an unrecoverable error occurs.
    /// * `Err(Box<std::io::Error>)` – If the listener's local address cannot be resolved.
    pub async fn run_stratum_service(
        &mut self,
        listener: TcpListener,
        global_job_store: Arc<Mutex<GlobalJobStore>>,
        notification_sender: mpsc::Sender<NotifyCmd>,
        swarm_handler: Arc<Mutex<SwarmHandler>>,
        ibd_or_not: Arc<AtomicBool>,
        audit_dag: Option<Arc<Mutex<crate::audit::AuditDAG>>>,
        upstream_share_tx: Option<mpsc::Sender<crate::upstream_pool::UpstreamShare>>,
        upstream_configure_tx: Option<mpsc::Sender<(Value, u64, mpsc::Sender<Value>)>>,
    ) -> Result<(), Box<std::io::Error>> {
        debug!("Starting stratum server");
        let bound_addr = listener.local_addr()?;
        let endpoints = crate::utils::server_endpoints(
            &self.stratum_config.hostname,
            bound_addr.port(),
            "stratum+tcp",
        );
        if endpoints.is_empty() {
            warn!(
                host = %self.stratum_config.hostname,
                port = %bound_addr.port(),
                "Server listening but no interfaces were discovered"
            );
        } else {
            for endpoint in endpoints {
                info!(endpoint = %endpoint, "Stratum server is listening");
            }
        }
        loop {
            tokio::select! {
                    event = listener.accept()=>{
                        //Currently we do not accept connections from downstream during IBD wrt to sync nodes
                        if ibd_or_not.load(std::sync::atomic::Ordering::SeqCst) == true{
                        warn!("Braid node not synced and is under IBD,skipping the connection from downstream.");
                            continue;
                        }
                        else{
                        {
                            // One select! arm runs to completion per iteration, so the count
                            // can only drop between here and new_connection() below — the limit
                            // cannot be exceeded. Multi-acceptor refactors would need an AtomicUsize.
                            let current = self
                                .downstream_connection_mapping
                                .read()
                                .await
                                .downstream_channel_mapping
                                .len();
                            let limit = self.stratum_config.max_downstream_connections;
                            if current >= limit {
                                warn!(
                                    current_connections = current,
                                    limit,
                                    "Connection limit reached — rejecting new miner connection"
                                );
                                continue;
                            }
                            let warning_threshold = limit * 80 / 100;
                            if current >= warning_threshold && !self.capacity_warned {
                                warn!(
                                    current_connections = current,
                                    limit,
                                    "Downstream connections at 80% capacity"
                                );
                                self.capacity_warned = true;
                            } else if current < warning_threshold {
                                self.capacity_warned = false;
                            }
                        }
                 //shared ownership across all tasks and spawning a seperate downstream for each new connection
                 let self_ = Arc::new(Mutex::new(DownstreamClient::new(self.network)));
                        let (connection_id, connection_id_hex) = {
                            let mut client = self_.lock().await;
                    if let Some(ref submission_tx) = self.block_submission_tx {
                         client.block_submission_tx = Some(submission_tx.clone());
                     }
                            let id = client.connection_id;
                            (id, format!("{:x}", id))
                        };
                 match event{
                     Ok((stream,peer_addr))=>{
                         let (reader, writer) = stream.into_split();

                            // This will determine extranonce before creating client
                            let (assigned_extranonce1, assigned_extranonce2_size, extranonce2_prefix, is_proxy) = {
                                let mut mapping = self.downstream_connection_mapping.write().await;

                                // In audit mode use upstream extranonce1 and allocate unique prefix
                                if self.stratum_config.audit_mode {
                                    let upstream_ext1_clone = mapping.upstream_extranonce1.clone();
                                    let upstream_ext2_size = mapping.upstream_extranonce2_size;

                                    // This must have upstream connection
                                    if let (Some(upstream_ext1), Some(_ext2_size)) =
                                        (upstream_ext1_clone, upstream_ext2_size)
                                    {
                                        info!("New audit mode connection using upstream extranonce: {}", upstream_ext1);

                                        // Allocate unique 2-byte prefix for this miner
                                        let (prefix_bytes, _miner_ext2_size) = mapping.allocate_extranonce2_prefix();
                                        let prefix_u16 = u16::from_be_bytes([prefix_bytes[0], prefix_bytes[1]]);
                                        mapping.register_prefix(peer_addr.to_string(), prefix_u16);

                                        let upstream_ext1_bytes = match hex::decode(&upstream_ext1) {
                                            Ok(bytes) => bytes,
                                            Err(e) => {
                                                error!("Failed to decode upstream extranonce: {}", e);
                                                continue;
                                            }
                                        };

                                        let upstream_ext1_len = upstream_ext1_bytes.len();
                                        let mut extended_extranonce1 = upstream_ext1_bytes;
                                        extended_extranonce1.extend_from_slice(&prefix_bytes);
                                        let bead_hash_commitment = mapping.get_current_bead_commitment();
                                        extended_extranonce1.extend_from_slice(&bead_hash_commitment);
                                        let upstream_ext2_size = mapping.upstream_extranonce2_size.unwrap_or(8);
                                        let miner_ext2_size = upstream_ext2_size
                                            .saturating_sub(prefix_bytes.len())
                                            .saturating_sub(bead_hash_commitment.len());

                                        if miner_ext2_size < 1 {
                                            error!(
                                                "Insufficient extranonce space! Upstream: {}, Prefix: {}, Commitment: {}",
                                                upstream_ext2_size,
                                                prefix_bytes.len(),
                                                bead_hash_commitment.len()
                                            );
                                            continue;
                                        }

                                        if let Some(ref dag) = audit_dag {
                                            info!(
                                                "Registering miner {} with prefix {} and commitment {} in AuditDAG",
                                                peer_addr,
                                                hex::encode(&prefix_bytes),
                                                hex::encode(&bead_hash_commitment)
                                            );
                                            {
                                                let mut dag_guard = dag.lock().await;
                                                dag_guard.register_miner(peer_addr.to_string(), prefix_bytes.clone(), upstream_ext1_len, miner_ext2_size);
                                                if let Some(miner_state) = dag_guard.miner_states.get_mut(&peer_addr.to_string()) {
                                                    let commitment = crate::audit::AuditCommitment::from_hash_prefix(&bead_hash_commitment);
                                                    miner_state.current_commitment = commitment;
                                                    miner_state.previous_commitment = None;
                                                    miner_state.commitment_pending = false;
                                                } else {
                                                    // If we can't register the miner, we must reject the connection.
                                                    // Otherwise, they will mine "ghost/stale" shares that fail every audit.
                                                    error!(peer = %peer_addr, "Failed to initialize AuditDAG state for miner. Rejecting.");
                                                    continue;
                                                }
                                            }
                                        }

                                        let stats = mapping.get_prefix_stats();
                                        debug!(
                                            audit_mode = true,
                                            peer = %peer_addr,
                                            upstream_extranonce1 = %upstream_ext1,
                                            assigned_prefix = %hex::encode(&prefix_bytes),
                                            full_extranonce1 = %hex::encode(&extended_extranonce1),
                                            miner_extranonce2_size_bytes = %miner_ext2_size,
                                            assigned_prefixes_count = %stats.total_assigned,
                                            available_prefixes_count = %stats.available_for_reuse,
                                            prefix_utilization_percent = %format!("{:.2}%", stats.utilization_percentage()),
                                            "New audit-mode miner: extranonce1 extended with unique prefix; assigned {}-byte rollable extranonce2",
                                            miner_ext2_size
                                        );

                                        (extended_extranonce1, miner_ext2_size, Some(prefix_bytes), true)
                                    } else {
                                        // That means audit mode enabled but upstream not ready
                                        error!("Miner {} tried to connect in audit mode, but upstream pool is not ready yet", peer_addr);
                                        error!("Rejecting connection to prevent mining on wrong chain");
                                        continue; // Reject the connection
                                    }
                                } else {
                                    // Normal Braidpool mode, generate local extranonce
                                    let mut bytes = [0u8; 8];
                                    rand::thread_rng().fill_bytes(&mut bytes);
                                    info!("New Braidpool connection using local extranonce: {}", hex::encode(&bytes));
                                    (bytes.to_vec(), EXTRANONCE2_SIZE, None, false)
                                }
                            };

                            // Create client with correct state
                            let downstream_client = Arc::new(Mutex::new(DownstreamClient {
                                authorized: false,
                                downstream_ip: peer_addr.to_string(),
                                subscribed: false,
                                suggest_difficulty_done: false,
                                channel_configured: false,
                                connection_id,
                                extranonce1: assigned_extranonce1,
                                extranonce_history: VecDeque::new(),
                                version_rolling_mask: None,
                                version_rolling_min_bit: None,
                                extranonce2_len: assigned_extranonce2_size,
                                extranonce2_prefix: extranonce2_prefix,
                                miner_extranonce2_size: assigned_extranonce2_size,
                                monitor_target: None,
                                block_submission_tx: self.block_submission_tx.clone(),
                                is_proxy_mode: is_proxy,
                                payout_address: None,
                                audit_miner_difficulty: self.stratum_config.audit_miner_difficulty,
                                network: self.network,
                                share_counters: ShareCounters::default(),
                            }));

                         //Notification sender to the `Notifier` task
                         let notification_sender = notification_sender.clone();
                         //Communication bridge between swarm and stratum service
                         let swarm_handler_arc_ref = Arc::clone(&swarm_handler);
                         //downstream channel for server2client communication to take place
                         let (downstream_tx,mut downstream_rx) = mpsc::channel(DOWNSTREAM_CHANNEL_CAPACITY);
                         let (control_tx, control_rx) = mpsc::channel(10);
                         //adding the new connection to the connection map
                         self.downstream_connection_mapping
                                    .write()
                                    .await
                                    .new_connection(peer_addr.to_string(), connection_id, downstream_tx.clone(), control_tx,);
                         info!(
                                    connection_id = %connection_id_hex,
                                    peer = %peer_addr,
                                    "Miner connected"
                                );
                         self_.lock().await.downstream_ip = peer_addr.to_string();

                         let connection_mapping_clone = Arc::clone(&self.downstream_connection_mapping);
                         let global_job_store_clone = Arc::clone(&global_job_store);
                         let peer_addr_string = peer_addr.to_string();

                         let connection_mapping_for_cleanup = Arc::clone(&self.downstream_connection_mapping);
                         let audit_dag_clone = audit_dag.clone();
                         let upstream_share_tx_clone = upstream_share_tx.clone();
                         let upstream_configure_tx_clone = upstream_configure_tx.clone();

                         tokio::spawn(async move{
                             let _=  Self::handle_connection(downstream_client.clone(),peer_addr,reader,writer,&mut downstream_rx,global_job_store_clone,downstream_tx,notification_sender,swarm_handler_arc_ref,audit_dag_clone,upstream_share_tx_clone,connection_mapping_clone,upstream_configure_tx_clone,control_rx,).await;
                             let counters = {
                                 let c = downstream_client.lock().await;
                                 c.share_counters
                             };
                             info!(
                                 connection_id = %connection_id_hex,
                                 peer = %peer_addr_string,
                                 accepted = counters.accepted,
                                 stale = counters.stale,
                                 invalid = counters.invalid,
                                 "miner disconnected"
                             );
                             debug!(
                                        connection_id = %connection_id_hex,
                                        peer = %peer_addr_string,
                                        "Cleaning up disconnected miner"
                                    );

                             // cleanup after connection closes, remove from connection mapping
                             connection_mapping_for_cleanup
                                     .write()
                                     .await
                                     .remove_peer(&peer_addr_string);

                                    debug!(
                                        connection_id = %connection_id_hex,
                                        peer = %peer_addr_string,
                                        "Miner cleanup complete"
                                    );

                                });
                            }
                            Err(error)=>{
                                info!(
                                    connection_id = %connection_id_hex,
                                    error = ?error,
                                    "Connection failed"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    /// Handles an individual downstream miner connection over TCP.
    ///
    /// This function manages both reading requests from the miner and sending server messages or job
    /// notifications back to the miner. Each connection runs in its own asynchronous task, enabling
    /// concurrent handling of multiple miners.
    ///
    /// # Functionality
    /// 1. Wraps the TCP reader in a `BufReader` and `FramedRead` to efficiently read lines with a maximum length.
    /// 2. Uses `tokio::select!` to concurrently:
    ///    - Listen for server-to-client messages from `downstream_receiver` and write them to the TCP stream.
    ///    - Read miner requests line by line from the TCP stream, parse them as JSON, and forward to
    ///      `handle_client_to_server_request`.
    /// 3. Logs important events such as received messages, connection closures, or errors.
    ///
    /// # Returns
    /// * `Ok(())` – Connection terminated normally (client closed the connection).
    /// * `Err(Box<StratumErrors>)` – On stream reading/writing errors or if the request handling fails.
    ///
    pub async fn handle_connection(
        downstream_client: Arc<Mutex<DownstreamClient>>,
        peer_addr: SocketAddr,
        stream_reader: OwnedReadHalf,
        mut stream_writer: OwnedWriteHalf,
        downstream_receiver: &mut mpsc::Receiver<String>,
        global_job_store: Arc<Mutex<GlobalJobStore>>,
        downstream_message_sender: mpsc::Sender<String>,
        notification_sender: mpsc::Sender<NotifyCmd>,
        swarm_handler: Arc<Mutex<SwarmHandler>>,
        audit_dag: Option<Arc<Mutex<crate::audit::AuditDAG>>>,
        upstream_share_tx: Option<mpsc::Sender<crate::upstream_pool::UpstreamShare>>,
        connection_mapping: Arc<RwLock<ConnectionMapping>>,
        upstream_configure_tx: Option<mpsc::Sender<(Value, u64, mpsc::Sender<Value>)>>,
        mut control_rx: mpsc::Receiver<ControlMsg>,
    ) -> Result<(), Box<StratumErrors>> {
        const MAX_LINE_LENGTH: usize = 2_usize.pow(16);
        //It can be excessively inefficient to work directly with a AsyncRead instance. A BufReader performs large, infrequent reads on the underlying AsyncRead and maintains an in-memory buffer of the results.
        let reader = BufReader::new(stream_reader);
        //reading incoming stream frame by frame
        let mut framed = FramedRead::new(reader, LinesCodec::new_with_max_length(MAX_LINE_LENGTH));
        let connection_id_hex = {
            let client = downstream_client.lock().await;
            format!("{:x}", client.connection_id)
        };
        debug!(
            connection_id = %connection_id_hex,
            peer = %peer_addr,
            "Handling new connection"
        );

        loop {
            tokio::select! {
                msg_option = downstream_receiver.recv() => {
                    match msg_option {
                        Some(message) => {
                            if message == DISCONNECT_SIGNAL {
                                info!(
                                    peer = %peer_addr,
                                    pending_messages = downstream_receiver.len(),
                                    "Received disconnect signal; closing connection with messages still queued"
                                );
                                break;
                            }
                            debug!("Sending to {}: {}", peer_addr, message);
                            if let Err(e) = tokio::time::timeout(
                                std::time::Duration::from_secs(5),
                                stream_writer.write_all(format!("{}\n", message).as_bytes())
                            ).await {
                                error!(
                                    peer = %peer_addr,
                                    pending_messages = downstream_receiver.len(),
                                    error = %e,
                                    "Write timed out; closing connection with messages still queued"
                                );
                                break;
                            }
                        }
                        None => {
                            info!(peer = %peer_addr, "Channel closed by main, disconnecting miner");
                            break;
                        }
                    }
                }
                ctrl_msg = control_rx.recv() => {
                    match ctrl_msg {
                        Some(ControlMsg::UpdateExtranonce(new_bytes)) => {
                            // We are inside the miner's own task. We can lock quickly because we own this loop. This does not block the Notifier.
                            let mut client = downstream_client.lock().await;
                            let old_extranonce = client.extranonce1.clone();
                            client.extranonce_history.push_front(old_extranonce);
                            // This specify the size of extranonce commitment we need to track, so we can't forefully reject the shares
                            // from the miner due to latency.
                            if client.extranonce_history.len() > COMMITMENT_HISTORY_SIZE {
                                client.extranonce_history.pop_back();
                            }

                            client.extranonce1 = new_bytes;
                            debug!("Internal state updated, extranonce1 changed via control msg");
                        }
                        Some(ControlMsg::Disconnect) => {
                            info!(peer = %peer_addr, "Received disconnect control message — evicting slow miner");
                            break;
                        }
                        None => {
                        }
                    }
                }

                // Process incoming requests from miner
                line = framed.next().fuse() => {
                    match line {
                        Some(Ok(line)) => {
                            if line.is_empty() {
                                continue;
                            }
                            trace!(
                                connection_id = %connection_id_hex,
                                line = %line,
                                peer = %peer_addr,
                                "Read line from miner"
                            );
                            match serde_json::from_str::<StandardRequest>(&line) {
                                Ok(request) => {
                                    let server_request_res = downstream_client.lock().await
                                        .handle_client_to_server_request(
                                            request,
                                            global_job_store.clone(),
                                            downstream_message_sender.clone(),
                                            notification_sender.clone(),
                                            peer_addr.to_string(),
                                            swarm_handler.clone(),
                                            audit_dag.clone(),
                                            upstream_share_tx.clone(),
                                            connection_mapping.clone(),
                                            upstream_configure_tx.clone(),
                                        )
                                        .await;

                                    if let Err(error) = server_request_res {
                                        error!("Error handling request from {}: {:?}", peer_addr, error);
                                        let error_response = serde_json::json!({
                                            "id": line.parse::<serde_json::Value>()
                                                .ok()
                                                .and_then(|v| v.get("id").cloned())
                                                .unwrap_or(serde_json::json!(null)),
                                            "result": null,
                                            "error": format!("{:?}", error)
                                        });

                                        if let Err(e) = downstream_message_sender
                                            .send(error_response.to_string())
                                            .await
                                        {
                                            error!("Failed to send error response: {}", e);
                                            break;
                                        }
                                    }
                                }
                                Err(e) => {
                                    error!(
                                        connection_id = %connection_id_hex,
                                        peer = %peer_addr,
                                        error = %e,
                                        line = %line,
                                        error_type = "json_parse",
                                        "Failed to parse JSON request"
                                    );
                                }
                            }
                        }
                        Some(Err(e)) => {
                            error!(
                                connection_id = %connection_id_hex,
                                error = %e,
                                peer = %peer_addr,
                                fatal = true,
                                "Fatal error reading from stream"
                            );
                            return Err(Box::new(StratumErrors::UnableToReadStream { error: e }));
                        }
                        None => {
                            info!(
                                connection_id = %connection_id_hex,
                                peer = %peer_addr,
                                "Connection closed by client"
                            );
                            break;
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
#[allow(dead_code, unused)]
#[cfg(test)]
//Unit tests specific to stratum service
mod test {
    use std::{collections::HashMap, str::FromStr, sync::Arc, time::Duration, time::Instant};

    use super::*;
    use crate::{
        braid,
        db::db_handlers::DBHandler,
        rpc_server::DashboardEvents,
        stratum::{ConnectionMapping, GlobalJobStore, NotifyCmd, Server, StratumServerConfig},
    };
    use bitcoin::{
        absolute::LockTime, block::Version as BlockVersion, Amount, BlockHash, OutPoint, ScriptBuf,
        Sequence, TxIn, TxOut,
    };
    use futures::lock::Mutex;
    use tokio::{
        io::{AsyncBufReadExt, AsyncWriteExt, BufReader},
        net::{TcpListener, TcpStream},
        sync::{mpsc, RwLock},
    };

    const TEST_VALID_NONCE: u32 = 3;

    #[tokio::test]
    async fn test_connection_mapping_prefix_allocation() {
        let mut mapping = ConnectionMapping::new();

        mapping.set_upstream_extranonce("aabbccdd".to_string(), 8);

        // Allocate multiple prefixes
        let (prefix1, size1) = mapping.allocate_extranonce2_prefix();
        let (prefix2, size2) = mapping.allocate_extranonce2_prefix();
        let (prefix3, size3) = mapping.allocate_extranonce2_prefix();

        // Each prefix should be unique
        assert_ne!(prefix1, prefix2, "Prefixes should be unique");
        assert_ne!(prefix2, prefix3, "Prefixes should be unique");
        assert_ne!(prefix1, prefix3, "Prefixes should be unique");

        assert_eq!(size1, size2);
        assert_eq!(size2, size3);
    }

    #[tokio::test]
    async fn test_connection_mapping_prefix_reuse() {
        let mut mapping = ConnectionMapping::new();
        mapping.set_upstream_extranonce("aabbccdd".to_string(), 8);

        // Allocate and register a prefix
        let (prefix1, _) = mapping.allocate_extranonce2_prefix();
        let prefix1_u16 = u16::from_be_bytes([prefix1[0], prefix1[1]]);
        mapping.register_prefix("peer1".to_string(), prefix1_u16);

        // Get stats before release
        let stats_before = mapping.get_prefix_stats();
        assert_eq!(stats_before.total_assigned, 1);
        assert_eq!(stats_before.available_for_reuse, 0);

        // Release the prefix
        mapping.remove_peer("peer1");

        // Get stats after release
        let stats_after = mapping.get_prefix_stats();
        assert_eq!(stats_after.total_assigned, 0);
        assert_eq!(stats_after.available_for_reuse, 1);

        // Allocate again, this should reuse the released prefix
        let (prefix2, _) = mapping.allocate_extranonce2_prefix();
        assert_eq!(prefix1, prefix2, "Should reuse released prefix");
    }

    #[test]
    fn test_global_job_store_operations() {
        let mut store = GlobalJobStore::new(10);

        let template = BlockTemplate::default();
        let job_details = JobDetails {
            blocktemplate: template,
            coinbase1: "test_coinbase1".to_string(),
            coinbase2: "test_coinbase2".to_string(),
            coinbase_merkle_path: vec![],
            coinbase_witness_commitment: None,
            job_sent_time: 1234567890,
            is_upstream_job: false,
        };

        // Insert Braidpool job
        let job_id = store.insert(TemplateId::Braidpool(1), Arc::new(job_details.clone()));
        assert_eq!(job_id, 0, "First job ID should be 0");

        // Retrieve by job_id
        let retrieved = store.get_by_job_id(job_id);
        assert!(retrieved.is_ok(), "Should retrieve inserted job");

        // Retrieve by template_id
        let retrieved_by_template = store.get_by_template_id(&TemplateId::Braidpool(1));
        assert!(
            retrieved_by_template.is_ok(),
            "Should retrieve by template_id"
        );

        // Insert another job — different template_id, next numeric slot
        let job_id_2 = store.insert(TemplateId::Braidpool(2), Arc::new(job_details.clone()));
        assert_eq!(job_id_2, 1, "Second job ID should be 1");
    }

    #[test]
    fn test_upstream_job_storage() {
        let mut store = GlobalJobStore::new(10);

        let template = BlockTemplate::default();
        let job_details = JobDetails {
            blocktemplate: template,
            coinbase1: "upstream_coinbase1".to_string(),
            coinbase2: "upstream_coinbase2".to_string(),
            coinbase_merkle_path: vec![],
            coinbase_witness_commitment: None,
            job_sent_time: 1234567890,
            is_upstream_job: true,
        };

        let upstream_id = "upstream_job_abc123";
        store.insert(
            TemplateId::Upstream(upstream_id.to_string()),
            Arc::new(job_details),
        );

        // Retrieve by original string job_id
        let retrieved = store.get_by_string_job_id(upstream_id);
        assert!(
            retrieved.is_ok(),
            "Should retrieve upstream job by string ID"
        );

        let (retrieved_job, _template_id) = retrieved.unwrap();
        assert!(
            retrieved_job.is_upstream_job,
            "Job should be marked as upstream"
        );
    }

    #[test]
    fn test_difficulty_100_conversion() {
        let difficulty = 100.5;
        let target_100 = DownstreamClient::target_from_difficulty(difficulty);

        let compact_100 = target_100.to_compact_lossy();
        println!("--- Difficulty 100.0 Test ---");
        println!("Difficulty: {}", difficulty);
        let target_100_hex = hex::encode(target_100.to_be_bytes());
        println!("Target (Hex): {}", target_100_hex);
        println!("Target (nBits): {:#x}", compact_100.to_consensus());

        let expected_prefix = "00000000028c";
        let actual_hex = target_100_hex;

        assert!(
            actual_hex.starts_with(expected_prefix),
            "Target for Diff 100 should start with {}, got {}",
            expected_prefix,
            actual_hex
        );

        println!("Assertion Passed: Target matches expected value for Diff 100.");
    }

    #[test]
    fn test_regtest_fractional_difficulty() {
        let difficulty_one = DownstreamClient::target_from_difficulty(1.0);
        let regtest_target = DownstreamClient::target_from_difficulty(REGTEST_SHARE_DIFFICULTY);

        assert!(
            regtest_target.to_be_bytes() > difficulty_one.to_be_bytes(),
            "Difficulty 0.01 must produce an easier share target than difficulty 1"
        );

        let regtest_client = DownstreamClient::new(PoolNetwork::Bitcoin(bitcoin::Network::Regtest));
        assert_eq!(
            regtest_client.regtest_share_difficulty(),
            Some(REGTEST_SHARE_DIFFICULTY)
        );

        let mainnet_client = DownstreamClient::new(PoolNetwork::Bitcoin(bitcoin::Network::Bitcoin));
        assert_eq!(mainnet_client.regtest_share_difficulty(), None);
    }

    #[tokio::test]
    pub async fn server_start_test() {
        let ibd_or_not: AtomicBool = AtomicBool::new(false);
        let test_ibd_spinlock = Arc::new(ibd_or_not);
        let genesis_beads = Vec::from([]);
        let test_braid: Arc<RwLock<braid::Braid>> = Arc::new(RwLock::new(braid::Braid::new(
            genesis_beads,
            PoolNetwork::Cpunet,
        )));
        let connection_mapping = Arc::new(RwLock::new(ConnectionMapping::new()));
        let job_store = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let notify_tx = mpsc::channel::<NotifyCmd>(32).0;
        let (_test_db_handler, test_db_tx) =
            DBHandler::new_in_memory(PoolNetwork::Cpunet).await.unwrap();
        let (swarm_handler, mut swarm_command_receiver) =
            SwarmHandler::new(Arc::clone(&test_braid), test_db_tx, DashboardEvents::new());
        let swarm_handler_arc = Arc::new(Mutex::new(swarm_handler));
        let config = StratumServerConfig {
            hostname: "127.0.0.1".to_string(),
            ..Default::default()
        };

        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let bound_addr = listener.local_addr().unwrap();
        let addr = bound_addr.to_string();

        let mut server = Server::new(
            config.clone(),
            connection_mapping.clone(),
            None,
            PoolNetwork::Cpunet,
        );

        let server_task = tokio::spawn(async move {
            let _ = server
                .run_stratum_service(
                    listener,
                    job_store,
                    notify_tx,
                    swarm_handler_arc,
                    test_ibd_spinlock.clone(),
                    None,
                    None,
                    None,
                )
                .await;
        });
        let mut mock_connection_handles = Vec::new();
        for i in 0..3 {
            let addr_clone = addr.clone();
            mock_connection_handles.push(tokio::spawn(async move {
                let mut stream = TcpStream::connect(&addr_clone).await.unwrap();
                let msg = format!(
                    r#"{{"id":{},"method":"mining.subscribe","params":[]}}"#,
                    i + 1
                );
                stream.write_all(msg.as_bytes()).await.unwrap();
                stream.write_all(b"\n").await.unwrap();
                stream
            }));
        }

        let streams: Vec<TcpStream> = futures::future::join_all(mock_connection_handles)
            .await
            .into_iter()
            .map(|r| r.unwrap())
            .collect();

        tokio::time::sleep(Duration::from_millis(500)).await;

        let conn_map = connection_mapping.read().await;
        assert_eq!(conn_map.downstream_channel_mapping.len(), 3);
        drop(streams);
        drop(server_task);
    }

    #[tokio::test]
    pub async fn server_subscribe_response() {
        let ibd_or_not: AtomicBool = AtomicBool::new(false);
        let test_ibd_spinlock = Arc::new(ibd_or_not);
        let connection_mapping = Arc::new(RwLock::new(ConnectionMapping::new()));
        let genesis_beads = Vec::from([]);
        let test_braid: Arc<RwLock<braid::Braid>> = Arc::new(RwLock::new(braid::Braid::new(
            genesis_beads,
            PoolNetwork::Cpunet,
        )));
        let job_store = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let (_test_db_handler, test_db_tx) =
            DBHandler::new_in_memory(PoolNetwork::Cpunet).await.unwrap();
        let (swarm_handler, mut swarm_command_receiver) =
            SwarmHandler::new(Arc::clone(&test_braid), test_db_tx, DashboardEvents::new());
        let swarm_handler_arc = Arc::new(Mutex::new(swarm_handler));
        let notify_tx = mpsc::channel::<NotifyCmd>(32).0;

        let config = StratumServerConfig {
            hostname: "127.0.0.1".to_string(),
            ..Default::default()
        };

        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let bound_addr = listener.local_addr().unwrap();

        let mut server = Server::new(
            config.clone(),
            connection_mapping.clone(),
            None,
            PoolNetwork::Cpunet,
        );

        let server_task = tokio::spawn(async move {
            let _ = server
                .run_stratum_service(
                    listener,
                    job_store,
                    notify_tx,
                    swarm_handler_arc,
                    test_ibd_spinlock,
                    None,
                    None,
                    None,
                )
                .await;
        });

        let mut stream = TcpStream::connect(bound_addr).await.unwrap();

        let msg = r#"{"id":1,"method":"mining.subscribe","params":[]}"#;
        stream.write_all(msg.as_bytes()).await.unwrap();
        stream.write_all(b"\n").await.unwrap();

        let mut reader = BufReader::new(stream);
        let mut response_line = String::new();
        reader.read_line(&mut response_line).await.unwrap();

        let parsed: serde_json::Value = serde_json::from_str(response_line.trim()).unwrap();
        println!("Parsed response: {:?}", parsed);
    }
    #[tokio::test]
    async fn test_mining_authorize_response() {
        let ibd_or_not: AtomicBool = AtomicBool::new(false);
        let ibd_spinlock = Arc::new(ibd_or_not);
        let connection_mapping = Arc::new(RwLock::new(ConnectionMapping::new()));
        let genesis_beads = Vec::from([]);
        let test_braid: Arc<RwLock<braid::Braid>> = Arc::new(RwLock::new(braid::Braid::new(
            genesis_beads,
            PoolNetwork::Cpunet,
        )));
        let job_store = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let notify_tx = mpsc::channel::<NotifyCmd>(32).0;
        let (_test_db_handler, test_db_tx) =
            DBHandler::new_in_memory(PoolNetwork::Cpunet).await.unwrap();
        let (swarm_handler, mut swarm_command_receiver) =
            SwarmHandler::new(Arc::clone(&test_braid), test_db_tx, DashboardEvents::new());
        let swarm_handler_arc = Arc::new(Mutex::new(swarm_handler));
        let config = StratumServerConfig {
            hostname: "127.0.0.1".to_string(),
            ..Default::default()
        };

        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let bound_addr = listener.local_addr().unwrap();

        let mut server = Server::new(config, connection_mapping, None, PoolNetwork::Cpunet);
        tokio::spawn(async move {
            let _ = server
                .run_stratum_service(
                    listener,
                    job_store,
                    notify_tx,
                    swarm_handler_arc,
                    ibd_spinlock.clone(),
                    None,
                    None,
                    None,
                )
                .await;
        });

        let mut stream = TcpStream::connect(bound_addr).await.unwrap();

        let request = r#"{"id":2,"method":"mining.authorize","params":["satoshi","braidpool"]}"#;
        stream.write_all(request.as_bytes()).await.unwrap();
        stream.write_all(b"\n").await.unwrap();
        let mut reader = BufReader::new(stream);

        let mut line = String::new();
        reader.read_line(&mut line).await.unwrap();
        let response: serde_json::Value = serde_json::from_str(line.trim()).unwrap();

        assert_eq!(response["id"], 2);
        assert!(response["result"].is_boolean());
        assert_eq!(response["result"], true);
    }
    #[tokio::test]
    async fn test_mining_set_difficulty_response() {
        let ibd_or_not: AtomicBool = AtomicBool::new(false);
        let ibd_spinlock = Arc::new(ibd_or_not);
        let connection_mapping = Arc::new(RwLock::new(ConnectionMapping::new()));
        let genesis_beads = Vec::from([]);
        let test_braid: Arc<RwLock<braid::Braid>> = Arc::new(RwLock::new(braid::Braid::new(
            genesis_beads,
            PoolNetwork::Cpunet,
        )));
        let (_test_db_handler, test_db_tx) =
            DBHandler::new_in_memory(PoolNetwork::Cpunet).await.unwrap();
        let job_store = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let notify_tx = mpsc::channel::<NotifyCmd>(32).0;
        let (swarm_handler, mut swarm_command_receiver) =
            SwarmHandler::new(Arc::clone(&test_braid), test_db_tx, DashboardEvents::new());
        let swarm_handler_arc = Arc::new(Mutex::new(swarm_handler));
        let config = StratumServerConfig {
            hostname: "127.0.0.1".to_string(),
            ..Default::default()
        };
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let bound_addr = listener.local_addr().unwrap();

        let mut server = Server::new(config, connection_mapping, None, PoolNetwork::Cpunet);
        tokio::spawn(async move {
            let _ = server
                .run_stratum_service(
                    listener,
                    job_store,
                    notify_tx,
                    swarm_handler_arc,
                    ibd_spinlock.clone(),
                    None,
                    None,
                    None,
                )
                .await;
        });
        let mut stream = TcpStream::connect(bound_addr).await.unwrap();
        let request = r#"{"id":3,"method":"mining.suggest_difficulty","params":[1000]}"#;
        stream.write_all(request.as_bytes()).await.unwrap();
        stream.write_all(b"\n").await.unwrap();
        let mut reader = BufReader::new(stream);
        let mut line = String::new();
        reader.read_line(&mut line).await.unwrap();
        let response: serde_json::Value = serde_json::from_str(line.trim()).unwrap();
        assert_eq!(response["method"], "mining.set_difficulty");
    }
    #[tokio::test]
    async fn test_invalid_json() {
        let ibd_or_not: AtomicBool = AtomicBool::new(false);
        let ibd_spinlock = Arc::new(ibd_or_not);
        let connection_mapping = Arc::new(RwLock::new(ConnectionMapping::new()));
        let genesis_beads = Vec::from([]);
        let test_braid: Arc<RwLock<braid::Braid>> = Arc::new(RwLock::new(braid::Braid::new(
            genesis_beads,
            PoolNetwork::Cpunet,
        )));
        let (_test_db_handler, test_db_tx) =
            DBHandler::new_in_memory(PoolNetwork::Cpunet).await.unwrap();
        let job_store = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let (notify_tx, _notify_rx) = mpsc::channel::<NotifyCmd>(32);
        let (swarm_handler, mut swarm_command_receiver) =
            SwarmHandler::new(Arc::clone(&test_braid), test_db_tx, DashboardEvents::new());
        let swarm_handler_arc = Arc::new(Mutex::new(swarm_handler));
        let config = StratumServerConfig {
            hostname: "127.0.0.1".to_string(),
            ..Default::default()
        };

        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let bound_addr = listener.local_addr().unwrap();

        let mut server = Server::new(
            config,
            connection_mapping.clone(),
            None,
            PoolNetwork::Cpunet,
        );
        let job_store_clone = job_store.clone();
        let notify_tx_clone = notify_tx.clone();
        tokio::spawn(async move {
            let _ = server
                .run_stratum_service(
                    listener,
                    job_store_clone,
                    notify_tx_clone,
                    swarm_handler_arc,
                    ibd_spinlock,
                    None,
                    None,
                    None,
                )
                .await;
        });

        let mut stream = TcpStream::connect(bound_addr).await.unwrap();

        stream
            .write_all(b"{\"method\":\"mining.subscribe\", \"params\": [\"test\", 1]\n")
            .await
            .unwrap();
        stream.flush().await.unwrap();

        stream.write_all(b"not a json at all\n").await.unwrap();
        stream.flush().await.unwrap();

        tokio::time::sleep(std::time::Duration::from_millis(200)).await;

        let valid_msg = r#"{"id": 1, "method": "mining.subscribe", "params": []}"#;
        stream
            .write_all(format!("{}\n", valid_msg).as_bytes())
            .await
            .unwrap();
        stream.flush().await.unwrap();

        let mut reader = BufReader::new(stream);
        let mut line = String::new();
        let bytes_read = reader.read_line(&mut line).await.unwrap();
        let response: serde_json::Value = serde_json::from_str(line.trim()).unwrap();
        assert_eq!(response["id"], 1);
    }

    #[tokio::test]
    async fn submit_work_no_version_rolling() {
        use crate::config::PoolNetwork;
        // Tests BIP310 version rolling end-to-end: configure mask, construct job,
        // submit a fixed valid nonce, and assert it is accepted.
        //
        // Serialized block produced by this test
        // (extranonce1=000000009495ac08, extranonce2=0000000003000000,
        //  ntime=68df7e33, bits=207fffff — verified deterministic across runs):
        //
        //   00000020                                 version (LE)
        //   e6ebb395a1e2ba60f17650d790309e21         prev_blockhash (bytes  1-16)
        //   af08062229ad955376ac574300000000         prev_blockhash (bytes 17-32)
        //   90dea459e4b4db9ed0d542fc9415f043         merkle_root    (bytes  1-16)
        //   12b9b2fc1c3b07bd7a417b715d948ab4         merkle_root    (bytes 17-32)
        //   337edf68                                 ntime (LE)
        //   ffff7f20                                 bits (LE)
        //   03000000                                 nonce (LE)
        //   01                                       tx count
        //   coinbase tx (split at 64 hex chars = 32 bytes per line):
        //   0200000001000000000000000000000000000000000000000000000000000000
        //   0000000000ffffffff1e02611e10000000009495ac0800000000030000000942
        //   72616964706f6f6cffffffff0300f2052a01000000160014e470d0179325db88
        //   b55771f6c0a5139dd81d73180000000000000000266a24aa21a9ede2f61c3f71
        //   d1defd3fa999dfa36953755c690689799962b48bebd836974e8cf90000000000
        //   0000002a6a286272616964706f6f6c5f626561645f6d657461646174615f6861
        //   73685f333262010203040506070800000000
        let genesis_beads = Vec::from([]);
        let test_braid: Arc<RwLock<braid::Braid>> = Arc::new(RwLock::new(braid::Braid::new(
            genesis_beads,
            PoolNetwork::Cpunet,
        )));
        let (_test_db_handler, test_db_tx) =
            DBHandler::new_in_memory(PoolNetwork::Cpunet).await.unwrap();
        let (swarm_handler, mut swarm_command_receiver) =
            SwarmHandler::new(Arc::clone(&test_braid), test_db_tx, DashboardEvents::new());
        let swarm_handler_arc = Arc::new(Mutex::new(swarm_handler));
        let test_merkle_bytes: [u8; 32] = [0u8; 32];
        let mut test_witness = Witness::new();
        test_witness.push(vec![0u8; 32]);
        let test_coinbase_transaction: Transaction = Transaction {
            version:bitcoin::blockdata::transaction::Version::TWO,
            input: vec![TxIn {
                previous_output: OutPoint::null(),
                script_sig: ScriptBuf::from_hex(
                    "02611e1001010101010101010101010101010101094272616964706f6f6c",
                )
                .unwrap(),
                sequence: Sequence::MAX,
                witness: test_witness.clone(),
            }],
            output: vec![
                TxOut {
                    value: Amount::from_btc(50.0).unwrap(),
                    script_pubkey: ScriptBuf::from_hex("0014e470d0179325db88b55771f6c0a5139dd81d7318")
                        .unwrap(),
                },
                TxOut {
                    value: Amount::from_sat(0),
                    script_pubkey: ScriptBuf::from_hex("6a24aa21a9ede2f61c3f71d1defd3fa999dfa36953755c690689799962b48bebd836974e8cf9")
                        .unwrap(),
                },
                TxOut {
                    value: Amount::from_sat(0),
                    script_pubkey: ScriptBuf::from_hex(
                        "6a286272616964706f6f6c5f626561645f6d657461646174615f686173685f3332620102030405060708",
                    )
                    .unwrap(),
                },
            ],
            lock_time: LockTime::ZERO,
        };
        let test_template_header = bitcoin::block::Header {
            bits: bitcoin::pow::CompactTarget::from_unprefixed_hex("207fffff").unwrap(),
            nonce: 0,
            version: BlockVersion::from_consensus(536870912),
            time: 1759477299,
            prev_blockhash: BlockHash::from_str(
                "000000004357ac765395ad29220608af219e3090d75076f160bae2a195b3ebe6",
            )
            .unwrap(),
            merkle_root: TxMerkleNode::from_byte_array(test_merkle_bytes),
        };
        let mut test_template = BlockTemplate {
            version: test_template_header.version,
            previousblockhash: test_template_header.prev_blockhash,
            transactions: vec![test_coinbase_transaction],
            curtime: test_template_header.time,
            bits: test_template_header.bits,
            ..Default::default()
        };
        let mut constructed_test_notification = Notifier::construct_job_notification(
            false,
            test_template.clone(),
            TemplateId::Braidpool(1),
            vec![],
        )
        .await
        .unwrap();
        println!(
            "Constructed test notification: {:?}",
            constructed_test_notification
        );
        let constructed_test_notification_ref = constructed_test_notification.clone();
        let current_system_time = std::time::SystemTime::now();
        let duration_since_epoch = current_system_time.duration_since(UNIX_EPOCH).unwrap();
        let unix_timestamp = duration_since_epoch.as_secs().to_u32().unwrap();
        let mut mock_downstream_handler = DownstreamClient::new(PoolNetwork::Cpunet);
        mock_downstream_handler.authorized = true;
        let mock_global_job_store: Arc<Mutex<GlobalJobStore>> = Arc::new(Mutex::new(
            GlobalJobStore::new(crate::GLOBAL_JOB_STORE_CAPACITY),
        ));
        test_template.transactions.remove(0);
        let job_details = JobDetails {
            blocktemplate: test_template,
            coinbase1: constructed_test_notification_ref.clone().coinbase1.clone(),
            coinbase2: constructed_test_notification_ref.clone().coinbase2.clone(),
            coinbase_merkle_path: vec![],
            coinbase_witness_commitment: Some(test_witness),
            job_sent_time: unix_timestamp,
            is_upstream_job: false,
        };
        let numeric_job_id = mock_global_job_store
            .lock()
            .await
            .insert(TemplateId::Braidpool(1), Arc::new(job_details.clone()));
        let configure_test_request = json!([
            [
                "version-rolling"
            ],
            {
                "version-rolling.mask": "ffffffff"
            }
        ]);
        let test_extranonce_1 = hex::decode("000000009495ac08").unwrap();
        mock_downstream_handler.extranonce1 = test_extranonce_1;
        mock_downstream_handler.network = PoolNetwork::Cpunet;
        let configure_response = mock_downstream_handler
            .handle_configure(&configure_test_request, 1, None)
            .await
            .unwrap();
        // ffffffff & 0x1FFFE000 = 1fffe000 (BIP310 rollable range intersection)
        match configure_response {
            StratumResponses::StandardResponse { std_response } => {
                let result = std_response.result.unwrap();
                assert_eq!(result["version-rolling"], true);
                assert_eq!(result["version-rolling.mask"], "1fffe000");
            }
            _ => panic!("Expected StandardResponse from mining.configure"),
        }
        // handle_submit validates against self.version_rolling_mask, not the wire response
        assert_eq!(
            mock_downstream_handler.version_rolling_mask.as_deref(),
            Some("1fffe000")
        );

        // Rebuild the coinbase to construct the expected block with the matching
        // merkle root. extranonce1 must be set first (above) so it matches exactly.
        let extranonce1_hex = hex::encode(&mock_downstream_handler.extranonce1);
        let extranonce2 = "0000000003000000";
        let coinbase_hex = format!(
            "{}{}{}{}",
            constructed_test_notification_ref.coinbase1,
            extranonce1_hex,
            extranonce2,
            constructed_test_notification_ref.coinbase2,
        );
        let coinbase_bytes = hex::decode(&coinbase_hex).unwrap();
        let mut cursor = Cursor::new(coinbase_bytes);
        let coinbase_tx = bitcoin::Transaction::consensus_decode(&mut cursor).unwrap();
        let merkle_root_bytes = calculate_merkle_root(coinbase_tx.compute_txid(), &[]);
        let merkle_root = TxMerkleNode::from_byte_array(merkle_root_bytes);
        // BIP310: miner mask ffffffff & pool limit 0x1FFFE000 = 0x1FFFE000 stored mask.
        // version_bits=0 => final_version = (0x20000000 & !0x1FFFE000) | 0 = 0x20000000
        let bits = test_template_header.bits;
        let ntime = u32::from_str_radix("68df7e33", 16).unwrap();
        let valid_nonce = TEST_VALID_NONCE;
        let valid_nonce_hex = format!("{:08x}", valid_nonce);

        let test_submit_request_params = json!([
            "bitaxe",
            numeric_job_id.to_string(),
            extranonce2,
            format!("{:08x}", ntime),
            valid_nonce_hex,
            "00000000"
        ]);
        let submit_response: StratumResponses = mock_downstream_handler
            .handle_submit(
                &test_submit_request_params,
                mock_global_job_store.clone(),
                2,
                swarm_handler_arc,
                None,
                None,
                None, // Add upstream_difficulty argument
            )
            .await
            .unwrap();
        match submit_response {
            StratumResponses::StandardResponse { std_response } => {
                let resp = std_response.result.unwrap();
                let json_response = resp.as_bool().unwrap();
                assert_eq!(json_response, true);
            }
            _ => {
                panic!("Expected StandardResponse, got a different response type");
            }
        }

        let mut complete_coinbase = coinbase_tx.clone();
        complete_coinbase
            .input
            .get_mut(0)
            .unwrap()
            .witness
            .push(vec![0u8; 32]);
        let complete_block_header = BlockHeader {
            version: BlockVersion::from_consensus(536870912),
            prev_blockhash: test_template_header.prev_blockhash,
            merkle_root,
            time: ntime,
            bits,
            nonce: valid_nonce,
        };
        let complete_block = bitcoin::Block {
            header: complete_block_header,
            txdata: vec![complete_coinbase],
        };
        let complete_block_hex = hex::encode(serialize(&complete_block));

        let expected_complete_block_hex = "00000020e6ebb395a1e2ba60f17650d790309e21af08062229ad955376ac57430000000090dea459e4b4db9ed0d542fc9415f04312b9b2fc1c3b07bd7a417b715d948ab4337edf68ffff7f200300000001020000000001010000000000000000000000000000000000000000000000000000000000000000ffffffff1e02611e10000000009495ac080000000003000000094272616964706f6f6cffffffff0300f2052a01000000160014e470d0179325db88b55771f6c0a5139dd81d73180000000000000000266a24aa21a9ede2f61c3f71d1defd3fa999dfa36953755c690689799962b48bebd836974e8cf900000000000000002a6a286272616964706f6f6c5f626561645f6d657461646174615f686173685f33326201020304050607080120000000000000000000000000000000000000000000000000000000000000000000000000";
        assert_eq!(complete_block_hex, expected_complete_block_hex);

        assert!(complete_block_hex.starts_with("00000020"));
        assert!(complete_block_hex
            .contains("e6ebb395a1e2ba60f17650d790309e21af08062229ad955376ac574300000000"));
    }
    /// Minimal job+client setup used by the ntime/nonce fast-fail tests.
    async fn submit_setup() -> (
        DownstreamClient,
        Arc<Mutex<GlobalJobStore>>,
        Arc<Mutex<SwarmHandler>>,
        u64,
    ) {
        let template = BlockTemplate {
            bits: bitcoin::pow::CompactTarget::from_unprefixed_hex("207fffff").unwrap(),
            ..BlockTemplate::default()
        };
        let job_details = Arc::new(JobDetails {
            blocktemplate: template,
            coinbase1: String::new(),
            coinbase2: String::new(),
            coinbase_merkle_path: vec![],
            coinbase_witness_commitment: None,
            job_sent_time: 0,
            is_upstream_job: false,
        });
        let store = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let job_id = store
            .lock()
            .await
            .insert(TemplateId::Braidpool(1), job_details);
        let mut client = DownstreamClient::new(PoolNetwork::Cpunet);
        client.authorized = true;
        client.extranonce1 = vec![0u8; 8];
        let test_braid = Arc::new(RwLock::new(braid::Braid::new(vec![], PoolNetwork::Cpunet)));
        let (_db, db_tx) = DBHandler::new_in_memory(PoolNetwork::Cpunet).await.unwrap();
        let (swarm, _rx) = SwarmHandler::new(test_braid, db_tx, DashboardEvents::new());
        let swarm_arc = Arc::new(Mutex::new(swarm));
        (client, store, swarm_arc, job_id)
    }

    #[tokio::test]
    async fn non_hex_ntime_returns_err_before_coinbase_work() {
        let (mut client, map, swarm, job_id) = submit_setup().await;
        let params = json!([
            "miner",
            job_id.to_string(),
            "0000000000000000", // extranonce2
            "zzzzzzzz",         // invalid ntime — not hex
            "00000000",         // nonce
        ]);
        let result = client
            .handle_submit(&params, map, 1, swarm, None, None, None)
            .await;
        assert!(
            matches!(result, Err(StratumErrors::InvalidMethodParams { .. })),
            "non-hex ntime must be rejected before coinbase work"
        );
    }

    #[tokio::test]
    async fn unpadded_nonce_not_rejected_by_length_check() {
        // Pins the decision not to enforce strict 8-char width on nonce.
        // A miner using {:x} formatting sends "3" for nonce 3 — correct value, just unpadded.
        // A length check would reject valid shares like this one.
        let (mut client, map, swarm, job_id) = submit_setup().await;
        let params = json!([
            "miner",
            job_id.to_string(),
            "0000000000000000",
            "68df7e33",
            "3", // unpadded nonce, correct value
        ]);
        let result = client
            .handle_submit(&params, map, 1, swarm, None, None, None)
            .await;
        // Passes the parse step; fails later at coinbase decode (InvalidCoinbase),
        // not at nonce parsing (InvalidMethodParams).
        assert!(
            !matches!(result, Err(StratumErrors::InvalidMethodParams { .. })),
            "unpadded nonce must not be rejected before coinbase work"
        );
    }

    #[test]
    fn prev_hash_test() {
        let prev_test_hash = "00000000cbdd48c69c45ffd07dc26fc3668bb70870374354535061f8f5304c7c";
        let reversed_hash = reverse_four_byte_chunks(prev_test_hash).unwrap();

        assert_eq!(
            reversed_hash,
            "f5304c7c535061f870374354668bb7087dc26fc39c45ffd0cbdd48c600000000".to_string()
        );
    }
    #[test]
    fn test_merkle_root_construction() {
        let coinbase_string_non_segwit = "02000000010000000000000000000000000000000000000000000000000000000000000000ffffffff170305190408ac53db1b00000000094272616964706f6f6cffffffff03c81d039500000000160014af0ce4a33e61762bde14de428440a9def7acc9310000000000000000266a24aa21a9edac3e72f41e3e7cda29fa3e372e7209108db9c2b2bff9e7b51fdffb10b89a9e4300000000000000002a6a286272616964706f6f6c5f626561645f6d657461646174615f686173685f333262010203040506070800000000";
        let coinbase_bytes = hex::decode(coinbase_string_non_segwit).unwrap();
        let mut cursor = Cursor::new(coinbase_bytes);
        let coinbase_tx = Transaction::consensus_decode(&mut cursor).unwrap();
        let coinbase_wtxid = coinbase_tx.compute_wtxid();
        let coinbase_txid = coinbase_tx.compute_txid();
        assert_eq!(coinbase_txid.to_string(), coinbase_wtxid.to_string());
        let test_merkle_branches = [
            "0ce0d53011438c88cdff30f6312ca67d87bf14fb39e449a5cf90cd369d750e21",
            "562d5094b1362ac66b126a910908eea2a17b06891483ee90447914dcad65c96b",
            "d485ae53320318f499c91e3b8899c004d10ba358aa143ace70aab9f4448aac0e",
            "37aabcd6778b0a07f06c7d9f5f12ca156b679bdf69f1c6327a06d30c0002b49d",
            "408040846f74ad0a82e58a17431b8fde5f62e5e913f34ffe21e29b907eda7e0f",
        ];
        let mut merkle_branches_serialized: Vec<Vec<u8>> = Vec::new();
        for merkle_branch_str in test_merkle_branches {
            let mut merkle_branch_bytes: [u8; 32] = [0u8; 32];
            hex::decode_to_slice(merkle_branch_str, &mut merkle_branch_bytes).unwrap();
            merkle_branches_serialized.push(Vec::from(merkle_branch_bytes));
        }
        println!("Merkle branches bytes - {:?}", merkle_branches_serialized);
        let merkle_root_bytes =
            calculate_merkle_root(coinbase_txid, &merkle_branches_serialized.as_slice());
        let mr = TxMerkleNode::from_byte_array(merkle_root_bytes);
        println!("Merkle root - {:?}", mr.to_string());
        assert_eq!(
            mr.to_string(),
            "690699e45d09d84d81cb58a4f8ba734e7fc90856d8b24524797f9a54ff57b1a1".to_string()
        );
    }

    #[test]
    fn test_unique_extranonce1_per_connection() {
        let client1 = DownstreamClient::new(PoolNetwork::Cpunet);
        let client2 = DownstreamClient::new(PoolNetwork::Cpunet);
        let client3 = DownstreamClient::new(PoolNetwork::Cpunet);

        // connection_ids must be strictly increasing
        assert!(client2.connection_id() > client1.connection_id());
        assert!(client3.connection_id() > client2.connection_id());

        // extranonce1 must be unique across all three connections
        assert_ne!(client1.extranonce1, client2.extranonce1);
        assert_ne!(client2.extranonce1, client3.extranonce1);
        assert_ne!(client1.extranonce1, client3.extranonce1);

        // extranonce1 must be exactly EXTRANONCE1_SIZE bytes
        assert_eq!(client1.extranonce1.len(), UPSTREAM_EXTRANONCE1_SIZE);
        assert_eq!(client2.extranonce1.len(), UPSTREAM_EXTRANONCE1_SIZE);
        assert_eq!(client3.extranonce1.len(), UPSTREAM_EXTRANONCE1_SIZE);
    }

    // ShareCounters tests

    async fn minimal_swarm() -> Arc<Mutex<SwarmHandler>> {
        let braid = Arc::new(RwLock::new(braid::Braid::new(vec![], PoolNetwork::Cpunet)));
        let (_db, db_tx) = DBHandler::new_in_memory(PoolNetwork::Cpunet).await.unwrap();
        let (sh, _rx) = SwarmHandler::new(Arc::clone(&braid), db_tx, DashboardEvents::new());
        Arc::new(Mutex::new(sh))
    }

    async fn job_store_with_entry() -> (Arc<Mutex<GlobalJobStore>>, u64, Arc<Mutex<SwarmHandler>>) {
        let swarm_handler_arc = minimal_swarm().await;

        let mut test_witness = bitcoin::Witness::new();
        test_witness.push(vec![0u8; 32]);
        let coinbase_tx = bitcoin::Transaction {
            version: bitcoin::blockdata::transaction::Version::TWO,
            input: vec![bitcoin::TxIn {
                previous_output: bitcoin::OutPoint {
                    txid: bitcoin::Txid::from_str(
                        "0000000000000000000000000000000000000000000000000000000000000000",
                    )
                    .unwrap(),
                    vout: bitcoin::OutPoint::null().vout,
                },
                script_sig: bitcoin::ScriptBuf::from_hex(
                    "02611e1001010101010101010101010101010101094272616964706f6f6c",
                )
                .unwrap(),
                sequence: bitcoin::Sequence::MAX,
                witness: test_witness.clone(),
            }],
            output: vec![
                bitcoin::TxOut {
                    value: bitcoin::Amount::from_btc(50.0).unwrap(),
                    script_pubkey: bitcoin::ScriptBuf::from_hex(
                        "0014e470d0179325db88b55771f6c0a5139dd81d7318",
                    )
                    .unwrap(),
                },
                bitcoin::TxOut {
                    value: bitcoin::Amount::from_sat(0),
                    script_pubkey: bitcoin::ScriptBuf::from_hex(
                        "6a24aa21a9ede2f61c3f71d1defd3fa999dfa36953755c690689799962b48bebd836974e8cf9",
                    )
                    .unwrap(),
                },
                bitcoin::TxOut {
                    value: bitcoin::Amount::from_sat(0),
                    script_pubkey: bitcoin::ScriptBuf::from_hex(
                        "6a286272616964706f6f6c5f626561645f6d657461646174615f686173685f3332620102030405060708",
                    )
                    .unwrap(),
                },
            ],
            lock_time: bitcoin::absolute::LockTime::ZERO,
        };
        let template_header = bitcoin::block::Header {
            bits: bitcoin::pow::CompactTarget::from_unprefixed_hex("207fffff").unwrap(),
            nonce: 0,
            version: bitcoin::block::Version::from_consensus(536870912),
            time: 1759477299u32,
            prev_blockhash: bitcoin::BlockHash::from_str(
                "000000004357ac765395ad29220608af219e3090d75076f160bae2a195b3ebe6",
            )
            .unwrap(),
            merkle_root: TxMerkleNode::from_byte_array([0u8; 32]),
        };
        let mut template = BlockTemplate {
            version: template_header.version,
            previousblockhash: template_header.prev_blockhash,
            transactions: vec![coinbase_tx],
            curtime: template_header.time,
            bits: template_header.bits,
            ..Default::default()
        };
        let notification = Notifier::construct_job_notification(
            false,
            template.clone(),
            TemplateId::Braidpool(1),
            vec![],
        )
        .await
        .unwrap();
        template.transactions.remove(0);
        let unix_ts = std::time::SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_secs()
            .to_u32()
            .unwrap();
        let job_details = JobDetails {
            blocktemplate: template,
            coinbase1: notification.coinbase1.clone(),
            coinbase2: notification.coinbase2.clone(),
            coinbase_merkle_path: vec![],
            coinbase_witness_commitment: Some(test_witness),
            job_sent_time: unix_ts,
            is_upstream_job: false,
        };
        let map = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let job_id = map
            .lock()
            .await
            .insert(TemplateId::Braidpool(1), Arc::new(job_details));
        (map, job_id, swarm_handler_arc)
    }

    #[tokio::test]
    async fn test_share_counter_bogus_job_id_counts_stale() {
        let mut client = DownstreamClient::new(PoolNetwork::Cpunet);
        client.authorized = true;
        // Empty store — job 99999 doesn't exist, lookup must count as stale.
        let map = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let params = json!([
            "worker",
            "99999",
            "0000000000000000",
            "68df7e33",
            "00000001"
        ]);
        let result = client
            .handle_submit(&params, map, 1, minimal_swarm().await, None, None, None)
            .await;
        assert!(result.is_err());
        assert_eq!(client.share_counters.stale, 1);
        assert_eq!(client.share_counters.invalid, 0);
        assert_eq!(client.share_counters.accepted, 0);
    }

    #[tokio::test]
    async fn test_share_counter_below_target_counts_invalid() {
        // Submits a known-failing nonce against the 207fffff (min-difficulty) job
        // from job_store_with_entry. From submit_work_version_rolling we know
        // that with extranonce1=000000009495ac08, extranonce2=0000000003000000,
        // ntime=68df7e33, the valid nonce is 3 — so nonce 0 fails PoW.
        // The share returns Ok(false), not Err — which is exactly why
        // return-type classification would miscount it as accepted.
        let (map, job_id, sh_arc) = job_store_with_entry().await;
        let mut client = DownstreamClient::new(PoolNetwork::Cpunet);
        client.authorized = true;
        client.extranonce1 = hex::decode("000000009495ac08").unwrap();

        let params = json!([
            "worker",
            job_id.to_string(),
            "0000000003000000",
            "68df7e33",
            "00000000"
        ]);
        let result = client
            .handle_submit(&params, map, 1, sh_arc, None, None, None)
            .await;
        // Stratum protocol: returns Ok(false) for rejected share, not Err
        assert!(result.is_ok());
        assert_eq!(client.share_counters.invalid, 1);
        assert_eq!(client.share_counters.accepted, 0);
        assert_eq!(client.share_counters.stale, 0);
    }

    #[tokio::test]
    async fn test_share_counter_valid_submit_counts_accepted() {
        let (map, job_id, sh_arc) = job_store_with_entry().await;
        let mut client = DownstreamClient::new(PoolNetwork::Cpunet);
        client.authorized = true;
        // Must match the extranonce1 embedded in the coinbase built by job_store_with_entry.
        client.extranonce1 = hex::decode("000000009495ac08").unwrap();

        // This deterministic fixture's known-valid nonce is 3.
        let extranonce2 = "0000000003000000";
        let ntime = 0x68df7e33u32;
        let valid_nonce = TEST_VALID_NONCE;

        let params = json!([
            "bitaxe",
            job_id.to_string(),
            extranonce2,
            format!("{:08x}", ntime),
            format!("{:08x}", valid_nonce)
        ]);
        // propagate_valid_bead may fail in test (no real swarm) — accepted is
        // bumped before propagation so the counter is valid regardless.
        let _ = client
            .handle_submit(&params, map, 1, sh_arc, None, None, None)
            .await;
        assert_eq!(client.share_counters.accepted, 1);
        assert_eq!(client.share_counters.stale, 0);
        assert_eq!(client.share_counters.invalid, 0);
    }

    #[tokio::test]
    async fn test_share_counter_unauthorized_submit_counts_invalid() {
        // authorized stays false (default) — the auth gate rejects before params
        // are parsed, so valid-looking params ensure the only failure is the auth check.
        let mut client = DownstreamClient::new(PoolNetwork::Cpunet);
        let map = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let params = json!(["worker", "1", "0000000000000000", "68df7e33", "00000001"]);
        let result = client
            .handle_submit(&params, map, 1, minimal_swarm().await, None, None, None)
            .await;
        assert!(result.is_err());
        assert_eq!(client.share_counters.invalid, 1);
        assert_eq!(client.share_counters.stale, 0);
        assert_eq!(client.share_counters.accepted, 0);
    }

    /// Verify that the server stops accepting TCP connections once the configured limit is
    /// reached, and that connections below the limit are accepted normally.
    #[tokio::test]
    async fn test_connection_limit_rejects_at_capacity() {
        const TEST_LIMIT: usize = 2;

        let connection_mapping = Arc::new(RwLock::new(ConnectionMapping::new()));
        let job_store = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let notify_tx = mpsc::channel::<NotifyCmd>(32).0;
        let genesis_beads = Vec::from([]);
        let test_braid = Arc::new(RwLock::new(braid::Braid::new(
            genesis_beads,
            PoolNetwork::Cpunet,
        )));
        let (_test_db_handler, test_db_tx) =
            DBHandler::new_in_memory(PoolNetwork::Cpunet).await.unwrap();
        let (swarm_handler, _swarm_rx) =
            SwarmHandler::new(Arc::clone(&test_braid), test_db_tx, DashboardEvents::new());
        let swarm_handler_arc = Arc::new(Mutex::new(swarm_handler));
        let ibd = Arc::new(AtomicBool::new(false));

        let config = StratumServerConfig {
            hostname: "127.0.0.1".to_string(),
            max_downstream_connections: TEST_LIMIT,
            ..Default::default()
        };

        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let bound_addr = listener.local_addr().unwrap();
        let addr = bound_addr.to_string();

        let mut server = Server::new(
            config,
            connection_mapping.clone(),
            None,
            PoolNetwork::Cpunet,
        );

        tokio::spawn(async move {
            let _ = server
                .run_stratum_service(
                    listener,
                    job_store,
                    notify_tx,
                    swarm_handler_arc,
                    ibd,
                    None,
                    None,
                    None,
                )
                .await;
        });

        // Connect TEST_LIMIT miners — all should be accepted.
        let mut kept_streams = Vec::new();
        for i in 0..TEST_LIMIT {
            let mut stream = TcpStream::connect(&addr).await.unwrap();
            let msg = format!(
                r#"{{"id":{},"method":"mining.subscribe","params":[]}}"#,
                i + 1
            );
            stream.write_all(msg.as_bytes()).await.unwrap();
            stream.write_all(b"\n").await.unwrap();
            kept_streams.push(stream);
        }

        // Give the server time to register all connections.
        tokio::time::sleep(std::time::Duration::from_millis(200)).await;
        assert_eq!(
            connection_mapping
                .read()
                .await
                .downstream_channel_mapping
                .len(),
            TEST_LIMIT,
            "Expected all {} connections to be registered",
            TEST_LIMIT
        );

        // One more connection at the limit — must not be registered in the map.
        // The TCP handshake succeeds (the OS queues it) but the server's accept loop
        // reads it and immediately continues without registering it.
        let mut over_limit = TcpStream::connect(&addr).await.unwrap();
        over_limit
            .write_all(b"{\"id\":99,\"method\":\"mining.subscribe\",\"params\":[]}\n")
            .await
            .unwrap();
        tokio::time::sleep(std::time::Duration::from_millis(200)).await;

        assert_eq!(
            connection_mapping
                .read()
                .await
                .downstream_channel_mapping
                .len(),
            TEST_LIMIT,
            "Connection count must not exceed the configured limit"
        );

        drop(kept_streams);
    }

    #[tokio::test]
    async fn test_configure_accepts_integer_min_bit_count() {
        // The request from the BIP310 example: min-bit-count is an integer.
        let mut client = DownstreamClient::new(PoolNetwork::Cpunet);
        let request = json!([
            ["version-rolling"],
            {
                "version-rolling.mask": "1fffe000",
                "version-rolling.min-bit-count": 2
            }
        ]);

        let response = client
            .handle_configure(&request, 1, None)
            .await
            .expect("a BIP310 configure request should be accepted");

        match response {
            StratumResponses::StandardResponse { std_response } => {
                let result = std_response.result.unwrap();
                assert_eq!(result["version-rolling"], true);
                assert_eq!(result["version-rolling.mask"], "1fffe000");
                assert_eq!(result["version-rolling.min-bit-count"], 2);
            }
            _ => panic!("Expected StandardResponse from mining.configure"),
        }
        assert_eq!(client.version_rolling_mask.as_deref(), Some("1fffe000"));
    }

    #[tokio::test]
    async fn test_configure_with_bad_min_bit_count_leaves_mask_unset() {
        // BIP310 sends an integer, so the hex string form is rejected.
        let mut client = DownstreamClient::new(PoolNetwork::Cpunet);
        let request = json!([
            ["version-rolling"],
            {
                "version-rolling.mask": "1fffe000",
                "version-rolling.min-bit-count": "00000002"
            }
        ]);

        assert!(client.handle_configure(&request, 1, None).await.is_err());
        // A rejected configure must not leave version rolling on.
        assert_eq!(client.version_rolling_mask, None);
        assert_eq!(client.version_rolling_min_bit, None);
    }

    #[tokio::test]
    async fn test_configure_without_mask_uses_bip310_default() {
        // BIP310: a missing mask defaults to "ffffffff".
        let mut client = DownstreamClient::new(PoolNetwork::Cpunet);
        let request = json!([
            ["version-rolling"],
            { "version-rolling.min-bit-count": 2 }
        ]);

        let response = client
            .handle_configure(&request, 1, None)
            .await
            .expect("a configure request without a mask should be accepted");

        // ffffffff & 0x1FFFE000, the same mask the reply sends to the miner.
        assert_eq!(client.version_rolling_mask.as_deref(), Some("1fffe000"));
        assert_eq!(client.version_rolling_min_bit, Some(2));
        match response {
            StratumResponses::StandardResponse { std_response } => {
                let result = std_response.result.unwrap();
                assert_eq!(result["version-rolling"], true);
                assert_eq!(result["version-rolling.mask"], "1fffe000");
                assert_eq!(result["version-rolling.min-bit-count"], 2);
            }
            _ => panic!("Expected StandardResponse from mining.configure"),
        }
    }

    #[tokio::test]
    async fn test_configure_replies_with_negotiated_mask() {
        // The reply mask must be the negotiated one, the same as the stored mask.
        let mut client = DownstreamClient::new(PoolNetwork::Cpunet);
        let request = json!([
            ["version-rolling"],
            {
                "version-rolling.mask": "f8000000",
                "version-rolling.min-bit-count": 2
            }
        ]);

        let response = client
            .handle_configure(&request, 1, None)
            .await
            .expect("a configure request with a wide mask should be accepted");

        assert_eq!(client.version_rolling_mask.as_deref(), Some("18000000"));
        match response {
            StratumResponses::StandardResponse { std_response } => {
                let result = std_response.result.unwrap();
                assert_eq!(result["version-rolling"], true);
                assert_eq!(result["version-rolling.mask"], "18000000");
            }
            _ => panic!("Expected StandardResponse from mining.configure"),
        }
    }

    #[tokio::test]
    async fn test_reconfigure_without_version_rolling_turns_it_off() {
        // The state must follow the latest reply; params without the extension are ignored.
        let mut client = DownstreamClient::new(PoolNetwork::Cpunet);
        let first = json!([
            ["version-rolling"],
            {
                "version-rolling.mask": "1fffe000",
                "version-rolling.min-bit-count": 2
            }
        ]);
        let second = json!([
            ["minimum-difficulty"],
            {
                "minimum-difficulty.value": 2048,
                "version-rolling.mask": "1fffe000",
                "version-rolling.min-bit-count": 2
            }
        ]);

        client
            .handle_configure(&first, 1, None)
            .await
            .expect("the first configure request should be accepted");
        let response = client
            .handle_configure(&second, 2, None)
            .await
            .expect("the second configure request should be accepted");

        match response {
            StratumResponses::StandardResponse { std_response } => {
                let result = std_response.result.unwrap();
                assert_eq!(result["version-rolling"], false);
                assert_eq!(result.get("version-rolling.mask"), None);
            }
            _ => panic!("Expected StandardResponse from mining.configure"),
        }
        assert_eq!(client.version_rolling_mask, None);
        assert_eq!(client.version_rolling_min_bit, None);
    }

    #[tokio::test]
    async fn test_configure_minimum_difficulty_only_leaves_rolling_off() {
        // A request without version-rolling must not enable it.
        let mut client = DownstreamClient::new(PoolNetwork::Cpunet);
        let request = json!([
            ["minimum-difficulty"],
            { "minimum-difficulty.value": 2048 }
        ]);

        let response = client
            .handle_configure(&request, 1, None)
            .await
            .expect("a minimum-difficulty configure request should be accepted");

        assert_eq!(client.version_rolling_mask, None);
        assert_eq!(client.version_rolling_min_bit, None);
        match response {
            StratumResponses::StandardResponse { std_response } => {
                let result = std_response.result.unwrap();
                assert_eq!(result["version-rolling"], false);
                assert_eq!(result.get("version-rolling.mask"), None);
                assert_eq!(result.get("version-rolling.min-bit-count"), None);
            }
            _ => panic!("Expected StandardResponse from mining.configure"),
        }
    }

    /// `template_ready_at` must survive the `NotifyCmd` channel hop unchanged — if it were
    /// re-captured after receipt instead of passed through, latency measurements would
    /// silently exclude time spent queued in the channel.
    #[tokio::test]
    async fn template_ready_at_survives_channel_hop() {
        let (tx, mut rx) = tokio::sync::mpsc::channel::<NotifyCmd>(1);
        let sent_at = Instant::now();
        tx.send(NotifyCmd::SendToAll {
            template: BlockTemplate::default(),
            merkle_branch_coinbase: vec![],
            template_id: TemplateId::default(),
            template_ready_at: sent_at,
        })
        .await
        .unwrap();

        let NotifyCmd::SendToAll {
            template_ready_at, ..
        } = rx.recv().await.unwrap()
        else {
            panic!("unexpected variant");
        };
        assert_eq!(
            template_ready_at, sent_at,
            "instant must not be re-derived after the channel hop"
        );
    }
    // scriptSig: BIP-34 height (02 611e) + 16 × 0x01 (EXTRANONCE_SEPARATOR) + pool_id
    fn make_test_template() -> BlockTemplate {
        let mut witness = bitcoin::Witness::new();
        witness.push(vec![0u8; 32]);
        let coinbase = bitcoin::Transaction {
            version: bitcoin::transaction::Version::TWO,
            input: vec![bitcoin::TxIn {
                previous_output: bitcoin::OutPoint::null(),
                script_sig: bitcoin::ScriptBuf::from_hex(
                    "02611e1001010101010101010101010101010101094272616964706f6f6c",
                )
                .unwrap(),
                sequence: bitcoin::Sequence::MAX,
                witness,
            }],
            output: vec![
                bitcoin::TxOut {
                    value: bitcoin::Amount::from_btc(50.0).unwrap(),
                    script_pubkey: bitcoin::ScriptBuf::from_hex(
                        "0014e470d0179325db88b55771f6c0a5139dd81d7318",
                    )
                    .unwrap(),
                },
                bitcoin::TxOut {
                    value: bitcoin::Amount::from_sat(0),
                    script_pubkey: bitcoin::ScriptBuf::from_hex(
                        "6a24aa21a9ede2f61c3f71d1defd3fa999dfa36953755c690689799962b48bebd836974e8cf9",
                    )
                    .unwrap(),
                },
            ],
            lock_time: bitcoin::locktime::absolute::LockTime::ZERO,
        };
        BlockTemplate {
            version: bitcoin::block::Version::from_consensus(536870912),
            previousblockhash: bitcoin::BlockHash::from_str(
                "000000004357ac765395ad29220608af219e3090d75076f160bae2a195b3ebe6",
            )
            .unwrap(),
            transactions: vec![coinbase],
            curtime: 1759477299,
            bits: bitcoin::pow::CompactTarget::from_unprefixed_hex("207fffff").unwrap(),
            ..Default::default()
        }
    }

    async fn insert_test_peer(
        conn_map: &Arc<RwLock<ConnectionMapping>>,
        peer: &str,
        sender: mpsc::Sender<String>,
        control_tx: mpsc::Sender<ControlMsg>,
    ) {
        conn_map.write().await.downstream_channel_mapping.insert(
            peer.to_string(),
            ConnectionInfo {
                connection_id: 0,
                sender,
                control_tx,
            },
        );
    }

    #[tokio::test]
    async fn test_notify_skips_full_queue_miner() {
        let (notify_tx, notify_rx) = mpsc::channel::<NotifyCmd>(8);
        let job_store = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let conn_map = Arc::new(RwLock::new(ConnectionMapping::new()));

        let (slow_tx, _slow_rx) = mpsc::channel::<String>(1);
        let (slow_ctrl_tx, _slow_ctrl_rx) = mpsc::channel::<ControlMsg>(10);
        slow_tx.try_send("prefilled".to_string()).unwrap();

        let (fast_tx, mut fast_rx) = mpsc::channel::<String>(16);
        let (fast_ctrl_tx, _fast_ctrl_rx) = mpsc::channel::<ControlMsg>(10);

        insert_test_peer(&conn_map, "slow", slow_tx, slow_ctrl_tx).await;
        insert_test_peer(&conn_map, "fast", fast_tx, fast_ctrl_tx).await;

        let mut notifier = Notifier::new(notify_rx, job_store);
        let conn_map_clone = Arc::clone(&conn_map);
        tokio::spawn(async move {
            let mut latest_template = Arc::new(Mutex::new(BlockTemplate::default()));
            let mut latest_merkle = Arc::new(Mutex::new(vec![]));
            let latest_id = Arc::new(Mutex::new(TemplateId::Braidpool(1)));
            let _ = notifier
                .run_notifier(
                    conn_map_clone,
                    &mut latest_template,
                    &mut latest_merkle,
                    latest_id,
                    None,
                    None,
                )
                .await;
        });

        notify_tx
            .send(NotifyCmd::SendToAll {
                template: make_test_template(),
                merkle_branch_coinbase: vec![],
                template_id: TemplateId::Braidpool(1),
                template_ready_at: std::time::Instant::now(),
            })
            .await
            .unwrap();

        let received = tokio::time::timeout(std::time::Duration::from_millis(200), fast_rx.recv())
            .await
            .expect("timed out — notify loop blocked on slow miner")
            .expect("channel closed");

        let parsed: serde_json::Value = serde_json::from_str(&received).unwrap();
        assert_eq!(parsed["method"], "mining.notify");
    }

    #[tokio::test]
    async fn test_notify_disconnects_after_max_failures() {
        let (notify_tx, notify_rx) = mpsc::channel::<NotifyCmd>(16);
        let job_store = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let conn_map = Arc::new(RwLock::new(ConnectionMapping::new()));

        let (miner_tx, _miner_rx) = mpsc::channel::<String>(1);
        let (ctrl_tx, mut ctrl_rx) = mpsc::channel::<ControlMsg>(10);
        miner_tx.try_send("prefilled".to_string()).unwrap();

        insert_test_peer(&conn_map, "slow", miner_tx, ctrl_tx).await;

        let mut notifier = Notifier::new(notify_rx, job_store);
        let conn_map_clone = Arc::clone(&conn_map);
        tokio::spawn(async move {
            let mut latest_template = Arc::new(Mutex::new(BlockTemplate::default()));
            let mut latest_merkle = Arc::new(Mutex::new(vec![]));
            let latest_id = Arc::new(Mutex::new(TemplateId::Braidpool(1)));
            let _ = notifier
                .run_notifier(
                    conn_map_clone,
                    &mut latest_template,
                    &mut latest_merkle,
                    latest_id,
                    None,
                    None,
                )
                .await;
        });

        for _ in 0..crate::MAX_CONSECUTIVE_SEND_FAILURES {
            notify_tx
                .send(NotifyCmd::SendToAll {
                    template: make_test_template(),
                    merkle_branch_coinbase: vec![],
                    template_id: TemplateId::Braidpool(1),
                    template_ready_at: std::time::Instant::now(),
                })
                .await
                .unwrap();
        }

        let ctrl_msg = tokio::time::timeout(std::time::Duration::from_millis(500), ctrl_rx.recv())
            .await
            .expect("timed out — disconnect not sent")
            .expect("control channel closed");

        assert!(
            matches!(ctrl_msg, ControlMsg::Disconnect),
            "expected ControlMsg::Disconnect"
        );
    }

    #[tokio::test]
    async fn test_notify_sets_clean_jobs_after_dropped_job() {
        let (notify_tx, notify_rx) = mpsc::channel::<NotifyCmd>(8);
        let job_store = Arc::new(Mutex::new(GlobalJobStore::new(
            crate::GLOBAL_JOB_STORE_CAPACITY,
        )));
        let conn_map = Arc::new(RwLock::new(ConnectionMapping::new()));

        let (miner_tx, mut miner_rx) = mpsc::channel::<String>(2);
        let (ctrl_tx, _ctrl_rx) = mpsc::channel::<ControlMsg>(10);
        miner_tx.try_send("prefilled".to_string()).unwrap();
        miner_tx.try_send("prefilled2".to_string()).unwrap();

        insert_test_peer(&conn_map, "miner", miner_tx, ctrl_tx).await;

        let mut notifier = Notifier::new(notify_rx, job_store);
        let conn_map_clone = Arc::clone(&conn_map);
        tokio::spawn(async move {
            let mut latest_template = Arc::new(Mutex::new(BlockTemplate::default()));
            let mut latest_merkle = Arc::new(Mutex::new(vec![]));
            let latest_id = Arc::new(Mutex::new(TemplateId::Braidpool(1)));
            let _ = notifier
                .run_notifier(
                    conn_map_clone,
                    &mut latest_template,
                    &mut latest_merkle,
                    latest_id,
                    None,
                    None,
                )
                .await;
        });

        notify_tx
            .send(NotifyCmd::SendToAll {
                template: make_test_template(),
                merkle_branch_coinbase: vec![],
                template_id: TemplateId::Braidpool(1),
                template_ready_at: std::time::Instant::now(),
            })
            .await
            .unwrap();
        // Give the notifier time to process the first SendToAll (which will fail — queue
        // full) so that needs_clean_jobs is set before the queue is drained below.
        tokio::time::sleep(std::time::Duration::from_millis(200)).await;

        let _ = miner_rx.try_recv();
        let _ = miner_rx.try_recv();

        notify_tx
            .send(NotifyCmd::SendToAll {
                template: make_test_template(),
                merkle_branch_coinbase: vec![],
                template_id: TemplateId::Braidpool(1),
                template_ready_at: std::time::Instant::now(),
            })
            .await
            .unwrap();

        let job_json = tokio::time::timeout(std::time::Duration::from_millis(200), miner_rx.recv())
            .await
            .expect("timed out waiting for job after queue drained")
            .expect("channel closed");

        let parsed: serde_json::Value = serde_json::from_str(&job_json).unwrap();
        let clean_jobs = parsed["params"][8]
            .as_bool()
            .expect("clean_jobs must be bool");
        assert!(clean_jobs, "clean_jobs must be true after a dropped job");
    }
}

#[cfg(test)]
mod global_job_store_tests {
    use super::*;

    fn dummy_job() -> Arc<JobDetails> {
        Arc::new(JobDetails {
            blocktemplate: BlockTemplate::default(),
            coinbase1: String::new(),
            coinbase2: String::new(),
            coinbase_merkle_path: vec![],
            coinbase_witness_commitment: None,
            job_sent_time: 0,
            is_upstream_job: false,
        })
    }

    #[test]
    fn eviction_at_capacity() {
        let mut store = GlobalJobStore::new(3);
        let j0 = store.insert(TemplateId::Braidpool(1), dummy_job());
        let j1 = store.insert(TemplateId::Braidpool(2), dummy_job());
        let j2 = store.insert(TemplateId::Braidpool(3), dummy_job());
        // Fourth insert evicts j0; template 1 has no other references so it is freed.
        let j3 = store.insert(TemplateId::Braidpool(4), dummy_job());
        assert!(
            store.get_by_job_id(j0).is_err(),
            "evicted job_id should not resolve"
        );
        assert!(store.get_by_job_id(j1).is_ok());
        assert!(store.get_by_job_id(j2).is_ok());
        assert!(store.get_by_job_id(j3).is_ok());
    }

    #[test]
    fn still_referenced_template_survives_eviction() {
        let mut store = GlobalJobStore::new(3);
        // Two job_ids pointing at the same template_id.
        let j0 = store.insert(TemplateId::Braidpool(1), dummy_job()); // job_id 0 → template 1
        let j1 = store.insert(TemplateId::Braidpool(1), dummy_job()); // job_id 1 → template 1 (Arc reused)
        let j2 = store.insert(TemplateId::Braidpool(2), dummy_job()); // job_id 2 → template 2
                                                                      // Fourth insert evicts j0; template 1 is still referenced by j1, so it stays.
        let j3 = store.insert(TemplateId::Braidpool(3), dummy_job());
        assert!(
            store.get_by_job_id(j0).is_err(),
            "evicted job_id should not resolve"
        );
        assert!(
            store.get_by_job_id(j1).is_ok(),
            "template referenced by j1 must survive"
        );
        assert!(store.get_by_job_id(j2).is_ok());
        assert!(store.get_by_job_id(j3).is_ok());
    }

    #[test]
    fn arc_reuse_on_duplicate_template_id() {
        let mut store = GlobalJobStore::new(5);
        let original = dummy_job();
        let j0 = store.insert(TemplateId::Braidpool(1), Arc::clone(&original));
        let j1 = store.insert(TemplateId::Braidpool(1), dummy_job()); // same template_id, different Arc offered
        let job0 = store.get_by_job_id(j0).unwrap();
        let job1 = store.get_by_job_id(j1).unwrap();
        assert!(
            Arc::ptr_eq(&job0, &job1),
            "both job_ids must point to the same Arc allocation"
        );
    }

    #[test]
    fn evicted_id_returns_not_found() {
        let mut store = GlobalJobStore::new(1);
        let j0 = store.insert(TemplateId::Braidpool(1), dummy_job());
        let _j1 = store.insert(TemplateId::Braidpool(2), dummy_job()); // evicts j0
        assert!(store.get_by_job_id(j0).is_err());
    }

    #[test]
    fn latest_job_id_for_returns_max_id() {
        let mut store = GlobalJobStore::new(10);
        store.insert(TemplateId::Braidpool(1), dummy_job()); // job_id 0
        store.insert(TemplateId::Braidpool(1), dummy_job()); // job_id 1
        store.insert(TemplateId::Braidpool(1), dummy_job()); // job_id 2
        assert_eq!(store.latest_job_id_for(&TemplateId::Braidpool(1)), Some(2));
        assert_eq!(store.latest_job_id_for(&TemplateId::Braidpool(99)), None);
    }

    #[test]
    fn latest_job_id_for_absent_after_eviction() {
        let mut store = GlobalJobStore::new(2);
        store.insert(TemplateId::Braidpool(1), dummy_job()); // job_id 0 → template 1
        store.insert(TemplateId::Braidpool(2), dummy_job()); // job_id 1 → template 2
        store.insert(TemplateId::Braidpool(3), dummy_job()); // job_id 2 → template 3; evicts j0, template 1 freed
                                                             // Template 1 has no remaining job_id, so latest_job_id_for returns None.
        assert_eq!(store.latest_job_id_for(&TemplateId::Braidpool(1)), None);
        assert_eq!(store.latest_job_id_for(&TemplateId::Braidpool(2)), Some(1));
    }
}
