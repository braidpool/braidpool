//These implementations must be defined under lib.rs as they are required for intergration tests
use crate::{rpc_server::DashboardEvents, utils::compute_block_hash};
use bitcoin::hashes::Hash as _;
use bitcoin::{
    consensus::encode::deserialize, ecdsa::Signature, BlockHash, CompactTarget, EcdsaSighashType,
    Txid,
};
use num::ToPrimitive;
use std::{collections::HashMap, str::FromStr, sync::Arc, time::UNIX_EPOCH};

use futures::lock::Mutex;
use tokio::sync::{
    mpsc::{self, Receiver, Sender},
    watch,
};
#[allow(unused_imports)]
use tracing::{debug, error, info, trace, warn};

/// Maximum number of block templates to retain in the in-memory cache.
///
/// This constant limits how many recent block templates, fetched via IPC from Bitcoin node,
/// are kept available for downstream miners. When the cache exceeds this size, the oldest
/// templates are evicted to make room for new ones. This helps prevent unbounded memory
/// growth and ensures efficient resource usage.
pub const MAX_CACHED_TEMPLATES: usize = 90;

/// Capacity of the `GlobalJobStore` shared across all miner connections.
///
/// The store holds `Arc<JobDetails>` entries; all miners share the same allocation.
/// When the store reaches this limit, the oldest job_id is evicted. Template data is
/// freed only once no remaining job_id references it, preventing use-after-eviction.
/// At bead rate (150ms), 20 slots retain ~3s of history for in-flight submits.
pub const GLOBAL_JOB_STORE_CAPACITY: usize = 20;

/// Template data retained by `template_id` so the SV2 share consumer can reconstruct a bead's
/// candidate block from a `ValidatedShare`.
///
/// A validated SV2 share carries only the extranonce and the header nonce fields; the coinbase,
/// merkle branch and the remaining transactions needed to assemble the block (and the bead's
/// committed transaction ids) live on the node side. This is captured when the template is built
/// for the SV2 pool and looked up by the consumer when a share arrives.
#[derive(Debug, Clone)]
pub struct Sv2ReconstructTemplate {
    /// Full serialized template coinbase (already witnessed); the share's extranonce is spliced in.
    pub coinbase_tx: Vec<u8>,
    /// Non-coinbase transactions, in block order, for the bead's committed transaction ids.
    pub transactions: Vec<bitcoin::Transaction>,
    /// Merkle branch from the coinbase to the root (each entry is a 32-byte hash).
    pub merkle_branches: Vec<Vec<u8>>,
    /// Previous block hash for the candidate header.
    pub prev_blockhash: BlockHash,
    /// Compact target (nbits) for the candidate header.
    pub bits: CompactTarget,
    /// Block version for the candidate header.
    pub version: i32,
    /// Template header timestamp, used as the bead's job-sent/start timestamp.
    pub job_timestamp: u32,
}

/// Shared, bounded cache of [`Sv2ReconstructTemplate`] keyed by braidpool `template_id`.
///
/// `tokio::sync::Mutex` because it is shared between the IPC template consumer (which runs on a
/// dedicated current-thread runtime) and the SV2 share consumer (which runs on the main runtime).
pub type Sv2TemplateCache = Arc<tokio::sync::Mutex<HashMap<u64, Sv2ReconstructTemplate>>>;

/// Number of recent SV2 reconstruction templates to retain.
///
/// A share references the template the miner was working on, so only a few recent templates are
/// needed to cover in-flight submits across template refreshes; the oldest is evicted past this.
pub const SV2_RECONSTRUCT_CACHE_SIZE: usize = 16;

use crate::{
    bead::Bead,
    braid::{AddBeadStatus, Braid},
    committed_metadata::{CommittedMetadata, TimeVec, TxIdVec},
    db::BraidpoolDBTypes,
    error::{IPCtemplateError, StratumErrors},
    stratum::{BlockTemplate, NotifyCmd},
    uncommitted_metadata::UnCommittedMetadata,
};
use std::error::Error;
#[macro_use]
pub mod macros;
pub mod audit;
pub mod bead;
pub mod behaviour;
pub mod braid;
pub mod cli;
pub mod committed_metadata;
pub mod config;
pub mod db;
pub mod error;
pub mod ibd_manager;
pub mod ipc;
pub mod peer_manager;
pub mod rpc_server;
pub mod stratum;
pub mod template_creator;
pub mod uncommitted_metadata;
pub mod upstream_pool;
pub mod utils;
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};

//Including the capnp modules after building while compiling the workspace.package
pub mod proxy_capnp {
    include!(concat!(env!("OUT_DIR"), "/proxy_capnp.rs"));
}
pub mod mining_capnp {
    include!(concat!(env!("OUT_DIR"), "/mining_capnp.rs"));
}
pub mod echo_capnp {
    include!(concat!(env!("OUT_DIR"), "/echo_capnp.rs"));
}
pub mod common_capnp {
    include!(concat!(env!("OUT_DIR"), "/common_capnp.rs"));
}
pub mod init_capnp {
    include!(concat!(env!("OUT_DIR"), "/init_capnp.rs"));
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TemplateId {
    /// Internal Braidpool template (sequential counter)
    Braidpool(u64),
    /// Upstream pool template (arbitrary string from upstream)
    Upstream(String),
}

impl TemplateId {
    pub fn from_upstream_string(job_id: &str) -> Self {
        TemplateId::Upstream(job_id.to_string())
    }
}

impl Default for TemplateId {
    fn default() -> Self {
        TemplateId::Braidpool(0)
    }
}

impl fmt::Display for TemplateId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TemplateId::Braidpool(id) => write!(f, "Braidpool({})", id),
            TemplateId::Upstream(id) => write!(f, "Upstream({})", id),
        }
    }
}

/// Global template ID counter that persists across the application lifetime
static GLOBAL_TEMPLATE_COUNTER: AtomicU64 = AtomicU64::new(1);

/// Get the next unique template ID (increments on each call)
pub fn get_next_template_id() -> TemplateId {
    TemplateId::Braidpool(GLOBAL_TEMPLATE_COUNTER.fetch_add(1, Ordering::SeqCst))
}

/// **Length of the extranonce prefix (in bytes).**
///
/// In Stratum mining, the extranonce is split into two parts:
/// `EXTRANONCE1` (prefix) and `EXTRANONCE2` (suffix).
///
/// This constant defines the size of `EXTRANONCE1` as **8 bytes**.
/// Typically assigned by the mining pool to uniquely identify a miner generated randomly or can be done via the peer_addr hash.
pub const EXTRANONCE1_SIZE: usize = 8;

/// **Length of the extranonce suffix (in bytes).**
///
///These are the rollable bits defined under the extanonce,along with nonce and Version which can be worked upon to produce suitable valid share
/// being submitted by the miner via `mining.submit` .
pub const EXTRANONCE2_SIZE: usize = 8;
/// **Separator between `EXTRANONCE1` and `EXTRANONCE2`.**
///
/// This is an array of bytes used to clearly delimit the two extranonce parts.
/// The separator length equals
/// `EXTRANONCE1_SIZE + EXTRANONCE2_SIZE` (16 bytes total),
/// and is filled with the byte value `1u8` for simplicity.
/// can be changed accordingly as per discussion .
pub const EXTRANONCE_SEPARATOR: [u8; EXTRANONCE1_SIZE + EXTRANONCE2_SIZE] =
    [1u8; EXTRANONCE1_SIZE + EXTRANONCE2_SIZE];
/// Consumes block templates received via an IPC channel, updates shared state,
/// and notifies all connected consumers.
///
/// # Parameters
///
/// * `template_rx` - An asynchronous mpsc receiver providing block templates.
///   Each message is a tuple:
///     - `Vec<u8>`: Raw serialized block data.
///     - `Vec<Vec<u8>>`: Merkle branch data for the coinbase transaction.
/// * `notifier_tx` - An asynchronous mpsc sender used to notify all connected
///   components when a new block template is available.
/// * `latest_template_arc` - A thread-safe, mutable reference to the shared
///   [`BlockTemplate`] state, wrapped in an [`Arc`] and [`Mutex`].
/// * `latest_template_merkle_branch_arc` - A thread-safe, mutable reference to the
///   latest Merkle branch data for the coinbase transaction, wrapped in an [`Arc`] and [`Mutex`].
///
/// # Returns
///
/// * `Ok(())` - When the consumer loop completes without errors.
/// * `Err(IPCtemplateError)` - If an unrecoverable IPC template handling error occurs.
pub async fn ipc_template_consumer(
    mut template_rx: mpsc::Receiver<Arc<crate::ipc::client::BlockTemplate>>,
    notifier_tx: mpsc::Sender<NotifyCmd>,
    latest_template_arc: &mut Arc<Mutex<BlockTemplate>>,
    latest_template_merkle_branch_arc: &mut Arc<Mutex<Vec<Vec<u8>>>>,
    template_cache: Arc<
        tokio::sync::Mutex<HashMap<TemplateId, Arc<crate::ipc::client::BlockTemplate>>>,
    >,
    latest_template_id: Arc<Mutex<TemplateId>>,
    // watch::Sender so the pool always sees the latest template and never blocks.
    // A slow pool skips stale intermediate templates; a dropped prev-hash is never lost.
    mut sv2_template_tx: Option<
        watch::Sender<Option<braidpool_common::template::BraidpoolTemplate>>,
    >,
    // Populated alongside each SV2 template forward so the share consumer can reconstruct a bead's
    // candidate block by `template_id`. `None` when SV2 forwarding is disabled.
    sv2_reconstruct_cache: Option<Sv2TemplateCache>,
) -> Result<(), IPCtemplateError> {
    while let Some(ipc_template) = template_rx.recv().await {
        let template_bytes = match &ipc_template.processed_block_hex {
            Some(processed_hex) if !processed_hex.is_empty() => processed_hex,
            _ => {
                warn!(
                    field = "processed_block_hex",
                    "Skipping invalid template - hex payload missing"
                );
                continue;
            }
        };

        if template_bytes.len() > 0 {
            // Generate new template_id for every template
            let template_id = get_next_template_id();
            {
                let mut latest_id = latest_template_id.lock().await;
                *latest_id = template_id.clone();
            }

            // Cache the IPC template with this new ID
            {
                let mut cache = template_cache.lock().await;
                cache.insert(template_id.clone(), ipc_template.clone());

                // Cleanup old templates
                if cache.len() > MAX_CACHED_TEMPLATES {
                    let mut ids: Vec<TemplateId> = cache.keys().cloned().collect();
                    ids.sort_unstable();

                    let remove_count = cache.len() - MAX_CACHED_TEMPLATES;
                    for id in ids.iter().take(remove_count) {
                        cache.remove(id);
                        debug!(template_id = %id, "Removed old template from cache");
                    }
                }
            }

            let candidate_block: Result<
                bitcoin::blockdata::block::Block,
                bitcoin::consensus::encode::Error,
            > = deserialize(&template_bytes);
            let merkle_branch_coinbase = ipc_template.components.coinbase_merkle_path.clone();
            let (template_header, template_transactions) = match candidate_block {
                Ok(template) => (template.header, template.txdata),
                Err(_error) => {
                    return Err(IPCtemplateError::TemplateConsumeError);
                }
            };
            let _coinbase_transaction = template_transactions.get(0);

            debug!(template_id = %template_id, template_header = ?template_header, "New block template");
            let template: BlockTemplate = BlockTemplate {
                version: template_header.version,
                previousblockhash: template_header.prev_blockhash,
                transactions: template_transactions.clone(),
                curtime: template_header.time,
                bits: template_header.bits,
                ..Default::default()
            };

            let mut latest_template = latest_template_arc.lock().await;
            latest_template.version = template.version;
            latest_template.rules = template.rules.clone();
            latest_template.vbavailable = template.vbavailable.clone();
            latest_template.vbrequired = template.vbrequired;
            latest_template.previousblockhash = template.previousblockhash.clone();
            latest_template.transactions = template.transactions.clone();
            latest_template.coinbaseaux = template.coinbaseaux.clone();
            latest_template.coinbasevalue = template.coinbasevalue;
            latest_template.longpollid = template.longpollid.clone();
            latest_template.target = template.target.clone();
            latest_template.mintime = template.mintime;
            latest_template.mutable = template.mutable.clone();
            latest_template.noncerange = template.noncerange.clone();
            latest_template.sigoplimit = template.sigoplimit;
            latest_template.sizelimit = template.sizelimit;
            latest_template.weightlimit = template.weightlimit;
            latest_template.curtime = template.curtime;
            latest_template.bits = template.bits;
            latest_template.height = template.height;
            latest_template.default_witness_commitment =
                template.default_witness_commitment.clone();
            let mut latest_template_merkle_branch = latest_template_merkle_branch_arc.lock().await;
            latest_template_merkle_branch.clear();
            for branch in merkle_branch_coinbase.iter() {
                latest_template_merkle_branch.push(branch.clone());
            }
            info!(
                template_id = %template_id,
                tx_count = %template_transactions.len(),
                "New block template"
            );

            // Notify SV1 miners first — must never be delayed by SV2 backpressure.
            let notification_sent_or_not = notifier_tx
                .send(NotifyCmd::SendToAll {
                    template: template,
                    merkle_branch_coinbase,
                    template_id: template_id.clone(),
                })
                .await;
            match notification_sent_or_not {
                Ok(_) => {
                    debug!(template_id = %template_id, "Template sent to notifier");
                }
                Err(error) => {
                    error!(error = ?error, "Failed to send template notification");
                }
            }

            if let Some(ref sv2_tx) = sv2_template_tx {
                let height = ipc_template.components.height;
                // Skip the initial template fetch (height=0) — height comes from TipChanged
                // and is unknown before the first block notification. The pool will receive
                // the correct template on the first TipChanged event.
                if height == 0 {
                    warn!("Skipping SV2 forward for initial template — height unknown");
                } else if let Some(coinbase) = template_transactions.first() {
                    // Each merkle branch must be exactly 32 bytes. Collecting into an
                    // Option rejects the whole path if any branch is malformed, rather
                    // than silently truncating it — a short path corrupts the merkle
                    // root and would invalidate every SV2 share.
                    let merkle_path: Option<Vec<[u8; 32]>> = ipc_template
                        .components
                        .coinbase_merkle_path
                        .iter()
                        .map(|b| <[u8; 32]>::try_from(b.as_slice()).ok())
                        .collect();
                    match merkle_path {
                        Some(merkle_path) => {
                            let coinbase_tx = bitcoin::consensus::encode::serialize(coinbase);
                            let prev_hash: [u8; 32] =
                                template_header.prev_blockhash.to_byte_array();

                            // Retain everything the SV2 share consumer needs to rebuild this
                            // template's candidate block, keyed by the same template_id the pool
                            // reports on a ValidatedShare. The coinbase is cloned because it is
                            // moved into the BraidpoolTemplate below.
                            if let Some(cache) = sv2_reconstruct_cache.as_ref() {
                                let numeric_template_id = match &template_id {
                                    TemplateId::Braidpool(id) => *id,
                                    TemplateId::Upstream(_) => 0,
                                };
                                let entry = Sv2ReconstructTemplate {
                                    coinbase_tx: coinbase_tx.clone(),
                                    transactions: template_transactions
                                        .get(1..)
                                        .unwrap_or(&[])
                                        .to_vec(),
                                    merkle_branches: ipc_template
                                        .components
                                        .coinbase_merkle_path
                                        .clone(),
                                    prev_blockhash: template_header.prev_blockhash,
                                    bits: template_header.bits,
                                    version: template_header.version.to_consensus(),
                                    job_timestamp: template_header.time,
                                };
                                let mut guard = cache.lock().await;
                                guard.insert(numeric_template_id, entry);
                                // template_id is monotonically increasing, so the smallest key is
                                // the oldest template — evict it once past the retention bound.
                                while guard.len() > SV2_RECONSTRUCT_CACHE_SIZE {
                                    let oldest = match guard.keys().min().copied() {
                                        Some(k) => k,
                                        None => break,
                                    };
                                    guard.remove(&oldest);
                                }
                            }

                            let braidpool_tmpl = braidpool_common::template::BraidpoolTemplate {
                                coinbase_tx,
                                merkle_path,
                                prev_hash,
                                nbits: template_header.bits.to_consensus(),
                                header_timestamp: template_header.time,
                                version: template_header.version.to_consensus(),
                                height,
                                template_id: match &template_id {
                                    TemplateId::Braidpool(id) => *id,
                                    TemplateId::Upstream(_) => 0,
                                },
                            };
                            // watch::Sender::send returns Err only when all receivers are dropped.
                            // Otherwise it always overwrites — slow pool skips stale templates,
                            // and a new prev_hash is never silently dropped.
                            if sv2_tx.send(Some(braidpool_tmpl)).is_err() {
                                warn!(template_id = %template_id, "SV2 watch channel closed — disabling SV2 forwarding");
                                sv2_template_tx = None;
                            }
                        }
                        None => {
                            warn!(template_id = %template_id, "Malformed coinbase merkle branch (not 32 bytes) — skipping SV2 forward");
                        }
                    }
                } else {
                    warn!(template_id = %template_id, "Template has no coinbase transaction — skipping SV2 forward");
                }
            }
        } else {
            warn!(size_bytes = 0, expected_min = 80, "IPC template too short");
        }
    }

    Ok(())
}
pub enum SwarmCommand {
    PropagateValidBead { bead_bytes: Vec<u8> },
    //Initiate IBD after waiting for connection_mapping to be populated via peer discovery
    InitiateIBD,
}
pub struct SwarmHandler {
    pub command_sender: Sender<SwarmCommand>,
    braid_arc: Arc<tokio::sync::RwLock<Braid>>,
    db_command_sender: tokio::sync::mpsc::Sender<BraidpoolDBTypes>,
    dashboard_notification_sender: Arc<DashboardEvents>,
}
impl SwarmHandler {
    pub fn new(
        braid_arc: Arc<tokio::sync::RwLock<Braid>>,
        db_command_sender: tokio::sync::mpsc::Sender<BraidpoolDBTypes>,
        dashboard_notification_sender: Arc<DashboardEvents>,
    ) -> (Self, Receiver<SwarmCommand>) {
        let (swarm_stratum_bridge_tx, swarm_stratum_bridge_rx) =
            mpsc::channel::<SwarmCommand>(1024);
        (
            Self {
                command_sender: swarm_stratum_bridge_tx,
                braid_arc: Arc::clone(&braid_arc),
                db_command_sender,
                dashboard_notification_sender,
            },
            swarm_stratum_bridge_rx,
        )
    }
    pub async fn propagate_valid_bead(
        &mut self,
        candidate_block: bitcoin::Block,
        extranonce_2_raw_value: u64,
        downstream_client_ip: &str,
        job_sent_timestamp: u32,
        downstream_payout_addr: &str,
        //TODO: Will be used as seperate entity after altering `uncommitted_metadata`
        extranonce_1_raw_value: u64,
    ) -> Result<(), StratumErrors> {
        let candidate_block_header = candidate_block.header;
        let candidate_block_transactions = candidate_block.txdata;
        let ids: Vec<Txid> = candidate_block_transactions
            .iter()
            .map(|tx| tx.compute_txid())
            .collect();
        let transaction_ids: Vec<Txid> = Vec::from(ids);
        debug!("Broadcasting bead via floodsub");
        //TODO:Currently temprorary placeholder will be replaced in upcoming PRs
        let public_key = "020202020202020202020202020202020202020202020202020202020202020202"
            .parse::<bitcoin::PublicKey>()
            .unwrap();
        let mut braid_data = self.braid_arc.write().await;
        let mut pairs: Vec<(BlockHash, bitcoin::absolute::Time)> = braid_data
            .tips
            .iter()
            .map(|&idx| {
                let tip = braid_data.beads.get(idx).unwrap();
                (
                    braid_data.compute_bead_hash(tip),
                    tip.committed_metadata.start_timestamp,
                )
            })
            .collect();
        pairs.sort_by_key(|(hash, _)| *hash);

        let mut time_hash_set = TimeVec(Vec::new());
        let mut parent_hash_set: Vec<BlockHash> = Vec::new();
        for (hash, time) in pairs {
            parent_hash_set.push(hash);
            time_hash_set.0.push(time);
        }
        debug!(tip_indices = ?braid_data.tips, tip_hashes = ?parent_hash_set,
            "Tips before extending the Braid");
        //TODO:This will be replaced via the allotted `WeakShareDifficulty` after Difficulty adjustment
        let weak_target = CompactTarget::from_unprefixed_hex("1d00ffff").unwrap();
        //Mindiff
        let min_target = CompactTarget::from_unprefixed_hex("1d00ffff").unwrap();
        //Job sent time before downstream starts mining
        let job_notification_time_val =
            bitcoin::blockdata::locktime::absolute::Time::from_consensus(job_sent_timestamp)
                .unwrap();
        let candidate_block_bead_committed_metadata = CommittedMetadata {
            comm_pub_key: public_key,
            transaction_ids: TxIdVec(transaction_ids),
            parents: parent_hash_set,
            parent_bead_timestamps: time_hash_set,
            payout_address: downstream_payout_addr.to_string(),
            start_timestamp: job_notification_time_val,
            min_target: min_target,
            weak_target: weak_target,
            miner_ip: downstream_client_ip.to_string(),
        };
        //TODO:This will be either be generated via the `Pubkey` from config parameter from `~/.braidpool`
        let hex = "3046022100839c1fbc5304de944f697c9f4b1d01d1faeba32d751c0f7acb21ac8a0f436a72022100e89bd46bb3a5a62adc679f659b7ce876d83ee297c7a5587b2011c4fcc72eab45";
        let sig = Signature {
            signature: bitcoin::secp256k1::ecdsa::Signature::from_str(hex).unwrap(),
            sighash_type: EcdsaSighashType::All,
        };
        //Current UNIX timestamp during broadcast of bead
        let current_system_time = std::time::SystemTime::now();
        let duration_since_epoch = match current_system_time.duration_since(UNIX_EPOCH) {
            Ok(duration) => duration,
            Err(error) => {
                return Err(StratumErrors::ErrorFetchingCurrentUNIXTimestamp {
                    error: error.to_string(),
                });
            }
        };

        let unix_timestamp = duration_since_epoch.as_secs().to_u32().unwrap();

        let candidate_block_bead_uncommitted_metadata = UnCommittedMetadata {
            broadcast_timestamp: bitcoin::absolute::Time::from_consensus(unix_timestamp).unwrap(),
            extra_nonce_1: extranonce_1_raw_value,
            extra_nonce_2: extranonce_2_raw_value,
            signature: sig,
        };
        let weak_share = Bead {
            committed_metadata: candidate_block_bead_committed_metadata,
            block_header: candidate_block_header,
            uncommitted_metadata: candidate_block_bead_uncommitted_metadata,
        };
        let status = braid_data.extend(&weak_share);
        match status {
            AddBeadStatus::BeadAdded { promoted_orphans } => {
                let new_tips: Vec<_> = braid_data.tips.iter().map(|&idx| idx).collect();
                let bead_hash = compute_block_hash(&weak_share.block_header, braid_data.network);
                info!(
                    hash = %bead_hash,
                    new_tips = ?new_tips,
                    "Braid extended successfully"
                );

                db::persist_added_bead(
                    &braid_data,
                    &weak_share,
                    promoted_orphans.iter(),
                    &self.db_command_sender,
                )
                .await
                .map_err(|error| {
                    error!(error = %error, hash = %bead_hash, "Failed to persist bead");
                    StratumErrors::BeadPersistenceFailed {
                        error: error.to_string(),
                    }
                })?;
                debug!(
                    hash = %bead_hash,
                    "InsertBeadsBatch sent to DB thread"
                );
                let serialized_weak_share_bytes = bitcoin::consensus::serialize(&weak_share);
                let res = self
                    .dashboard_notification_sender
                    .new_bead
                    .send(Some(weak_share.clone()));
                match res {
                    Ok(_) => {
                        debug!("Passing self mined bead to the dashboard notifier");
                    }
                    Err(error) => {
                        debug!("No dashboard subscriber for new bead notification - {error}");
                    }
                }
                //After validation of the candidate block constructed by the downstream node sending it to swarm for further propogation
                match self
                    .command_sender
                    .send(SwarmCommand::PropagateValidBead {
                        bead_bytes: serialized_weak_share_bytes,
                    })
                    .await
                {
                    Ok(_) => {
                        info!(
                            hash = %bead_hash,
                            "Bead sent to swarm"
                        );
                    }
                    Err(e) => {
                        error!(
                            hash = %bead_hash,
                            error = %e,
                            "Failed to send candidate block to swarm"
                        );
                        return Err(StratumErrors::CandidateBlockNotSent {
                            error: e.to_string(),
                        });
                    }
                };
            }
            _ => {
                warn!(status = ?status, hash = %braid_data.compute_bead_hash(&weak_share),
                    "Failed to extend Braid")
            }
        }
        Ok(())
    }
}

pub fn setup_tracing() -> Result<(), Box<dyn Error>> {
    // Create a filter that uses RUST_LOG environment variable if set,
    // otherwise falls back to reasonable defaults
    let filter = if std::env::var("RUST_LOG").is_ok() {
        // If RUST_LOG is set, use it exactly as provided
        tracing_subscriber::EnvFilter::from_default_env()
    } else {
        // If no RUST_LOG is set, use sensible defaults
        tracing_subscriber::EnvFilter::from_default_env()
            .add_directive("node=info".parse()?)
            .add_directive("libp2p=info".parse()?)
    };

    // Enable file and line number logging when RUST_LOG includes debug or trace
    let show_location = std::env::var("RUST_LOG")
        .map(|v| v.contains("debug") || v.contains("trace"))
        .unwrap_or(false);

    // Build and initialize a `tracing` subscriber with the specified filter, colors, and target/module prefixes
    // The .init() method automatically calls LogTracer::init() when the tracing-log feature is enabled,
    // which intercepts log:: calls from dependencies (like libp2p, sqlx) and forwards them to tracing
    tracing_subscriber::FmtSubscriber::builder()
        .with_env_filter(filter)
        .with_target(true) // Show the target/module (e.g., "libp2p::kad", "node::main")
        .with_thread_ids(false) // Set to true if you want thread IDs
        .with_thread_names(false) // Set to true if you want thread names
        .with_file(show_location) // Show file names when RUST_LOG=debug or RUST_LOG=trace
        .with_line_number(show_location) // Show line numbers when RUST_LOG=debug or RUST_LOG=trace
        .with_ansi(true) // Enable ANSI colors
        .compact() // Use a more compact format that works well with colors
        .init();

    Ok(())
}
