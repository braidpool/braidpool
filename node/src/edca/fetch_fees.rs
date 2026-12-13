use crate::rpc_server::{call_bitcoin_rpc_direct, BitcoinRpcConfig};
use bitcoin::consensus::encode::{deserialize_hex, serialize_hex};
use bitcoin::{Amount, Transaction, Txid};
use serde_json::{json, Value};

/// Body and fee of each of `txids` our node knows: confirmed ones through
/// `getrawtransaction` verbosity 2 (needs `-txindex`), mempool ones through
/// `getmempoolentry`.
pub async fn fetch_node_txs(config: &BitcoinRpcConfig, txids: &[Txid]) -> Vec<(Transaction, u64)> {
    let mut found = Vec::new();
    for txid in txids {
        let raw = match call_bitcoin_rpc_direct(
            config,
            "getrawtransaction",
            &json!([txid.to_string(), 2]),
        )
        .await
        {
            Ok(raw) => raw,
            Err(error) => {
                log_rpc_error("getrawtransaction", &*error);
                continue;
            }
        };
        let Some(tx) = raw["hex"]
            .as_str()
            .and_then(|hex| deserialize_hex(hex).ok())
        else {
            continue;
        };
        let fee = match btc_to_sats(&raw["fee"]) {
            Some(fee) => Some(fee),
            None => {
                match call_bitcoin_rpc_direct(config, "getmempoolentry", &json!([txid.to_string()]))
                    .await
                {
                    Ok(entry) => btc_to_sats(&entry["fees"]["base"]),
                    Err(error) => {
                        log_rpc_error("getmempoolentry", &*error);
                        None
                    }
                }
            }
        };
        if let Some(fee) = fee {
            found.push((tx, fee));
        }
    }
    found
}

/// Fee of each body our node would accept into its mempool.
pub async fn price_txs(
    config: &BitcoinRpcConfig,
    bodies: Vec<Transaction>,
) -> Vec<(Transaction, u64)> {
    let mut priced = Vec::new();
    for tx in bodies {
        // maxfeerate 0 so a high-fee transaction is still priced.
        let params = json!([[serialize_hex(&tx)], 0]);
        let result = match call_bitcoin_rpc_direct(config, "testmempoolaccept", &params).await {
            Ok(result) => result,
            Err(error) => {
                log_rpc_error("testmempoolaccept", &*error);
                continue;
            }
        };
        if let Some(fee) = accepted_fee(&result) {
            priced.push((tx, fee));
        }
    }
    priced
}

/// Logs a failed call with an additional helper .
fn log_rpc_error(method: &str, error: &dyn std::error::Error) {
    let message = error.to_string();
    if message.starts_with("Bitcoin RPC error") {
        tracing::debug!(method, error = %message, "Node could not answer a fee lookup");
    } else {
        tracing::warn!(method, error = %message, "Fee lookup could not reach our node");
    }
}

/// Fee of the single result of a `testmempoolaccept` call, if it was allowed.
fn accepted_fee(result: &Value) -> Option<u64> {
    let entry = result.get(0)?;
    if entry["allowed"].as_bool() != Some(true) {
        return None;
    }
    btc_to_sats(&entry["fees"]["base"])
}

/// Converts an RPC BTC amount to satoshis.
fn btc_to_sats(value: &Value) -> Option<u64> {
    Amount::from_btc(value.as_f64()?).ok().map(Amount::to_sat)
}
