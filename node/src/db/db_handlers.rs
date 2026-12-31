use crate::config::PoolNetwork;
use crate::{
    bead::Bead,
    db::{init_db::init_db, BeadInsertData, BraidpoolDBTypes, InsertTupleTypes},
    error::DBErrors,
    utils::compute_block_hash,
};
use bitcoin::{
    absolute::Time, block::Version as BlockVersion, ecdsa::Signature, hashes::Hash, BlockHash,
    CompactTarget, PublicKey, TxMerkleNode, Txid,
};
use serde_json::json;
use sqlx::{Pool, Row, Sqlite};
use std::path::Path;
use tokio::sync::mpsc::{Receiver, Sender};
use tracing::{debug, error, trace};
pub const DB_CHANNEL_CAPACITY: usize = 1024;
/// Maximum number of beads (including orphans) to insert in a single bulk query to limit the memory consumption
pub const BATCH_INSERT_THRESHOLD: usize = 500;
pub const FETCH_BEAD_BATCH_SIZE: u32 = 50;
/// Attempts for one batch insert before its failure is reported to the sender.
pub const DB_INSERT_RETRIES: u32 = 3;
//Bulk insertion sub-queries
const BULK_INSERT_BEADS: &str =
    "INSERT INTO bead (id, hash, nVersion, hashPrevBlock, hashMerkleRoot, nTime, 
        nBits, nNonce, payout_address, start_timestamp, comm_pub_key, min_target, 
        weak_target, miner_ip, extranonce1, extranonce2, broadcast_timestamp, signature) 
    SELECT 
        json_extract(value, '$.id'), 
        unhex(json_extract(value, '$.hash')), 
        json_extract(value, '$.nVersion'), 
        unhex(json_extract(value, '$.hashPrevBlock')), 
        unhex(json_extract(value, '$.hashMerkleRoot')), 
        json_extract(value, '$.nTime'), 
        json_extract(value, '$.nBits'), 
        json_extract(value, '$.nNonce'),
        unhex(json_extract(value, '$.payout_address')),
        json_extract(value, '$.start_timestamp'),
        unhex(json_extract(value, '$.comm_pub_key')), 
        json_extract(value, '$.min_target'), 
        json_extract(value, '$.weak_target'), 
        json_extract(value, '$.miner_ip'), 
        json_extract(value, '$.extranonce1'), 
        json_extract(value, '$.extranonce2'), 
        json_extract(value, '$.broadcast_timestamp'), 
        unhex(json_extract(value, '$.signature')) 
    FROM json_each(?);";
const BULK_INSERT_TRANSACTIONS: &str = "INSERT INTO Transactions (bead_id, idx, txid) 
    SELECT json_extract(value, '$.bead_id'), 
        json_extract(value, '$.idx'), 
        unhex(json_extract(value, '$.txid')) 
    FROM json_each(?);";

const BULK_INSERT_RELATIVES: &str = "INSERT INTO Relatives (child, parent) 
    SELECT json_extract(value, '$.child'), json_extract(value, '$.parent') 
    FROM json_each(?);";

const BULK_INSERT_PARENT_TIMESTAMPS: &str =
    "INSERT INTO ParentTimestamps (parent, child, timestamp, idx) 
    SELECT json_extract(value, '$.parent'), json_extract(value, '$.child'), 
        json_extract(value, '$.timestamp'), json_extract(value, '$.idx') 
    FROM json_each(?);";
#[derive(Debug)]
pub struct DBHandler {
    //Query receiver inherit to handler only
    receiver: Receiver<BraidpoolDBTypes>,
    //Shared across tasks for accessing DB after contention using `Mutex`
    pub db_connection_pool: Pool<Sqlite>,
    /// Network used for computing bead hashes
    pub network: PoolNetwork,
}
impl DBHandler {
    pub async fn new(
        datadir: &Path,
        network: PoolNetwork,
    ) -> Result<(Self, Sender<BraidpoolDBTypes>), DBErrors> {
        debug!("Initializing schema for persistent database");
        let db_connection_pool = match init_db(datadir).await {
            Ok(conn) => conn,
            Err(error) => {
                error!(error = ?error, "Failed to initialize database connection");
                return Err(DBErrors::ConnectionToDBNotEstablished {
                    error: error.to_string(),
                });
            }
        };
        let (db_handler_tx, db_handler_rx) = tokio::sync::mpsc::channel(DB_CHANNEL_CAPACITY);
        Ok((
            Self {
                receiver: db_handler_rx,
                db_connection_pool,
                network,
            },
            db_handler_tx,
        ))
    }

    #[cfg(test)]
    pub async fn new_in_memory(
        network: PoolNetwork,
    ) -> Result<(Self, Sender<BraidpoolDBTypes>), DBErrors> {
        use sqlx::{
            sqlite::{SqliteConnectOptions, SqlitePoolOptions},
            Executor,
        };
        use std::str::FromStr;
        const SCHEMA: &str = include_str!("schema.sql");

        let pool_options = SqliteConnectOptions::from_str("sqlite::memory:")
            .map_err(|e| DBErrors::ConnectionUrlNotParsed {
                error: e.to_string(),
                url: "sqlite::memory:".to_string(),
            })?
            .foreign_keys(true)
            .journal_mode(sqlx::sqlite::SqliteJournalMode::Wal);

        // sqlite::memory: creates a separate DB per connection; max_connections(1)
        // ensures all operations share the same in-memory database.
        let db_connection_pool = SqlitePoolOptions::new()
            .min_connections(1)
            .max_connections(1)
            .connect_with(pool_options)
            .await
            .map_err(|e| DBErrors::ConnectionToSQlitePoolFailed {
                error: e.to_string(),
            })?;

        // execute() handles multi-statement SQL; sqlx::query() would only run the first statement.
        db_connection_pool
            .execute(SCHEMA)
            .await
            .map_err(|e| DBErrors::SchemaNotInitialized {
                error: e.to_string(),
                db_path: std::path::PathBuf::from(":memory:"),
            })?;

        let (db_handler_tx, db_handler_rx) = tokio::sync::mpsc::channel(DB_CHANNEL_CAPACITY);
        Ok((
            Self {
                receiver: db_handler_rx,
                db_connection_pool,
                network,
            },
            db_handler_tx,
        ))
    }

    /// Builds the `(transactions, relatives, parent_timestamps)` JSON value tuples for a single
    /// bead.
    fn prepare_bead_tuple_values(
        data: &BeadInsertData,
    ) -> (
        Vec<serde_json::Value>,
        Vec<serde_json::Value>,
        Vec<serde_json::Value>,
    ) {
        let bead_id = data.bead_id as u64;
        let mut relatives_values = Vec::with_capacity(data.parent_refs.len());
        let mut parent_ts_values = Vec::with_capacity(data.parent_refs.len());
        for (idx, (parent_id, parent_timestamp)) in data.parent_refs.iter().enumerate() {
            relatives_values.push(json!({ "parent": *parent_id, "child": bead_id }));
            parent_ts_values.push(json!({
                "child": bead_id,
                "parent": *parent_id,
                "timestamp": *parent_timestamp,
                "idx": idx,
            }));
            debug!("Parent found with id - {:?}", parent_id);
        }
        let mut txs_values =
            Vec::with_capacity(data.bead.committed_metadata.transaction_ids.0.len());
        for (idx, tx) in data
            .bead
            .committed_metadata
            .transaction_ids
            .0
            .iter()
            .enumerate()
        {
            txs_values.push(json!({
                "txid": hex::encode(tx.to_byte_array()),
                "bead_id": bead_id,
                "idx": idx,
            }));
        }
        (txs_values, relatives_values, parent_ts_values)
    }

    /// Inserting chunks for bulk insertions
    async fn bulk_insert_chunk(
        &self,
        local_transaction: &mut sqlx::Transaction<'_, sqlx::Sqlite>,
        chunk: &[BeadInsertData],
    ) -> Result<(), DBErrors> {
        let mut all_bead_data = Vec::with_capacity(chunk.len());
        let mut all_txs_json_parts = Vec::new();
        let mut all_relatives_json_parts = Vec::new();
        let mut all_parent_ts_json_parts = Vec::new();

        for data in chunk {
            // For each chunk constructing the query placeholders
            let bead = &data.bead;
            let bead_id = data.bead_id;

            let (txs, relatives, parent_ts) = Self::prepare_bead_tuple_values(data);
            let block_hash_bytes = compute_block_hash(&bead.block_header, self.network)
                .to_byte_array()
                .to_vec();
            all_bead_data.push(json!({
                "id": bead_id as i64,
                "hash": hex::encode(block_hash_bytes),
                "nVersion": bead.block_header.version.to_consensus() as u32,
                "hashPrevBlock": hex::encode(bead.block_header.prev_blockhash.to_byte_array()),
                "hashMerkleRoot": hex::encode(bead.block_header.merkle_root.to_byte_array()),
                "nTime": bead.block_header.time,
                "nBits": bead.block_header.bits.to_consensus(),
                "nNonce": bead.block_header.nonce,
                "payout_address": hex::encode(bead.committed_metadata.payout_address.as_bytes()),
                "start_timestamp": bead.committed_metadata.start_timestamp.to_consensus_u32(),
                "comm_pub_key": hex::encode(bead.committed_metadata.comm_pub_key.to_bytes()),
                "min_target": bead.committed_metadata.min_target.to_consensus(),
                "weak_target": bead.committed_metadata.weak_target.to_consensus(),
                "miner_ip": bead.committed_metadata.miner_ip.clone(),
                "extranonce1": hex::encode(bead.uncommitted_metadata.extra_nonce_1.to_be_bytes()),
                "extranonce2": hex::encode(bead.uncommitted_metadata.extra_nonce_2.to_be_bytes()),
                "broadcast_timestamp": bead.uncommitted_metadata.broadcast_timestamp.to_consensus_u32(),
                "signature": hex::encode(bead.uncommitted_metadata.signature.to_vec()),
            }));
            all_txs_json_parts.extend(txs);
            all_relatives_json_parts.extend(relatives);
            all_parent_ts_json_parts.extend(parent_ts);
        }

        let beads_json = serde_json::to_string(&all_bead_data).map_err(|e| {
            DBErrors::TupleAttributeParsingError {
                error: e.to_string(),
                attribute: "bulk_beads".to_string(),
            }
        })?;
        let txs_json = serde_json::to_string(&all_txs_json_parts).map_err(|e| {
            DBErrors::TupleAttributeParsingError {
                error: e.to_string(),
                attribute: "bulk_transactions".to_string(),
            }
        })?;
        let relatives_json = serde_json::to_string(&all_relatives_json_parts).map_err(|e| {
            DBErrors::TupleAttributeParsingError {
                error: e.to_string(),
                attribute: "bulk_relatives".to_string(),
            }
        })?;
        let parent_ts_json = serde_json::to_string(&all_parent_ts_json_parts).map_err(|e| {
            DBErrors::TupleAttributeParsingError {
                error: e.to_string(),
                attribute: "bulk_parent_timestamps".to_string(),
            }
        })?;

        // Execute each bulk insert separately within the same transaction
        sqlx::query(BULK_INSERT_BEADS)
            .bind(&beads_json)
            .execute(&mut **local_transaction)
            .await
            .map_err(|e| {
                error!(error = ?e, "Bulk insert beads failed");
                DBErrors::InsertionTransactionNotCommitted {
                    error: e.to_string(),
                    query_name: "Bulk insert beads".to_string(),
                }
            })?;

        sqlx::query(BULK_INSERT_TRANSACTIONS)
            .bind(&txs_json)
            .execute(&mut **local_transaction)
            .await
            .map_err(|e| {
                error!(error = ?e, "Bulk insert transactions failed");
                DBErrors::InsertionTransactionNotCommitted {
                    error: e.to_string(),
                    query_name: "Bulk insert transactions".to_string(),
                }
            })?;

        sqlx::query(BULK_INSERT_RELATIVES)
            .bind(&relatives_json)
            .execute(&mut **local_transaction)
            .await
            .map_err(|e| {
                error!(error = ?e, "Bulk insert relatives failed");
                DBErrors::InsertionTransactionNotCommitted {
                    error: e.to_string(),
                    query_name: "Bulk insert relatives".to_string(),
                }
            })?;

        sqlx::query(BULK_INSERT_PARENT_TIMESTAMPS)
            .bind(&parent_ts_json)
            .execute(&mut **local_transaction)
            .await
            .map_err(|e| {
                error!(error = ?e, "Bulk insert parent timestamps failed");
                DBErrors::InsertionTransactionNotCommitted {
                    error: e.to_string(),
                    query_name: "Bulk insert parent timestamps".to_string(),
                }
            })?;

        Ok(())
    }

    /// Inserts a batch of beads, batches that are larger than BATCH_INSERT_THRESHOLD are split into bulk chunks of that size .
    async fn insert_beads_batch(
        &self,
        beads: Vec<BeadInsertData>,
        orphans: Vec<BeadInsertData>,
    ) -> Result<(), DBErrors> {
        let total_count = beads.len() + orphans.len();
        // Dividing into number of chunks
        let chunk_count = total_count.div_ceil(BATCH_INSERT_THRESHOLD).max(1);

        debug!(
            bead_count = beads.len(),
            orphan_count = orphans.len(),
            total = total_count,
            chunk_size = BATCH_INSERT_THRESHOLD,
            chunk_count = chunk_count,
            "Batch insertion query received"
        );

        let mut local_transaction = match self.db_connection_pool.begin().await {
            Ok(local_transaction) => local_transaction,
            Err(err) => {
                error!("Failed to begin DB batch transaction: {}", err);
                return Err(DBErrors::ConnectionToSQlitePoolFailed {
                    error: err.to_string(),
                });
            }
        };

        let all_beads: Vec<BeadInsertData> = beads.into_iter().chain(orphans).collect();
        let mut inserted_count = 0u32;
        // Iterating through each chunk and inserting the corrsponding chunk
        for chunk in all_beads.chunks(BATCH_INSERT_THRESHOLD) {
            if let Err(e) = self.bulk_insert_chunk(&mut local_transaction, chunk).await {
                error!(
                    error = ?e,
                    chunk_size = chunk.len(),
                    inserted_count = inserted_count,
                    "Bulk insert chunk failed, rolling back"
                );
                if let Err(rollback_err) = local_transaction.rollback().await {
                    error!(
                        error = ?rollback_err,
                        "Failed to roll back batch transaction after chunk insert failure"
                    );
                }
                return Err(e);
            }
            inserted_count += chunk.len() as u32;
        }

        match local_transaction.commit().await {
            Ok(_) => {
                debug!(
                    bead_count = inserted_count,
                    chunk_count = chunk_count,
                    "Batch transaction committed successfully"
                );
            }
            Err(error) => {
                error!(error = ?error, "Failed to commit batch transaction");
                return Err(DBErrors::InsertionTransactionNotCommitted {
                    error: error.to_string(),
                    query_name: "Batch insert transaction".to_string(),
                });
            }
        };

        Ok(())
    }
    /// [`Self::insert_beads_batch`] with a bounded retry. Each attempt is one
    /// transaction that rolls back on failure.
    async fn insert_beads_batch_retrying(
        &self,
        beads: Vec<BeadInsertData>,
        orphans: Vec<BeadInsertData>,
    ) -> Result<(), DBErrors> {
        let mut attempt = 0;
        loop {
            match self
                .insert_beads_batch(beads.clone(), orphans.clone())
                .await
            {
                Ok(()) => return Ok(()),
                Err(error) if attempt + 1 >= DB_INSERT_RETRIES => return Err(error),
                Err(error) => {
                    let backoff = std::time::Duration::from_millis(100 << attempt);
                    error!(error = ?error, attempt, ?backoff, "Batch insert failed, retrying");
                    tokio::time::sleep(backoff).await;
                    attempt += 1;
                }
            }
        }
    }

    //Individual insertion operations
    pub async fn insert_query_handler(&mut self) {
        debug!("Query handler task started");
        while let Some(query_request) = self.receiver.recv().await {
            match query_request {
                BraidpoolDBTypes::InsertTupleTypes {
                    query:
                        InsertTupleTypes::InsertBeadsBatch {
                            beads,
                            removed_orphans,
                            ack,
                        },
                } => {
                    debug!(
                        bead_count = beads.len(),
                        orphan_count = removed_orphans.len(),
                        "Received batch insert request"
                    );
                    let result = self
                        .insert_beads_batch_retrying(beads, removed_orphans)
                        .await;
                    match &result {
                        Ok(_) => debug!("Batch insertion completed successfully"),
                        Err(error) => error!(error = ?error, "Failed to insert beads in batch"),
                    }
                    if let Some(ack) = ack {
                        let _ = ack.send(result);
                    }
                }
            }
        }
    }
}
//Fetching beads in batch
pub async fn fetch_beads_in_batch(
    db_pool: &Pool<Sqlite>,
    batch_size: u32,
) -> Result<Vec<Bead>, DBErrors> {
    // Fetching total number of beads
    let total_rows: i64 = sqlx::query("SELECT COUNT(*) AS row_cnt FROM Bead")
        .fetch_one(db_pool)
        .await
        .map_err(|e| DBErrors::TupleNotFetched {
            error: e.to_string(),
        })?
        .get("row_cnt");

    debug!(
        total_beads = total_rows,
        "Number of beads present locally in persistent DB"
    );
    if total_rows == 0 {
        return Ok(vec![]);
    }

    let batch_size = batch_size.max(1) as i64;
    let mut all_beads: Vec<Bead> = Vec::new();
    // Bead ids are 0-indexed, so the cursor starts below the smallest possible.
    let mut last_id: i64 = -1;

    loop {
        let bead_rows = sqlx::query(
            "SELECT
                b.nVersion            AS nVersion,
                b.nBits               AS nBits,
                b.nTime               AS nTime,
                b.nNonce              AS nNonce,
                b.hashPrevBlock       AS hashPrevBlock,
                b.hashMerkleRoot      AS hashMerkleRoot,
                b.payout_address      AS payout_address,
                b.comm_pub_key        AS comm_pub_key,
                b.min_target          AS min_target,
                b.weak_target         AS weak_target,
                b.miner_ip            AS miner_ip,
                b.start_timestamp     AS start_timestamp,
                b.broadcast_timestamp AS broadcast_timestamp,
                b.extranonce1         AS extranonce1,
                b.extranonce2         AS extranonce2,
                b.signature           AS signature,
                b.id                  AS bead_id
            FROM Bead b
            WHERE b.id > ?
            ORDER BY b.id
            LIMIT ?",
        )
        .bind(last_id)
        .bind(batch_size)
        .fetch_all(db_pool)
        .await
        .map_err(|e| DBErrors::TupleNotFetched {
            error: e.to_string(),
        })?;

        if bead_rows.is_empty() {
            break;
        }

        let mut batch: Vec<Bead> = Vec::with_capacity(bead_rows.len());
        let mut ids: Vec<i64> = Vec::with_capacity(bead_rows.len());

        for row in &bead_rows {
            let bead_id: i64 = row.get("bead_id");
            let bead = build_bead_from_row(row)?;
            batch.push(bead);
            ids.push(bead_id);
            last_id = last_id.max(bead_id);
        }

        let placeholders = ids.iter().map(|_| "?").collect::<Vec<_>>().join(",");

        // Transactions for every bead in the batch.
        let tx_sql = format!(
            "SELECT bead_id, txid FROM Transactions \
             WHERE bead_id IN ({placeholders}) ORDER BY bead_id, idx"
        );
        let mut tx_query = sqlx::query(&tx_sql);
        for id in &ids {
            tx_query = tx_query.bind(id);
        }
        let tx_rows = tx_query
            .fetch_all(db_pool)
            .await
            .map_err(|e| DBErrors::TupleNotFetched {
                error: e.to_string(),
            })?;
        for row in tx_rows {
            let bead_id: i64 = row.get("bead_id");
            let idx = ids
                .binary_search(&bead_id)
                .map_err(|_| DBErrors::TupleNotFetched {
                    error: format!("Transaction references unknown bead_id {bead_id}"),
                })?;
            let tx_bytes: Vec<u8> = row.get("txid");
            let arr: [u8; 32] =
                tx_bytes
                    .try_into()
                    .map_err(|_| DBErrors::TupleAttributeParsingError {
                        error: "Invalid txid length".into(),
                        attribute: "txid".into(),
                    })?;
            batch[idx]
                .committed_metadata
                .transaction_ids
                .0
                .push(Txid::from_byte_array(arr));
        }

        let pt_sql = format!(
            "SELECT pt.child AS child, pt.timestamp AS timestamp, pb.hash AS parent_hash
             FROM ParentTimestamps pt
             JOIN Bead pb ON pb.id = pt.parent
             WHERE pt.child IN ({placeholders})
             ORDER BY pt.child, pt.idx"
        );
        let mut pt_query = sqlx::query(&pt_sql);
        for id in &ids {
            pt_query = pt_query.bind(id);
        }
        let pt_rows = pt_query
            .fetch_all(db_pool)
            .await
            .map_err(|e| DBErrors::TupleNotFetched {
                error: e.to_string(),
            })?;
        for row in pt_rows {
            let child_id: i64 = row.get("child");
            let idx = ids
                .binary_search(&child_id)
                .map_err(|_| DBErrors::TupleNotFetched {
                    error: format!("ParentTimestamp references unknown child bead_id {child_id}"),
                })?;
            let parent_hash: Vec<u8> = row.get("parent_hash");
            let arr: [u8; 32] =
                parent_hash
                    .try_into()
                    .map_err(|_| DBErrors::TupleAttributeParsingError {
                        error: "Invalid parent hash length".into(),
                        attribute: "parent_hash".into(),
                    })?;
            let ts: i64 = row.get("timestamp");
            let parent_ts = Time::from_consensus(ts as u32).map_err(|e| {
                DBErrors::TupleAttributeParsingError {
                    error: format!("Invalid parent timestamp value {}: {}", ts, e),
                    attribute: "parent_bead_timestamps".into(),
                }
            })?;
            let bead = &mut batch[idx];
            bead.committed_metadata
                .parents
                .push(BlockHash::from_byte_array(arr));
            bead.committed_metadata
                .parent_bead_timestamps
                .0
                .push(parent_ts);
        }

        // Rows arrive ordered by parent row id (insertion order). Restore the
        // canonical layout producers emit: parents ascending by hash, each kept
        // paired with its own timestamp.
        for bead in &mut batch {
            let metadata = &mut bead.committed_metadata;
            let mut pairs: Vec<(BlockHash, Time)> = metadata
                .parents
                .drain(..)
                .zip(metadata.parent_bead_timestamps.0.drain(..))
                .collect();
            pairs.sort_by_key(|(hash, _)| *hash);
            for (hash, time) in pairs {
                metadata.parents.push(hash);
                metadata.parent_bead_timestamps.0.push(time);
            }
        }

        let batch_len = batch.len() as i64;
        all_beads.extend(batch);

        // A short page means that we have reached the end of the table.
        if batch_len < batch_size {
            break;
        }
    }

    Ok(all_beads)
}

/// Reconstructs a [`Bead`] from a single `Bead` table row.
fn build_bead_from_row(row: &sqlx::sqlite::SqliteRow) -> Result<Bead, DBErrors> {
    let mut bead = Bead::default();
    bead.block_header.version = BlockVersion::from_consensus(row.get::<u32, _>("nVersion") as i32);
    bead.block_header.bits = CompactTarget::from_consensus(row.get::<u32, _>("nBits"));
    bead.block_header.time = row.get::<u32, _>("nTime");
    bead.block_header.nonce = row.get::<u32, _>("nNonce");

    let prev_bytes: Vec<u8> = row.get("hashPrevBlock");
    bead.block_header.prev_blockhash =
        BlockHash::from_byte_array(prev_bytes.try_into().map_err(|_| {
            DBErrors::TupleAttributeParsingError {
                error: "Invalid prev block hash length".into(),
                attribute: "hashPrevBlock".into(),
            }
        })?);

    let merkle_bytes: Vec<u8> = row.get("hashMerkleRoot");
    bead.block_header.merkle_root =
        TxMerkleNode::from_byte_array(merkle_bytes.try_into().map_err(|_| {
            DBErrors::TupleAttributeParsingError {
                error: "Invalid merkle root length".into(),
                attribute: "hashMerkleRoot".into(),
            }
        })?);

    bead.committed_metadata.payout_address =
        String::from_utf8(row.get::<Vec<u8>, _>("payout_address")).map_err(|_| {
            DBErrors::TupleAttributeParsingError {
                error: "Invalid payout_address UTF-8".into(),
                attribute: "payout_address".into(),
            }
        })?;

    bead.committed_metadata.comm_pub_key =
        PublicKey::from_slice(&row.get::<Vec<u8>, _>("comm_pub_key")).map_err(|e| {
            DBErrors::TupleAttributeParsingError {
                error: format!("Invalid comm_pub_key: {}", e),
                attribute: "comm_pub_key".into(),
            }
        })?;

    bead.committed_metadata.min_target =
        CompactTarget::from_consensus(row.get::<u32, _>("min_target"));
    bead.committed_metadata.weak_target =
        CompactTarget::from_consensus(row.get::<u32, _>("weak_target"));
    bead.committed_metadata.miner_ip = row.get("miner_ip");

    let start_ts = row.get::<u32, _>("start_timestamp");
    bead.committed_metadata.start_timestamp =
        Time::from_consensus(start_ts).map_err(|e| DBErrors::TupleAttributeParsingError {
            error: format!("Invalid start_timestamp value {}: {}", start_ts, e),
            attribute: "start_timestamp".into(),
        })?;

    let broadcast_ts = row.get::<u32, _>("broadcast_timestamp");
    bead.uncommitted_metadata.broadcast_timestamp =
        Time::from_consensus(broadcast_ts).map_err(|e| DBErrors::TupleAttributeParsingError {
            error: format!("Invalid broadcast_timestamp value {}: {}", broadcast_ts, e),
            attribute: "broadcast_timestamp".into(),
        })?;

    bead.uncommitted_metadata.extra_nonce_1 =
        u64::from_str_radix(&row.get::<String, _>("extranonce1"), 16).map_err(|e| {
            DBErrors::TupleAttributeParsingError {
                error: e.to_string(),
                attribute: "extranonce1".into(),
            }
        })?;
    bead.uncommitted_metadata.extra_nonce_2 =
        u64::from_str_radix(&row.get::<String, _>("extranonce2"), 16).map_err(|e| {
            DBErrors::TupleAttributeParsingError {
                error: e.to_string(),
                attribute: "extranonce2".into(),
            }
        })?;

    bead.uncommitted_metadata.signature =
        Signature::from_slice(&row.get::<Vec<u8>, _>("signature")).map_err(|e| {
            DBErrors::TupleAttributeParsingError {
                error: format!("Invalid signature: {}", e),
                attribute: "signature".into(),
            }
        })?;

    Ok(bead)
}
//Fetching single bead
pub async fn fetch_bead_by_bead_hash(
    db_connection_arc: &Pool<Sqlite>,
    bead_hash: BlockHash,
) -> Result<Option<Bead>, DBErrors> {
    let mut fetched_bead: Bead = Bead::default();
    let mut bead_id = 0;
    match sqlx::query("SELECT * FROM bead WHERE hash = ?")
        .bind(bead_hash.to_byte_array().to_vec())
        .map(|row: sqlx::sqlite::SqliteRow| {
            let id = row.get::<i32, _>("id");
            let version = BlockVersion::from_consensus(row.get::<u32, _>("nVersion") as i32);
            let prev_block_hash = match row.get::<Vec<u8>, _>("hashPrevBlock").try_into() {
                Ok(arr) => BlockHash::from_byte_array(arr),
                Err(_) => {
                    return Err(DBErrors::TupleAttributeParsingError {
                        error: "Invalid hash length".to_string(),
                        attribute: "PrevBlockHashhash".to_string(),
                    });
                }
            };
            let merkle_hash = match row.get::<Vec<u8>, _>("hashMerkleRoot").try_into() {
                Ok(arr) => TxMerkleNode::from_byte_array(arr),
                Err(_) => {
                    return Err(DBErrors::TupleAttributeParsingError {
                        error: "Invalid hash length".to_string(),
                        attribute: "Merkle root".to_string(),
                    });
                }
            };
            let ntime = row.get::<u32, _>("nTime");
            let nbits = CompactTarget::from_consensus(row.get::<u32, _>("nBits"));
            let nonce = row.get::<u32, _>("nNonce");
            let payout_address_bytes = row.get::<Vec<u8>, _>("payout_address");
            let payout_address = std::str::from_utf8(&payout_address_bytes)
                .map_err(|_| DBErrors::TupleAttributeParsingError {
                    error: "Invalid UTF-8 in payout_address".to_string(),
                    attribute: "payout_address".to_string(),
                })?
                .to_string();
            let start_ts_val = row.get::<u32, _>("start_timestamp");
            let start_timestamp = Time::from_consensus(start_ts_val).map_err(|e| {
                DBErrors::TupleAttributeParsingError {
                    error: format!("Invalid timestamp value {}: {}", start_ts_val, e),
                    attribute: "start_timestamp".to_string(),
                }
            })?;
            let pub_key =
                PublicKey::from_slice(&row.get::<Vec<u8>, _>("comm_pub_key")).map_err(|e| {
                    DBErrors::TupleAttributeParsingError {
                        error: format!("Invalid public key: {}", e),
                        attribute: "comm_pub_key".to_string(),
                    }
                })?;
            let min_target = CompactTarget::from_consensus(row.get::<u32, _>("min_target"));
            let weak_target = CompactTarget::from_consensus(row.get::<u32, _>("weak_target"));
            let miner_ip = row.get::<String, _>("miner_ip");
            let extranonce_1 = u64::from_str_radix(&row.get::<String, _>("extranonce1"), 16)
                .map_err(|e| DBErrors::TupleAttributeParsingError {
                    error: e.to_string(),
                    attribute: "extranonce1".to_string(),
                })?;
            let extranonce_2 = u64::from_str_radix(&row.get::<String, _>("extranonce2"), 16)
                .map_err(|e| DBErrors::TupleAttributeParsingError {
                    error: e.to_string(),
                    attribute: "extranonce2".to_string(),
                })?;
            let broadcast_timestamp =
                Time::from_consensus(row.get::<u32, _>("broadcast_timestamp")).map_err(|e| {
                    DBErrors::TupleAttributeParsingError {
                        error: e.to_string(),
                        attribute: "broadcast_timestamp".to_string(),
                    }
                })?;
            let signature =
                Signature::from_slice(&row.get::<Vec<u8>, _>("signature")).map_err(|e| {
                    DBErrors::TupleAttributeParsingError {
                        error: e.to_string(),
                        attribute: "signature".to_string(),
                    }
                })?;
            bead_id = id;
            fetched_bead.block_header.version = version;
            fetched_bead.block_header.bits = nbits;
            fetched_bead.block_header.time = ntime;
            fetched_bead.committed_metadata.payout_address = payout_address;
            fetched_bead.block_header.prev_blockhash = prev_block_hash;
            fetched_bead.block_header.nonce = nonce;
            fetched_bead.block_header.merkle_root = merkle_hash;
            fetched_bead.committed_metadata.comm_pub_key = pub_key;
            fetched_bead.committed_metadata.miner_ip = miner_ip;
            fetched_bead.committed_metadata.min_target = min_target;
            fetched_bead.committed_metadata.start_timestamp = start_timestamp;
            fetched_bead.committed_metadata.weak_target = weak_target;
            fetched_bead.uncommitted_metadata.broadcast_timestamp = broadcast_timestamp;
            fetched_bead.uncommitted_metadata.extra_nonce_1 = extranonce_1;
            fetched_bead.uncommitted_metadata.extra_nonce_2 = extranonce_2;
            fetched_bead.uncommitted_metadata.signature = signature;
            Ok(())
        })
        .fetch_optional(&*db_connection_arc)
        .await
    {
        Ok(_rows) => {
            if _rows.is_none() == false {
                trace!(bead_hash = %bead_hash, "Bead fetched successfully");
            } else {
                trace!(bead_hash = %bead_hash, "No such bead exists");
            }
        }
        Err(error) => {
            return Err(DBErrors::TupleNotFetched {
                error: error.to_string(),
            });
        }
    };
    let rows = match sqlx::query(
        "SELECT txid as txid, bead_id FROM Transactions WHERE bead_id = ? ORDER BY idx",
    )
    .bind(bead_id)
    .fetch_all(&*db_connection_arc)
    .await
    {
        Ok(rows) => rows,
        Err(error) => {
            return Err(DBErrors::TupleNotFetched {
                error: error.to_string(),
            });
        }
    };
    //Fetching parent timestamps from DB
    let parent_timestamp_rows = match sqlx::query(
        "SELECT parent, child, timestamp FROM ParentTimestamps WHERE child = ? ORDER BY idx",
    )
    .bind(bead_id)
    .fetch_all(&*db_connection_arc)
    .await
    {
        Ok(rows) => rows,
        Err(error) => {
            return Err(DBErrors::TupleNotFetched {
                error: error.to_string(),
            });
        }
    };

    let mut parent_pairs_single: Vec<(BlockHash, Time)> = Vec::new();
    for parent_beads in parent_timestamp_rows {
        let parent_timestamp = parent_beads.get::<u32, _>("timestamp");
        let parent_bead_id = parent_beads.get::<i64, _>("parent");
        //Fetching parent_bead from DB
        let parent_bead_hash_raw_bytes = match sqlx::query("SELECT  hash FROM Bead WHERE id = ?")
            .bind(parent_bead_id)
            .fetch_one(&*db_connection_arc)
            .await
        {
            Ok(bead_tuple) => bead_tuple.get::<Vec<u8>, _>("hash"),
            Err(error) => {
                return Err(DBErrors::TupleNotFetched {
                    error: error.to_string(),
                });
            }
        };
        let parent_blockhash = match parent_bead_hash_raw_bytes.try_into() {
            Ok(arr) => BlockHash::from_byte_array(arr),
            Err(_) => {
                return Err(DBErrors::TupleAttributeParsingError {
                    error: "An error occurred while converting fetched bytes from DB to block hash"
                        .to_string(),
                    attribute: "Parent block hash bytes".to_string(),
                });
            }
        };
        parent_pairs_single.push((
            parent_blockhash,
            Time::from_consensus(parent_timestamp).map_err(|e| {
                DBErrors::TupleAttributeParsingError {
                    error: format!("Invalid timestamp {}: {}", parent_timestamp, e),
                    attribute: "parent_timestamp".into(),
                }
            })?,
        ));
    }

    for (hash, time) in parent_pairs_single {
        fetched_bead.committed_metadata.parents.push(hash);
        fetched_bead
            .committed_metadata
            .parent_bead_timestamps
            .0
            .push(time);
    }

    for tx_row in rows {
        let _txid = tx_row.get::<Vec<u8>, _>("txid");
        let raw_tx_id = match _txid.clone().try_into() {
            Ok(arr) => Txid::from_byte_array(arr),
            Err(_) => {
                return Err(DBErrors::TupleAttributeParsingError {
                    error: "Invalid hash length".to_string(),
                    attribute: "Txid".to_string(),
                });
            }
        };
        fetched_bead
            .committed_metadata
            .transaction_ids
            .0
            .push(raw_tx_id);
    }

    Ok(Some(fetched_bead))
}
#[cfg(test)]
#[allow(unused)]
pub mod test {
    use super::*;
    use crate::{
        braid,
        utils::test_utils::test_utility_functions::{
            emit_bead, loading_braid_from_file, BRAIDTESTDIRECTORY,
        },
    };
    use serde_json::json;
    use std::collections::{HashMap, HashSet};
    use std::path::Path;
    /// Beads reloaded at startup must come back in the canonical layout producers
    /// emit: parents ascending by hash, each paired with its own timestamp. Row ids
    /// follow insertion order, so the parent with the higher hash is inserted first.
    #[tokio::test]
    async fn test_fetch_beads_in_batch_returns_canonical_parent_order() {
        use crate::utils::create_test_bead;
        use bitcoin::absolute::Time;

        let network = PoolNetwork::Cpunet;
        let genesis = create_test_bead(1, None);
        let genesis_hash = compute_block_hash(&genesis.block_header, network);
        let mut first = create_test_bead(2, Some(genesis_hash));
        let mut second = create_test_bead(3, Some(genesis_hash));
        first.committed_metadata.start_timestamp = Time::from_consensus(1_700_000_100).unwrap();
        second.committed_metadata.start_timestamp = Time::from_consensus(1_700_000_200).unwrap();
        let (low, high) = if compute_block_hash(&first.block_header, network)
            < compute_block_hash(&second.block_header, network)
        {
            (first, second)
        } else {
            (second, first)
        };
        let low_hash = compute_block_hash(&low.block_header, network);
        let high_hash = compute_block_hash(&high.block_header, network);

        let mut child = create_test_bead(4, Some(low_hash));
        child.committed_metadata.parents = vec![low_hash, high_hash];
        child.committed_metadata.parent_bead_timestamps.0 = vec![
            low.committed_metadata.start_timestamp,
            high.committed_metadata.start_timestamp,
        ];
        let child_hash = compute_block_hash(&child.block_header, network);

        let mut braid = braid::Braid::new(vec![genesis], network);
        for bead in [&high, &low, &child] {
            assert!(matches!(
                braid.extend(bead),
                braid::AddBeadStatus::BeadAdded { .. }
            ));
        }

        let (handler, _db_tx) = DBHandler::new_in_memory(network).await.unwrap();
        let rows = BeadInsertData::resolve_many(&braid, braid.beads.iter()).unwrap();
        handler.insert_beads_batch(rows, Vec::new()).await.unwrap();

        let reloaded = fetch_beads_in_batch(&handler.db_connection_pool, 100)
            .await
            .unwrap();
        let reloaded_child = reloaded
            .iter()
            .find(|bead| compute_block_hash(&bead.block_header, network) == child_hash)
            .expect("child bead reloaded");
        assert_eq!(
            reloaded_child.committed_metadata.parents, child.committed_metadata.parents,
            "parents must be ascending by hash after reload"
        );
        assert_eq!(
            reloaded_child.committed_metadata.parent_bead_timestamps,
            child.committed_metadata.parent_bead_timestamps,
            "each timestamp must stay paired with its parent after reload"
        );
    }

    #[tokio::test]
    async fn test_batch_insertion_beads() {
        let (handler, _db_tx) = DBHandler::new_in_memory(PoolNetwork::Cpunet).await.unwrap();
        let test_pool = handler.db_connection_pool.clone();
        let ancestors = std::env::current_dir().unwrap();
        let ancestors_directory: Vec<&Path> = ancestors.ancestors().collect();
        let parent_directory = ancestors_directory[1];
        let test_absolute_path = parent_directory.join(BRAIDTESTDIRECTORY);
        let file_path = test_absolute_path.join("random2.json");
        let (current_file_braid, _file_braid) =
            loading_braid_from_file(file_path.to_str().unwrap());

        let mut bead_insert_data =
            BeadInsertData::resolve_many(&current_file_braid, current_file_braid.beads.iter())
                .expect("resolve_many failed: a bead or parent was missing from the braid index");
        assert_eq!(
            bead_insert_data.len(),
            current_file_braid.beads.len(),
            "resolve_many dropped beads"
        );
        // Splitting a dummy orphan bead from all the beads in the existing braid test file
        // for testing the orphan insertions as well .
        let split_at = bead_insert_data.len().saturating_sub(1);
        let orphans = bead_insert_data.split_off(split_at);
        let beads = bead_insert_data;

        // Use in-memory DBHandler to drive the batched-insert production code path.
        handler
            .insert_beads_batch(beads, orphans)
            .await
            .expect("Batch insertion via production path failed");

        // Expected row counts derived directly from the braid.
        let expected_beads = current_file_braid.beads.len();
        let expected_txs: usize = current_file_braid
            .beads
            .iter()
            .map(|b| b.committed_metadata.transaction_ids.0.len())
            .sum();
        // Relatives and ParentTimestamps are both produced from `resolve_parents`,
        // so they share the same expected cardinality.
        let expected_relatives: usize = current_file_braid
            .beads
            .iter()
            .map(|b| current_file_braid.resolve_parents(b).unwrap().len())
            .sum();

        let bead_count: i64 = sqlx::query_scalar("SELECT COUNT(*) FROM bead")
            .fetch_one(&test_pool)
            .await
            .unwrap();
        assert_eq!(bead_count as usize, expected_beads, "Bead count mismatch");

        let tx_count: i64 = sqlx::query_scalar("SELECT COUNT(*) FROM Transactions")
            .fetch_one(&test_pool)
            .await
            .unwrap();
        assert_eq!(
            tx_count as usize, expected_txs,
            "Transactions count mismatch"
        );

        let relatives_count: i64 = sqlx::query_scalar("SELECT COUNT(*) FROM Relatives")
            .fetch_one(&test_pool)
            .await
            .unwrap();
        assert_eq!(
            relatives_count as usize, expected_relatives,
            "Relatives count mismatch"
        );

        let parent_ts_count: i64 = sqlx::query_scalar("SELECT COUNT(*) FROM ParentTimestamps")
            .fetch_one(&test_pool)
            .await
            .unwrap();
        assert_eq!(
            parent_ts_count as usize, expected_relatives,
            "ParentTimestamps count mismatch"
        );

        // Beads were inserted under the `cpunet` network, so their stored `hash` column is
        // network-scoped. Lookups and assertions must use the same network-scoped hash.
        let network = PoolNetwork::Cpunet;
        for bead in current_file_braid.beads.iter() {
            let bead_hash = compute_block_hash(&bead.block_header, network);
            let fetched = fetch_bead_by_bead_hash(&test_pool, bead_hash)
                .await
                .unwrap()
                .unwrap_or_else(|| panic!("Bead not found: {}", bead_hash));

            assert_eq!(
                compute_block_hash(&fetched.block_header, network).to_string(),
                bead_hash.to_string()
            );

            assert_eq!(
                fetched.committed_metadata.parents.len(),
                bead.committed_metadata.parents.len(),
                "Parent count mismatch for bead {}",
                bead_hash
            );
            assert_eq!(
                fetched.committed_metadata.parents, bead.committed_metadata.parents,
                "Parent ordering mismatch for bead {}",
                bead_hash
            );
            let expected_timestamps: Vec<Time> = bead
                .committed_metadata
                .parents
                .iter()
                .map(|p_hash| {
                    let parent_idx = current_file_braid.bead_index_mapping[p_hash];
                    current_file_braid.beads[parent_idx]
                        .committed_metadata
                        .start_timestamp
                })
                .collect();
            assert_eq!(
                fetched.committed_metadata.parent_bead_timestamps.0, expected_timestamps,
                "Parent timestamps ordering mismatch for bead {}",
                bead_hash
            );
            assert_eq!(
                fetched.committed_metadata.transaction_ids, bead.committed_metadata.transaction_ids,
                "Transaction IDs ordering mismatch for bead {}",
                bead_hash
            );
        }

        // Batch retrieval check: Ensure batch queries also preserve the exact
        // deterministic ordering for all beads.
        let batch_fetched = fetch_beads_in_batch(&test_pool, 10)
            .await
            .expect("fetch_beads_in_batch failed");
        assert_eq!(batch_fetched.len(), expected_beads);
        for (fetched, bead) in batch_fetched.iter().zip(current_file_braid.beads.iter()) {
            let expected_timestamps: Vec<Time> = bead
                .committed_metadata
                .parents
                .iter()
                .map(|p_hash| {
                    let parent_idx = current_file_braid.bead_index_mapping[p_hash];
                    current_file_braid.beads[parent_idx]
                        .committed_metadata
                        .start_timestamp
                })
                .collect();
            assert_eq!(
                fetched.committed_metadata.parents, bead.committed_metadata.parents,
                "Batch fetch parent ordering mismatch"
            );
            assert_eq!(
                fetched.committed_metadata.parent_bead_timestamps.0, expected_timestamps,
                "Batch fetch parent timestamps ordering mismatch"
            );
            assert_eq!(
                fetched.committed_metadata.transaction_ids, bead.committed_metadata.transaction_ids,
                "Batch fetch transaction IDs ordering mismatch"
            );
        }
    }

    #[tokio::test]
    async fn test_deterministic_ordering_lifecycle() {
        let (handler, _db_tx) = DBHandler::new_in_memory(PoolNetwork::Cpunet).await.unwrap();
        let test_pool = handler.db_connection_pool.clone();
        let network = PoolNetwork::Cpunet;

        // 1. Insert parent dummy beads first so they exist in Bead table.
        let parent1 = crate::utils::create_test_bead(101, None);
        let parent2 = crate::utils::create_test_bead(102, None);
        let parent3 = crate::utils::create_test_bead(103, None);
        let h1 = compute_block_hash(&parent1.block_header, network);
        let h2 = compute_block_hash(&parent2.block_header, network);
        let h3 = compute_block_hash(&parent3.block_header, network);

        let parent_beads = [parent1, parent2, parent3];
        let parent_insert_data = parent_beads
            .iter()
            .enumerate()
            .map(|(id, bead)| BeadInsertData {
                bead: bead.clone(),
                bead_id: id,
                parent_refs: Vec::new(),
            })
            .collect();
        handler
            .insert_beads_batch(parent_insert_data, Vec::new())
            .await
            .expect("Failed to insert parent dummy beads");

        // 2. Producer side: Simulate creating multiple parents in arbitrary order,
        // then canonically sorting by hash before constructing the bead (as in node/src/lib.rs
        // and node/src/stratum.rs).
        let t1 = Time::from_consensus(1653195601).unwrap();
        let t2 = Time::from_consensus(1653195602).unwrap();
        let t3 = Time::from_consensus(1653195603).unwrap();

        // Intentionally create unsorted parent pairs:
        let mut pairs = vec![(h3, t3, 2u64), (h1, t1, 0u64), (h2, t2, 1u64)];
        pairs.sort_by_key(|(hash, _, _)| *hash);

        let mut canonical_parents = Vec::new();
        let mut canonical_timestamps = Vec::new();
        let mut parent_refs = Vec::new();
        for (h, t, parent_id) in pairs {
            canonical_parents.push(h);
            canonical_timestamps.push(t);
            parent_refs.push((parent_id, t.to_consensus_u32()));
        }

        let tx1 = Txid::from_byte_array([0xaa; 32]);
        let tx2 = Txid::from_byte_array([0x55; 32]);
        let tx3 = Txid::from_byte_array([0x88; 32]);
        let expected_txs = vec![tx1, tx2, tx3];

        let mut child_bead = crate::utils::create_test_bead(104, None);
        child_bead.committed_metadata.parents = canonical_parents.clone();
        child_bead.committed_metadata.parent_bead_timestamps =
            crate::TimeVec(canonical_timestamps.clone());
        child_bead.committed_metadata.transaction_ids = crate::TxIdVec(expected_txs.clone());

        // 3. Receiver pre-acceptance validation (as in PR #579):
        // Assert that the bead's parents are canonically sorted by hash.
        let is_canonical = child_bead
            .committed_metadata
            .parents
            .windows(2)
            .all(|w| w[0] <= w[1]);
        assert!(
            is_canonical,
            "Received bead parents must be canonically sorted by hash"
        );
        assert_eq!(
            child_bead.committed_metadata.parents.len(),
            child_bead.committed_metadata.parent_bead_timestamps.0.len(),
            "Parent hashes count must equal timestamps count"
        );

        // 4. Receiver persistence: Save the exact received order into the database.
        let child_bead_data = BeadInsertData {
            bead: child_bead.clone(),
            bead_id: 3,
            parent_refs,
        };
        handler
            .insert_beads_batch(vec![child_bead_data], Vec::new())
            .await
            .expect("Failed to insert child bead");

        // 5. Verification: Single bead retrieval preserves exact canonical ordering.
        let child_hash = compute_block_hash(&child_bead.block_header, network);
        let fetched_single = fetch_bead_by_bead_hash(&test_pool, child_hash)
            .await
            .unwrap()
            .expect("Child bead not found via single fetch");

        assert_eq!(
            fetched_single.committed_metadata.parents, canonical_parents,
            "Single fetch: parent ordering altered from original"
        );
        assert_eq!(
            fetched_single.committed_metadata.parent_bead_timestamps.0, canonical_timestamps,
            "Single fetch: parent timestamps ordering altered from original"
        );
        assert_eq!(
            fetched_single.committed_metadata.transaction_ids.0, expected_txs,
            "Single fetch: transaction_ids ordering altered from original"
        );

        // 6. Verification: Batch retrieval preserves exact canonical ordering.
        let fetched_batch = fetch_beads_in_batch(&test_pool, 10)
            .await
            .expect("Batch fetch failed");
        let fetched_child = fetched_batch
            .iter()
            .find(|b| compute_block_hash(&b.block_header, network) == child_hash)
            .expect("Child bead not found in batch");

        assert_eq!(
            fetched_child.committed_metadata.parents, canonical_parents,
            "Batch fetch: parent ordering altered from original"
        );
        assert_eq!(
            fetched_child.committed_metadata.parent_bead_timestamps.0, canonical_timestamps,
            "Batch fetch: parent timestamps ordering altered from original"
        );
        assert_eq!(
            fetched_child.committed_metadata.transaction_ids.0, expected_txs,
            "Batch fetch: transaction_ids ordering altered from original"
        );
    }

    #[tokio::test]
    async fn test_bead_with_top_bit_version_round_trips() {
        let network = PoolNetwork::Cpunet;
        let (handler, _db_tx) = DBHandler::new_in_memory(network).await.unwrap();
        let test_pool = handler.db_connection_pool.clone();
        let ancestors = std::env::current_dir().unwrap();
        let ancestors_directory: Vec<&Path> = ancestors.ancestors().collect();
        let test_absolute_path = ancestors_directory[1].join(BRAIDTESTDIRECTORY);
        let file_path = test_absolute_path.join("random2.json");
        let (current_file_braid, _file_braid) =
            loading_braid_from_file(file_path.to_str().unwrap());

        let mut beads =
            BeadInsertData::resolve_many(&current_file_braid, current_file_braid.beads.iter())
                .unwrap();
        // Version 0xE0000000 is negative as i32; the beads after it must still be saved.
        let top_bit_version = BlockVersion::from_consensus(0xE000_0000u32 as i32);
        beads[1].bead.block_header.version = top_bit_version;
        let top_bit_hash = compute_block_hash(&beads[1].bead.block_header, network);
        let expected_beads = beads.len();

        handler
            .insert_beads_batch(beads, vec![])
            .await
            .expect("batch with a top-bit version bead was not saved");

        let bead_count: i64 = sqlx::query_scalar("SELECT COUNT(*) FROM bead")
            .fetch_one(&test_pool)
            .await
            .unwrap();
        assert_eq!(bead_count as usize, expected_beads);

        let fetched = fetch_bead_by_bead_hash(&test_pool, top_bit_hash)
            .await
            .unwrap()
            .expect("top-bit version bead not found by hash");
        assert_eq!(fetched.block_header.version, top_bit_version);

        let reloaded = fetch_beads_in_batch(&test_pool, FETCH_BEAD_BATCH_SIZE)
            .await
            .unwrap();
        assert_eq!(reloaded.len(), expected_beads);
        let reloaded_bead = reloaded
            .iter()
            .find(|b| compute_block_hash(&b.block_header, network) == top_bit_hash)
            .expect("top-bit version bead missing after reload");
        assert_eq!(reloaded_bead.block_header.version, top_bit_version);
    }
}
