use crate::bead::{Bead, MAX_TXS_PER_REPLY};
use crate::braid::{Admission, Braid};
use crate::config::PoolNetwork;
use crate::edca::cmempool_state::{EpochState, StateKey};
use crate::edca::validate_fees::{
    coinbase_branch, verify_fee_against_template, BranchKey, ChainAnchor, FeeVerdict,
    FeeVerdictSource, TemplateCache, TemplateEntry,
};
use crate::error::FeeProofError;
use crate::utils::{compute_block_hash, BeadHash};
use bitcoin::{Amount, BlockHash, Transaction, Txid};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// Most transaction bodies kept for cache misses at once; later ones are
/// not stored.
pub const MAX_STORED_TXS: usize = 100_000;

/// Most beads waiting for transaction bodies at once; a bead past the cap
/// stays `Unknown`.
pub const MAX_PENDING_BEADS: usize = 1024;

/// How long a bead waits outside the braid for its transactions before it
/// is added as `Unknown`; the bead sync request timeout.
pub const PENDING_TIMEOUT: Duration = Duration::from_secs(30);

/// A [`BeadValidator`] shared by the template consumer and every path that adds
/// beads to the braid. Take the braid lock first when both are needed.
pub type SharedBeadValidator = Arc<tokio::sync::Mutex<BeadValidator>>;

/// Returns the fees of a template's non-coinbase transactions.
pub fn non_coinbase_fees(fees: &[u64], transaction_count: usize) -> Option<&[u64]> {
    let non_coinbase_count = transaction_count.checked_sub(1)?;
    if fees.len() == transaction_count {
        fees.get(1..)
    } else if fees.len() == non_coinbase_count {
        Some(fees)
    } else {
        None
    }
}

/// Validates the fee claim of every bead before it enters the braid.
#[derive(Debug, Clone)]
pub struct BeadValidator {
    /// Network this node runs on, deciding bead hashing and the subsidy.
    network: PoolNetwork,
    /// Ancestor-derived states for the Bitcoin block currently mined on.
    epoch: Option<EpochState>,
    /// Chain position of the epoch's block, pricing a cache miss's coinbase.
    anchor: Option<ChainAnchor>,
    /// Templates this node issued on the current block.
    templates: TemplateCache,
    /// Verdict of every bead validated so far.
    verdicts: HashMap<BeadHash, FeeVerdict>,
    /// Transaction bodies with their fees, from this node's templates and
    /// from peers, for cache misses on the current block.
    txs: HashMap<Txid, (Transaction, u64)>,
    /// Beads held out of the braid, with the transactions they still lack
    /// and when they stop waiting.
    pending: HashMap<BeadHash, (Bead, Vec<Txid>, Instant)>,
    /// Missing txids already handed to a lookup (our node, then a peer).
    requested: HashSet<Txid>,
    /// Beads that stopped waiting, judged `Unknown`, to be added again.
    expired: Vec<Bead>,
}

impl BeadValidator {
    /// Creates a validator with no templates and no verdicts.
    pub fn new(network: PoolNetwork) -> Self {
        Self {
            network,
            epoch: None,
            anchor: None,
            templates: TemplateCache::new(),
            verdicts: HashMap::new(),
            txs: HashMap::new(),
            pending: HashMap::new(),
            requested: HashSet::new(),
            expired: Vec::new(),
        }
    }

    /// Records a template this node issued.
    pub fn insert_template(&mut self, template: TemplateEntry) {
        let anchor = template.anchor.prev_blockhash;
        if self.epoch.as_ref().map(EpochState::anchor) != Some(anchor) {
            self.epoch = Some(EpochState::new(anchor));
            self.anchor = Some(template.anchor);
            self.templates.retain_block(anchor);
            self.txs.clear();
            self.requested.clear();
            for (hash, (bead, _, _)) in self.pending.drain() {
                self.verdicts.insert(hash, FeeVerdict::Unknown);
                self.expired.push(bead);
            }
        }
        self.templates.insert(template);
    }

    /// Stores a template's transactions with the fee Bitcoin Core reported
    /// for each, so a cache miss on them is priced locally.
    pub fn remember_txs(&mut self, txs: &[Transaction], fees_sats: &[u64]) {
        for (tx, fee_sats) in txs.iter().zip(fees_sats) {
            self.store(tx.compute_txid(), tx.clone(), *fee_sats);
        }
    }

    /// Stores one body under `txid`, unless the store is full.
    fn store(&mut self, txid: Txid, tx: Transaction, fee_sats: u64) {
        if self.txs.len() < MAX_STORED_TXS || self.txs.contains_key(&txid) {
            self.txs.insert(txid, (tx, fee_sats));
        }
    }

    /// Every txid a waiting bead lacks and the store does not hold.
    fn missing_txids(&self) -> BTreeSet<Txid> {
        self.pending
            .values()
            .flat_map(|(_, missing, _)| missing)
            .filter(|txid| !self.txs.contains_key(*txid))
            .copied()
            .collect()
    }

    /// Hands out up to [`MAX_TXS_PER_REPLY`] txids waiting beads lack that
    /// no lookup has been handed yet, and marks them handed out, so the same
    /// txid is never looked up or asked of a peer twice at once.
    pub fn take_txs_to_request(&mut self) -> Vec<Txid> {
        let batch: Vec<Txid> = self
            .missing_txids()
            .into_iter()
            .filter(|txid| !self.requested.contains(txid))
            .take(MAX_TXS_PER_REPLY)
            .collect();
        self.requested.extend(batch.iter().copied());
        batch
    }

    /// Answers a peer's `GetTxs`: the stored body and fee of each of the
    /// first [`MAX_TXS_PER_REPLY`] txids asked for; unknown ones are skipped.
    pub fn serve_txs(&self, txids: &[Txid]) -> Vec<(Transaction, u64)> {
        txids
            .iter()
            .take(MAX_TXS_PER_REPLY)
            .filter_map(|txid| self.txs.get(txid).cloned())
            .collect()
    }

    /// Takes in transactions found for waiting beads and returning the validated beads .
    pub fn on_found_txs(&mut self, txs: Vec<(Transaction, u64)>) -> Vec<Bead> {
        let wanted = self.missing_txids();
        for (tx, fee_sats) in txs.into_iter().take(MAX_TXS_PER_REPLY) {
            let txid = tx.compute_txid();
            if wanted.contains(&txid) && fee_sats <= Amount::MAX_MONEY.to_sat() {
                self.store(txid, tx, fee_sats);
            }
        }
        let ready: Vec<BeadHash> = self
            .pending
            .iter()
            .filter(|(_, (_, missing, _))| missing.iter().all(|txid| self.txs.contains_key(txid)))
            .map(|(hash, _)| *hash)
            .collect();
        ready
            .iter()
            .filter_map(|hash| self.pending.remove(hash))
            .map(|(bead, _, _)| bead)
            .collect()
    }

    /// Returns the beads that stopped waiting for transactions, by `now` or
    /// because a new Bitcoin block arrived. Each is recorded `Unknown`, so
    /// [`Self::admit`] adds it when the caller extends the braid with it.
    pub fn expire_pending(&mut self, now: Instant) -> Vec<Bead> {
        let timed_out: Vec<BeadHash> = self
            .pending
            .iter()
            .filter(|(_, (_, _, deadline))| *deadline <= now)
            .map(|(hash, _)| *hash)
            .collect();
        for hash in timed_out {
            if let Some((bead, _, _)) = self.pending.remove(&hash) {
                self.verdicts.insert(hash, FeeVerdict::Unknown);
                self.expired.push(bead);
            }
        }
        // Forget lookups no waiting bead needs any more.
        let missing = self.missing_txids();
        self.requested.retain(|txid| missing.contains(txid));
        std::mem::take(&mut self.expired)
    }

    /// Prices and records a template from the parts Bitcoin Core returned.
    ///
    /// `committed_txids` are the template's transactions without the coinbase,
    /// and `fees_sats` carries one fee for each of them.
    pub fn insert_template_parts(
        &mut self,
        prev_blockhash: BlockHash,
        height: u64,
        committed_txids: &[Txid],
        coinbase_merkle_path: &[Vec<u8>],
        fees_sats: &[u64],
    ) -> Result<StateKey, FeeProofError> {
        if committed_txids.len() != fees_sats.len() {
            return Err(FeeProofError::FeeCountMismatch {
                transactions: committed_txids.len(),
                fees: fees_sats.len(),
            });
        }
        let state_key = StateKey::from_txids(committed_txids);
        let template = TemplateEntry::from_branch_bytes(
            ChainAnchor::new(prev_blockhash, height, self.network),
            state_key,
            coinbase_merkle_path,
            fees_sats,
        )?;
        self.insert_template(template);
        Ok(state_key)
    }

    /// Decides whether `bead`, whose parents are all in `braid`, enters it;
    /// pass it to [`Braid::extend_with`].
    pub fn admit(&mut self, braid: &Braid, bead: &Bead) -> Admission {
        let bead_hash = compute_block_hash(&bead.block_header, self.network);
        let verdict = match self.verdicts.get(&bead_hash) {
            // If duplicated bead or already validated bead .
            Some(verdict) => *verdict,
            // Validate firstly and return the admission before extending .
            None => match self.validate(braid, bead, bead_hash) {
                // Validated from either cache-hit or getting the transaction
                // from duplicated txs used by earlier fetched beads in-memory set of txs.
                Ok(verdict) => verdict,
                // In case of txs missing so leading to a cache-miss case .
                Err(missing) => {
                    // checking for missing transaction by
                    // adding the bead to missing and fetching txs and moving
                    // bead from pending if pending has not exceeded limit.
                    if self.pending.len() < MAX_PENDING_BEADS
                        || self.pending.contains_key(&bead_hash)
                    {
                        // Setting limit on extending for each pending bead for tx validation.
                        let deadline = Instant::now() + PENDING_TIMEOUT;
                        // Adding to a pending list with timeout for request for fetching .
                        let entry = self
                            .pending
                            .entry(bead_hash)
                            .or_insert_with(|| (bead.clone(), Vec::new(), deadline));
                        entry.1 = missing;
                        return Admission::Hold;
                    }
                    FeeVerdict::Unknown
                }
            },
        };
        // Hit and no fetching required further .
        self.verdicts.insert(bead_hash, verdict);
        match verdict {
            FeeVerdict::Deviated => Admission::Reject,
            FeeVerdict::Verified { .. } | FeeVerdict::Unknown => Admission::Add,
        }
    }

    /// Restores a verdict persisted by an earlier run of this node.
    pub fn restore_verified(&mut self, bead_hash: BeadHash, fee_sats: u64) {
        self.verdicts
            .insert(bead_hash, FeeVerdict::Verified { fee_sats });
    }

    /// Returns the fee this node verified for `bead`, if any.
    pub fn verified_fee_sats(&self, bead: &Bead) -> Option<u64> {
        match self.verdict(bead) {
            FeeVerdict::Verified { fee_sats } => Some(fee_sats),
            FeeVerdict::Deviated | FeeVerdict::Unknown => None,
        }
    }

    /// Derives the bead's state from its parents.
    fn validate(
        &mut self,
        braid: &Braid,
        bead: &Bead,
        bead_hash: BeadHash,
    ) -> Result<FeeVerdict, Vec<Txid>> {
        // If a latent bead .
        let Some(epoch) = self.epoch.as_mut() else {
            return Ok(FeeVerdict::Unknown);
        };
        // Deriving state from parents giving us cache lookup_key.
        let Some((state_key, state_size)) = epoch.state_from_parents(braid, bead) else {
            return Ok(FeeVerdict::Unknown);
        };
        let committed = &bead.committed_metadata.committed_txs.0;
        // Checked before any fee is looked up, so a bead naming
        // transactions outside its state never asks a peer for them.
        // The length also rules out repeats, which StateKey ignores.
        if committed.len() != state_size || StateKey::from_txids(committed) != state_key {
            tracing::warn!(hash = %bead_hash, "Bead's committed_txs is not its derived state");
            return Ok(FeeVerdict::Deviated);
        }
        // Checking for cache hit or miss .
        let template = match self
            .templates
            .get(bead.block_header.prev_blockhash, state_key)
        {
            // Case of cache hit . The fee total depends only on the state, so
            // it is taken from our template, but the bead may order the same
            // transactions differently: it folds against its own order.
            Some(cached) => {
                let branch = coinbase_branch(committed);
                TemplateEntry {
                    anchor: cached.anchor,
                    state_key,
                    key: BranchKey::from_branch(&branch),
                    coinbase_branch: branch,
                    fee_total_sats: cached.fee_total_sats,
                    tx_count: cached.tx_count,
                }
            }
            // Case of cache miss .
            None => {
                let Some(anchor) = self
                    .anchor
                    .filter(|anchor| anchor.prev_blockhash == bead.block_header.prev_blockhash)
                else {
                    return Ok(FeeVerdict::Unknown);
                };
                let mut fees = Vec::with_capacity(committed.len());
                let mut missing = Vec::new();
                for txid in committed {
                    match self.txs.get(txid) {
                        Some((_, fee_sats)) => fees.push(*fee_sats),
                        None => missing.push(*txid),
                    }
                }
                // In case of some missing transactions and not
                // present on in-memory tx store we return early and fetch
                // from local mempool .
                if !missing.is_empty() {
                    return Err(missing);
                }
                // Not cached: folded against the bead's own order.
                match TemplateEntry::new(anchor, state_key, coinbase_branch(committed), &fees) {
                    Ok(template) => template,
                    // Fees summing past the money range prove nothing about
                    // the bead.
                    Err(_) => return Ok(FeeVerdict::Unknown),
                }
            }
        };

        Ok(match check_against_template(bead, state_key, &template) {
            Ok(fee_sats) => FeeVerdict::Verified { fee_sats },
            Err(error) => {
                tracing::warn!(
                    hash = %bead_hash,
                    error = ?error,
                    "Bead deviates from the template its state selects"
                );
                FeeVerdict::Deviated
            }
        })
    }
}

/// Checks a bead against the template built from its derived state and returns
/// the verified fee total.
fn check_against_template(
    bead: &Bead,
    state_key: StateKey,
    template: &TemplateEntry,
) -> Result<u64, FeeProofError> {
    let metadata = &bead.committed_metadata;

    // The transactions the bead says it mined must be the derived state.
    if metadata.committed_txs.0.len() != template.tx_count
        || StateKey::from_txids(&metadata.committed_txs.0) != state_key
    {
        return Err(FeeProofError::CommittedTransactionsMismatch);
    }

    let coinbase = &metadata.coinbase_transaction;
    if !coinbase.is_coinbase() {
        return Err(FeeProofError::NotCoinbase);
    }

    // Anchor, merkle fold and fee total.
    let commitment = verify_fee_against_template(bead, coinbase.compute_txid(), template)?;

    // The coinbase may not pay out more than subsidy plus the template's fees.
    let coinbase_output_sats = coinbase
        .output
        .iter()
        .try_fold(0u64, |total, output| {
            total.checked_add(output.value.to_sat())
        })
        .ok_or(FeeProofError::CoinbaseValueOverflow)?;
    if coinbase_output_sats > commitment.coinbase_value_sats {
        return Err(FeeProofError::CoinbaseOverpays {
            coinbase_output_sats,
            allowed_sats: commitment.coinbase_value_sats,
        });
    }

    Ok(commitment.fee_total_sats)
}

impl FeeVerdictSource for BeadValidator {
    fn verdict(&self, bead: &Bead) -> FeeVerdict {
        self.verdicts
            .get(&compute_block_hash(&bead.block_header, self.network))
            .copied()
            .unwrap_or(FeeVerdict::Unknown)
    }
}
