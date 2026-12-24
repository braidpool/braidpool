use crate::bead::{Bead, BeadHashes, BeadRequest};
use crate::config::PoolNetwork;
use crate::utils::{compute_block_hash, BeadHash};
use libp2p::PeerId;
use std::collections::{HashMap, HashSet};
use std::time::Duration;
use tracing::{info, warn};

pub mod ingest_beads;
pub mod peer_state;
pub mod retry;

pub use peer_state::SyncPeerState;
pub use retry::RetryPolicy;

/// Maximum number of beads requested per `GetBeads` round-trip.
pub const IBD_BATCH_SIZE: usize = 500;
/// Maximum number of bead hashes a single `GetBeadsAfter` page may contain.
/// A larger response is treated as a protocol violation.
pub const IBD_HASH_PAGE_MAX: usize = 5_000;
/// Consecutive stalled pages as a penalty threshold .
pub const IBD_STALL_PENALTY_THRESHOLD: u64 = 2;

/// Where IBD currently is. Single-peer: at most one active sync target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SyncState {
    /// Not syncing. Either pre-trigger or between retries.
    Idle,
    /// Sent `GetTips`, awaiting the peer's tips.
    AwaitingTips,
    /// Sent `GetBeadsAfter`, awaiting a page of bead hashes.
    FetchingHashes,
    /// Downloading the beads for the current hash page in batches.
    FetchingBeads,
    /// Handed a batch to the adapter via [`SyncAction::ApplyBeads`]; awaiting
    /// [`SyncEvent::BatchApplied`] before deciding the next step.
    ApplyingBatch,
    /// IBD finished.
    Complete,
}

/// Inputs to the engine for triggering SyncActions on the basis of event received in the
/// main event loop .
#[derive(Debug, Clone)]
pub enum SyncEvent {
    /// Begin (or retry) IBD against a peer the adapter has already selected.
    /// upon retry the previous state is preserved still .
    Start { peer: PeerId },
    /// The adapter could not find any peer to sync from.
    NoPeerAvailable,
    /// Peer answered `GetTips`. `already_synced` is true when every one of the
    /// peer's tips is already present in our braid.
    TipsReceived {
        peer: PeerId,
        peer_tips: Vec<BeadHash>,
        already_synced: bool,
        braid_empty: bool,
    },
    /// Peer answered `GetBeadsAfter` with a page of bead hashes. `known` holds
    /// the hashes of that page already in our braid; they are not downloaded.
    HashPageReceived {
        peer: PeerId,
        hashes: Vec<BeadHash>,
        known: HashSet<BeadHash>,
    },
    /// Peer answered `GetBeads` with the actual beads. The engine validates them
    /// against the requested page (anti-spam) and hands the valid ones to the
    /// adapter via [`SyncAction::ApplyBeads`].
    ///
    /// Note: the engine does **not** take the braid tips here. The next hash page
    /// must be requested relative to the tips *after* this batch is applied, so
    /// that request is expressed as [`SyncAction::RequestHashPage`] and the
    /// adapter reads the (post-apply) tips when it executes it.
    ///
    /// `missing_parents` holds the parents of these beads that are not in our
    /// braid.
    BeadsReceived {
        peer: PeerId,
        beads: Vec<Bead>,
        missing_parents: HashSet<BeadHash>,
    },
    /// The adapter finished executing [`SyncAction::ApplyBeads`].
    BatchApplied {
        peer: PeerId,
        added: usize,
        invalid: usize,
        tips_present: bool,
    },
    /// The peer answered `GetTips` with `BeadSyncError::Syncing` it is still
    /// in its own IBD and will not serve a partial braid.
    PeerSyncing { peer: PeerId },
    /// The peer answered an IBD request with a protocol violation .
    UnexpectedResponse { peer: PeerId },
    /// The active outbound request failed.
    RequestFailed { peer: PeerId },
    /// The active outbound request timed out.
    Timeout { peer: PeerId },
    /// The active sync peer disconnected.
    PeerDisconnected { peer: PeerId },
}

impl SyncEvent {
    pub fn peer(&self) -> Option<PeerId> {
        match self {
            SyncEvent::NoPeerAvailable => None,
            SyncEvent::Start { peer }
            | SyncEvent::TipsReceived { peer, .. }
            | SyncEvent::HashPageReceived { peer, .. }
            | SyncEvent::BeadsReceived { peer, .. }
            | SyncEvent::BatchApplied { peer, .. }
            | SyncEvent::PeerSyncing { peer }
            | SyncEvent::UnexpectedResponse { peer }
            | SyncEvent::RequestFailed { peer }
            | SyncEvent::Timeout { peer }
            | SyncEvent::PeerDisconnected { peer } => Some(*peer),
        }
    }
}

/// Outputs from the engine, executed by the ingest handler.
#[derive(Debug, Clone, PartialEq)]
pub enum SyncAction {
    /// Send a fully-formed bead-sync request to `peer`. The adapter records the returned request id as
    /// the in-flight request for timeout/failure correlation.
    SendRequest {
        peer: PeerId,
        request: BeadRequest,
    },
    /// Ask `peer` for the next page of bead hashes *after our current tips*.
    ///
    /// This is deliberately a separate action rather than a `SendRequest`
    /// carrying tips: when it follows an [`SyncAction::ApplyBeads`] in the same
    /// action list, the adapter must read the braid's tips *after* applying that
    /// batch — otherwise the next page would be requested after stale tips and
    /// re-download the page just applied. The adapter forms
    /// `GetBeadsAfter(current_tips)` at execution time.
    RequestHashPage {
        peer: PeerId,
    },
    /// Ingest these beads the adapter extends the braid and persists them.
    ApplyBeads {
        beads: Vec<Bead>,
        peer_tips: Vec<BeadHash>,
    },
    DisconnectPeer {
        peer: PeerId,
    },
    /// Lower `peer`'s score in the `PeerManager` for misbehaving during IBD.
    PenalizePeer {
        peer: PeerId,
    },
    /// Wait `after`, then the adapter selects a peer and re-issues [`SyncEvent::Start`].
    ScheduleRetry {
        after: Duration,
    },
    /// IBD finished; the adapter flips the `ibd_complete` flag.
    MarkComplete,
}

/// The IBD protocol state machine.
#[derive(Debug)]
pub struct SyncEngine {
    state: SyncState,
    /// The single active sync target, if any.
    active: Option<SyncPeerState>,
    /// Consecutive IBD failures per peer. A peer reaching the retry ceiling is
    /// surfaced via [`SyncEngine::exhausted_peers`] so the adapter excludes it
    /// from sync-peer selection  according to max_retries.
    retries: HashMap<PeerId, u64>,
    /// Peers that advertised empty tips while our braid is non-empty.
    empty_peers: HashSet<PeerId>,
    /// Peers that answered `GetTips` with syncing not compeleted this round.
    syncing_peers: HashSet<PeerId>,
    /// Consecutive stalled pages per peer, reset once the peer delivers beads.
    /// Kept across retry rounds so a peer that keeps stalling is penalized.
    stalls: HashMap<PeerId, u64>,
    /// Consecutive selection rounds that ended with no eligible peer and drives
    /// the backoff when exclusions are expired.
    no_peer_rounds: u64,
    retry: RetryPolicy,
    // Network specific hash compute required for `cpunet`
    network: PoolNetwork,
}

impl SyncEngine {
    /// Create an idle engine with the given retry policy for `network`.
    pub fn new(retry: RetryPolicy, network: PoolNetwork) -> Self {
        Self {
            state: SyncState::Idle,
            active: None,
            retries: HashMap::new(),
            empty_peers: HashSet::new(),
            syncing_peers: HashSet::new(),
            stalls: HashMap::new(),
            no_peer_rounds: 0,
            retry,
            network,
        }
    }

    /// Current protocol state.
    pub fn state(&self) -> &SyncState {
        &self.state
    }

    /// The peer currently being synced from, if any.
    pub fn active_peer(&self) -> Option<PeerId> {
        self.active.as_ref().map(|p| p.peer)
    }

    /// Whether `peer` has reached the retry ceiling and should be excluded from
    /// sync-peer selection.
    pub fn is_exhausted(&self, peer: &PeerId) -> bool {
        self.retries.get(peer).copied().unwrap_or(0) >= self.retry.max_retries()
    }

    pub fn exhausted_peers(&self) -> Vec<PeerId> {
        let max = self.retry.max_retries();
        self.retries
            .iter()
            .filter(|(_, &count)| count >= max)
            .map(|(peer, _)| *peer)
            .chain(self.empty_peers.iter().copied())
            .chain(self.syncing_peers.iter().copied())
            .collect()
    }

    /// Drive the state machine with one event, returning the actions to execute.
    pub fn on_event(&mut self, event: SyncEvent) -> Vec<SyncAction> {
        match event {
            SyncEvent::Start { peer } => self.on_start(peer),
            SyncEvent::NoPeerAvailable => self.on_no_peer(),
            SyncEvent::TipsReceived {
                peer,
                peer_tips,
                already_synced,
                braid_empty,
            } => self.on_tips(peer, peer_tips, already_synced, braid_empty),
            SyncEvent::HashPageReceived {
                peer,
                hashes,
                known,
            } => self.on_hash_page(peer, hashes, known),
            SyncEvent::BeadsReceived {
                peer,
                beads,
                missing_parents,
            } => self.on_beads(peer, beads, missing_parents),
            SyncEvent::BatchApplied {
                peer,
                added,
                invalid,
                tips_present,
            } => self.on_batch_applied(peer, added, invalid, tips_present),
            SyncEvent::PeerSyncing { peer } => self.on_peer_syncing(peer),
            SyncEvent::UnexpectedResponse { peer } => {
                if self.active_peer() != Some(peer) {
                    return Vec::new();
                }
                warn!(peer = %peer, "Unexpected response variant to IBD request; dropping connection");
                self.drop_peer(peer)
            }
            SyncEvent::RequestFailed { peer }
            | SyncEvent::Timeout { peer }
            | SyncEvent::PeerDisconnected { peer } => self.on_failure(peer),
        }
    }
    // This will reset the states hence should be called only once during an IBD if
    // no request gets timed out.
    fn on_start(&mut self, peer: PeerId) -> Vec<SyncAction> {
        if self.state != SyncState::Idle {
            return Vec::new();
        }
        self.active = Some(SyncPeerState::new(peer));
        self.state = SyncState::AwaitingTips;
        vec![SyncAction::SendRequest {
            peer,
            request: BeadRequest::GetTips,
        }]
    }

    /// Every connected peer is excluded.
    fn on_no_peer(&mut self) -> Vec<SyncAction> {
        if self.state != SyncState::Idle {
            return Vec::new();
        }
        // A syncing peer can be used in case of no other peer
        // is there so retry if it gets completed with its IBD and serve beads.
        if !self.syncing_peers.is_empty() {
            info!(
                syncing = self.syncing_peers.len(),
                "Sync peers still in IBD, retrying later"
            );
            self.syncing_peers.clear();
            self.empty_peers.clear();
            self.retries.clear();
            self.no_peer_rounds += 1;
            self.active = None;
            return vec![SyncAction::ScheduleRetry {
                after: self.retry.delay(self.no_peer_rounds),
            }];
        }
        // Every peer we tried this round had nothing for us and none failed:
        // we are at least as far along as all of them, so blocking miners
        // forever would be wrong.
        if !self.empty_peers.is_empty() && self.retries.is_empty() {
            info!("All sync peers report empty braids; completing IBD with local braid");
            return self.complete();
        }
        if !self.empty_peers.is_empty() || !self.retries.is_empty() {
            self.empty_peers.clear();
            self.retries.clear();
            self.no_peer_rounds += 1;
        }
        self.active = None;
        vec![SyncAction::ScheduleRetry {
            after: self.retry.delay(self.no_peer_rounds),
        }]
    }

    /// The peer is honest but not ready.
    fn on_peer_syncing(&mut self, peer: PeerId) -> Vec<SyncAction> {
        if let Some(actions) = self.guard(peer, SyncState::AwaitingTips) {
            return actions;
        }
        info!(peer = %peer, "Peer is still in IBD, trying another peer");
        self.syncing_peers.insert(peer);
        self.active = None;
        self.state = SyncState::Idle;
        vec![SyncAction::ScheduleRetry {
            after: self.retry.delay(0),
        }]
    }

    fn on_tips(
        &mut self,
        peer: PeerId,
        peer_tips: Vec<BeadHash>,
        already_synced: bool,
        braid_empty: bool,
    ) -> Vec<SyncAction> {
        if let Some(actions) = self.guard(peer, SyncState::AwaitingTips) {
            return actions;
        }
        info!(peer = %peer, tip_count = peer_tips.len(), "Received braid tips");
        // More tips than a page can hold could never be covered by pruning.
        if peer_tips.len() > IBD_HASH_PAGE_MAX {
            warn!(peer = %peer, tip_count = peer_tips.len(), "Invalid tips count; dropping connection");
            return self.drop_peer(peer);
        }
        if peer_tips.is_empty() {
            if braid_empty {
                info!(peer = %peer, "Peer and local braid both empty; nothing to sync");
                return self.complete();
            }
            info!(peer = %peer, "Peer has an empty braid; trying another peer");
            self.empty_peers.insert(peer);
            self.active = None;
            self.state = SyncState::Idle;
            return vec![SyncAction::ScheduleRetry {
                after: self.retry.delay(0),
            }];
        }
        if already_synced {
            info!(peer = %peer, "Peer already synced to tip");
            return self.complete();
        }
        if let Some(active) = self.active.as_mut() {
            active.peer_tips = peer_tips;
        }
        self.state = SyncState::FetchingHashes;
        vec![SyncAction::RequestHashPage { peer }]
    }

    fn on_hash_page(
        &mut self,
        peer: PeerId,
        hashes: Vec<BeadHash>,
        known: HashSet<BeadHash>,
    ) -> Vec<SyncAction> {
        if let Some(actions) = self.guard(peer, SyncState::FetchingHashes) {
            return actions;
        }
        // A peer that answers with more hashes than a page may hold is misbehaving.
        if hashes.len() > IBD_HASH_PAGE_MAX {
            warn!(
                peer = %peer,
                count = hashes.len(),
                cap = IBD_HASH_PAGE_MAX,
                "peer exceeded IBD_HASH_PAGE_MAX; dropping connection"
            );
            return self.drop_peer(peer);
        }
        // Duplicates would make the exact-batch check ambiguous and waste bandwidth.
        let unique: HashSet<&BeadHash> = hashes.iter().collect();
        if unique.len() != hashes.len() {
            warn!(peer = %peer, "Hash page contains duplicate hashes; dropping connection");
            return self.drop_peer(peer);
        }

        let Some(active) = self.active.as_mut() else {
            return Vec::new();
        };
        let pruned = prune_to_tips(hashes, &active.peer_tips);
        // A full page means the peer has more after it.
        active.page_full = pruned.len() >= IBD_HASH_PAGE_MAX;
        let page_size = pruned.len();
        active.queue = pruned.into_iter().filter(|h| !known.contains(h)).collect();
        info!(
            peer = %peer,
            page_size,
            new = active.queue.len(),
            page_total_batches = active.queue.len().div_ceil(IBD_BATCH_SIZE),
            "IBD hash page received; downloading beads"
        );
        active.offset = 0;
        active.page_added = 0;
        // An empty page still goes through ApplyBeads so the adapter can verify
        // the peer's tips before we declare completion.
        self.next_batch_or_finish_page(peer, None)
    }

    fn on_beads(
        &mut self,
        peer: PeerId,
        beads: Vec<Bead>,
        missing_parents: HashSet<BeadHash>,
    ) -> Vec<SyncAction> {
        if let Some(actions) = self.guard(peer, SyncState::FetchingBeads) {
            return actions;
        }
        let network = self.network;
        let Some(active) = self.active.as_ref() else {
            return Vec::new();
        };
        let received: Vec<BeadHash> = beads
            .iter()
            .map(|bead| compute_block_hash(&bead.block_header, network))
            .collect();
        if received != active.inflight_batch {
            warn!(
                peer = %peer,
                received = received.len(),
                expected = active.inflight_batch.len(),
                "GetBeads response does not match the requested batch or its order, dropping connection"
            );
            return self.drop_peer(peer);
        }
        let mut seen: HashSet<&BeadHash> = HashSet::with_capacity(received.len());
        for (bead, hash) in beads.iter().zip(&received) {
            let orphan = bead
                .committed_metadata
                .parents
                .iter()
                .any(|parent| missing_parents.contains(parent) && !seen.contains(parent));
            if orphan {
                warn!(peer = %peer, bead = %hash, "IBD bead arrived before its parents, dropping connection");
                return self.drop_peer(peer);
            }
            seen.insert(hash);
        }
        let peer_tips = active.peer_tips.clone();
        self.state = SyncState::ApplyingBatch;
        vec![SyncAction::ApplyBeads { beads, peer_tips }]
    }

    fn on_batch_applied(
        &mut self,
        peer: PeerId,
        added: usize,
        invalid: usize,
        tips_present: bool,
    ) -> Vec<SyncAction> {
        if let Some(actions) = self.guard(peer, SyncState::ApplyingBatch) {
            return actions;
        }
        // Honest peers validated these beads before serving them.
        if invalid > 0 {
            warn!(peer = %peer, invalid, "Peer served invalid beads during IBD; dropping connection");
            return self.drop_peer(peer);
        }
        let Some(active) = self.active.as_mut() else {
            return Vec::new();
        };
        active.page_added += added;
        let (offset, queue_len) = (active.offset, active.queue.len());
        if added > 0 {
            self.retries.remove(&peer);
            self.stalls.remove(&peer);
        }
        info!(
            peer = %peer,
            added,
            page_progress = %format!("{offset}/{queue_len}"),
            "IBD batch applied"
        );
        self.next_batch_or_finish_page(peer, Some(tips_present))
    }

    /// Request the next batch of the current page.
    fn next_batch_or_finish_page(
        &mut self,
        peer: PeerId,
        tips_present: Option<bool>,
    ) -> Vec<SyncAction> {
        let Some(active) = self.active.as_mut() else {
            return Vec::new();
        };
        let (offset, queue_len) = (active.offset, active.queue.len());
        if offset < queue_len {
            let batch_end = (offset + IBD_BATCH_SIZE).min(queue_len);
            let batch = active.queue[offset..batch_end].to_vec();
            active.offset = batch_end;
            active.inflight_batch = batch.clone();
            self.state = SyncState::FetchingBeads;
            return vec![SyncAction::SendRequest {
                peer,
                request: BeadRequest::GetBeads(BeadHashes(batch)),
            }];
        }
        let Some(tips_present) = tips_present else {
            // Additional conditions for verifying tips
            // wrt to the peer wrt to current node is being synced .
            let peer_tips = active.peer_tips.clone();
            active.inflight_batch.clear();
            self.state = SyncState::ApplyingBatch;
            return vec![SyncAction::ApplyBeads {
                beads: Vec::new(),
                peer_tips,
            }];
        };
        if active.page_full {
            if active.page_added == 0 {
                warn!(peer = %peer, "Full IBD page added no beads, treating as failed attempt");
                return self.on_stall(peer);
            }
            info!(peer = %peer, "IBD page complete, requesting next page");
            active.queue.clear();
            active.offset = 0;
            active.page_added = 0;
            active.page_full = false;
            active.inflight_batch.clear();
            self.state = SyncState::FetchingHashes;
            return vec![SyncAction::RequestHashPage { peer }];
        }
        if !tips_present {
            warn!(peer = %peer, "IBD page exhausted and tips are not found.");
            return self.on_stall(peer);
        }
        info!(peer = %peer, "\u{1F389} IBD completed successfully");
        self.complete()
    }

    fn on_failure(&mut self, peer: PeerId) -> Vec<SyncAction> {
        // Ignore failures for non-active peers (stale / non-IBD requests).
        if self.active_peer() != Some(peer) {
            return Vec::new();
        }
        let count = {
            let entry = self.retries.entry(peer).or_insert(0);
            *entry += 1;
            *entry
        };
        let after = self.retry.delay(count - 1);
        warn!(
            peer = %peer,
            state = ?self.state,
            consecutive_failures = count,
            max_retries = self.retry.max_retries(),
            retry_in_secs = after.as_secs(),
            "IBD attempt failed,scheduling retry"
        );
        self.active = None;
        self.state = SyncState::Idle;
        // Backoff grows with this peer's consecutive failures.
        vec![SyncAction::ScheduleRetry { after }]
    }

    /// Repeated stalls from the same peer are also penalized.
    fn on_stall(&mut self, peer: PeerId) -> Vec<SyncAction> {
        let stalls = {
            let entry = self.stalls.entry(peer).or_insert(0);
            *entry += 1;
            *entry
        };
        let mut actions = self.on_failure(peer);
        if stalls >= IBD_STALL_PENALTY_THRESHOLD {
            warn!(peer = %peer, stalls, "Peer keeps serving stalled IBD pages; penalizing");
            actions.insert(0, SyncAction::PenalizePeer { peer });
        }
        actions
    }

    /// Transition to `Complete`, clearing per-peer state and the retry counters
    /// so a future IBD starts fresh.
    fn complete(&mut self) -> Vec<SyncAction> {
        self.active = None;
        self.retries.clear();
        self.empty_peers.clear();
        self.syncing_peers.clear();
        self.stalls.clear();
        self.no_peer_rounds = 0;
        self.state = SyncState::Complete;
        vec![SyncAction::MarkComplete]
    }

    fn drop_peer(&mut self, peer: PeerId) -> Vec<SyncAction> {
        self.retries.insert(peer, self.retry.max_retries());
        self.active = None;
        self.state = SyncState::Idle;
        vec![
            SyncAction::PenalizePeer { peer },
            SyncAction::DisconnectPeer { peer },
            SyncAction::ScheduleRetry {
                after: self.retry.delay(0),
            },
        ]
    }

    fn guard(&mut self, peer: PeerId, expected: SyncState) -> Option<Vec<SyncAction>> {
        if self.active_peer() != Some(peer) {
            return Some(Vec::new());
        }
        if self.state != expected {
            warn!(peer = %peer, state = ?self.state, expected = ?expected, "IBD response does not match state,dropping connection");
            return Some(self.drop_peer(peer));
        }
        None
    }
}

/// Prune a page of hashes down to the prefix that covers all of the peer's tips
fn prune_to_tips(hashes: Vec<BeadHash>, peer_tips: &[BeadHash]) -> Vec<BeadHash> {
    if peer_tips.is_empty() {
        return hashes;
    }
    let tips_set: HashSet<&BeadHash> = peer_tips.iter().collect();
    let mut found: HashSet<BeadHash> = HashSet::new();
    let mut pruned = Vec::new();
    for hash in hashes {
        if tips_set.contains(&hash) {
            found.insert(hash);
        }
        pruned.push(hash);
        if found.len() == tips_set.len() {
            break;
        }
    }
    pruned
}
