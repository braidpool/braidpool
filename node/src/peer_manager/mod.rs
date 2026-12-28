use libp2p::PeerId;
use serde_json::json;
use std::collections::{HashMap, HashSet};
use std::net::IpAddr;
use std::time::{Duration, Instant};

/// Information about a peer in the network
#[derive(Debug, Clone)]
pub struct PeerInfo {
    /// The peer's ID
    pub peer_id: PeerId,
    /// The measured latency to the peer (from ping responses)
    pub latency: Option<Duration>,
    /// Whether this peer connection was initiated by the remote peer
    pub inbound: bool,
    /// When we last received a message from this peer
    pub last_message_time: Instant,
    /// Score used for peer ranking (higher is better)
    pub score: f64,
    /// Multiplier for score penalty, initially set to 0.01, doubles with each decrement
    pub score_penalty_multiplier: f64,
    /// Group identifier for geographic/network diversity (similar to Bitcoin's netgroup)
    pub geo_group: Option<String>,
    /// When we last sent a ping to this peer
    pub last_ping: Option<Instant>,
    /// Whether the peer is currently connected
    pub connected: bool,
    /// The peer's IP address
    pub ip_addr: Option<IpAddr>,
}

impl PeerInfo {
    /// Create a new PeerInfo
    pub fn new(peer_id: PeerId, inbound: bool, ip: Option<IpAddr>) -> Self {
        Self {
            peer_id,
            latency: None,
            inbound,
            last_message_time: Instant::now(),
            score: 100.0,
            geo_group: ip.map(|addr| Self::calculate_geo_group(addr)),
            last_ping: None,
            connected: true,
            ip_addr: ip,
            score_penalty_multiplier: 0.01,
        }
    }

    /// Calculate a geographic group identifier from an IP address
    fn calculate_geo_group(ip: IpAddr) -> String {
        // This is a simplified implementation that just uses the first two octets
        // of an IPv4 address or the first 4 segments of an IPv6 address
        match ip {
            IpAddr::V4(ipv4) => {
                let octets = ipv4.octets();
                format!("v4-{}.{}", octets[0], octets[1])
            }
            IpAddr::V6(ipv6) => {
                let segments = ipv6.segments();
                format!("v6-{:x}:{:x}", segments[0], segments[1])
            }
        }
    }
}

/// Manager for peer connections and selection
pub struct PeerManager {
    /// Table of all known peers
    peers: HashMap<PeerId, PeerInfo>,
    /// Set of currently connected peers
    connected_peers: HashSet<PeerId>,
    /// Maximum number of peers to maintain
    max_peers: usize,
    /// Score penalty for idle peers (per second)
    idle_penalty: f64,
    /// last time maintenance ran
    last_maintenance: Instant,
}

impl PeerManager {
    /// Create a new PeerManager
    pub fn new(max_peers: usize) -> Self {
        Self {
            peers: HashMap::new(),
            connected_peers: HashSet::new(),
            max_peers,
            idle_penalty: 0.1,
            last_maintenance: Instant::now(),
        }
    }

    /// Add a new peer or update an existing one
    pub fn add_peer(&mut self, peer_id: PeerId, inbound: bool, ip: Option<IpAddr>) {
        if let Some(peer) = self.peers.get_mut(&peer_id) {
            // Update existing peer
            peer.connected = true;
            peer.inbound = inbound;
            if let Some(ip_addr) = ip {
                peer.ip_addr = Some(ip_addr);
                peer.geo_group = Some(PeerInfo::calculate_geo_group(ip_addr));
            }
            peer.last_message_time = Instant::now();
        } else {
            // Add new peer
            let peer_info = PeerInfo::new(peer_id, inbound, ip);
            self.peers.insert(peer_id, peer_info);
        }
        self.connected_peers.insert(peer_id);
    }

    /// Remove a peer
    pub fn remove_peer(&mut self, peer_id: &PeerId) {
        if let Some(peer) = self.peers.get_mut(peer_id) {
            peer.connected = false;
        }
        self.connected_peers.remove(peer_id);
    }

    /// Update the latency measurement for a peer
    pub fn update_latency(&mut self, peer_id: &PeerId, rtt: Duration) {
        if let Some(peer) = self.peers.get_mut(peer_id) {
            peer.latency = Some(rtt);
            peer.last_ping = Some(Instant::now());
        }
    }

    /// Mark that we received a message from a peer
    pub fn mark_message(&mut self, peer_id: &PeerId) {
        if let Some(peer) = self.peers.get_mut(peer_id) {
            peer.last_message_time = Instant::now();
        }
    }

    /// Update a peer's score. The score never goes below 0, and a peer that
    /// hits 0 is removed. Returns true if so, and the caller must evict it.
    pub fn update_score(&mut self, peer_id: &PeerId, delta: f64) -> bool {
        let Some(peer) = self.peers.get_mut(peer_id) else {
            return false;
        };
        peer.score = (peer.score + delta).max(0.0);
        if peer.score > 0.0 {
            return false;
        }
        self.remove_peer(peer_id);
        true
    }
    pub fn select_sync_peer(&self, exclude: &[PeerId]) -> Option<PeerId> {
        self.peers
            .iter()
            .filter(|(id, info)| {
                info.connected && self.connected_peers.contains(id) && !exclude.contains(id)
            })
            .max_by(|a, b| {
                a.1.score
                    .partial_cmp(&b.1.score)
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .map(|(id, _)| *id)
    }

    /// Get the top k peers for message propagation with network diversity
    pub fn get_top_k_peers_for_propagation(&self, k: usize) -> Vec<PeerId> {
        if k == 0 || self.connected_peers.is_empty() {
            return Vec::new();
        }

        // Create a list of connected peers with their info
        let mut peer_list: Vec<(&PeerId, &PeerInfo)> = self
            .peers
            .iter()
            .filter(|(id, info)| self.connected_peers.contains(id) && info.connected)
            .collect();

        // Sort by score (highest first)
        peer_list.sort_by(|a, b| {
            b.1.score
                .partial_cmp(&a.1.score)
                .unwrap_or(std::cmp::Ordering::Equal)
        });

        // Select peers with network diversity
        let mut selected = Vec::with_capacity(k);
        let mut selected_groups = HashSet::new();

        // First pass: select one peer from each geo_group
        for (id, info) in &peer_list {
            if selected.len() >= k {
                break;
            }

            if let Some(group) = &info.geo_group {
                if !selected_groups.contains(group) {
                    selected.push(**id);
                    selected_groups.insert(group.clone());
                }
            } else {
                // If no geo_group, just add the peer
                selected.push(**id);
            }
        }

        // Second pass: fill remaining slots with highest-scoring peers not yet selected
        if selected.len() < k {
            for (id, _) in &peer_list {
                if selected.len() >= k {
                    break;
                }

                if !selected.contains(id) {
                    selected.push(**id);
                }
            }
        }

        selected
    }

    /// Get candidates for eviction (low score, high latency, or stale)
    pub fn get_eviction_candidates(&self) -> Vec<PeerId> {
        let now = Instant::now();
        let mut candidates = Vec::new();

        for (id, info) in &self.peers {
            if !info.connected {
                continue;
            }

            // Check for very high latency
            if let Some(latency) = info.latency {
                if latency > Duration::from_secs(2) {
                    candidates.push(*id);
                    continue;
                }
            }

            // Check for staleness (no messages for a long time)
            let idle_time = now.duration_since(info.last_message_time);
            if idle_time > Duration::from_secs(300) {
                // 5 minutes
                candidates.push(*id);
            }
        }

        // Sort by score (lowest first)
        candidates.sort_by(|a, b| {
            let score_a = self.peers.get(a).map_or(0.0, |p| p.score);
            let score_b = self.peers.get(b).map_or(0.0, |p| p.score);
            score_a
                .partial_cmp(&score_b)
                .unwrap_or(std::cmp::Ordering::Equal)
        });

        candidates
    }

    /// Get the number of connected peers
    pub fn num_connected_peers(&self) -> usize {
        self.connected_peers.len()
    }

    /// Get peer information as JSON value for RPC responses
    pub fn get_peers_json(&self) -> serde_json::Value {
        let total_peers = self.peers.len();
        let mut avg_latency_ms = 0.0;
        let mut latency_count = 0;
        let mut geo_groups = HashSet::new();
        let mut inbound_count = 0;
        let now = Instant::now();
        let mut peers_json_array: Vec<serde_json::Value> = Vec::new();

        for info in self.peers.values().filter(|p| p.connected) {
            if info.inbound {
                inbound_count += 1;
            }
            if let Some(latency) = info.latency {
                avg_latency_ms += latency.as_millis() as f64;
                latency_count += 1;
            }
            if let Some(group) = &info.geo_group {
                geo_groups.insert(group.clone());
            }

            let last_seen_secs = now.duration_since(info.last_message_time).as_secs();
            peers_json_array.push(json!({
                "peer_id": info.peer_id.to_base58(),
                "ip": info.ip_addr.map(|ip| ip.to_string()),
                "inbound": info.inbound,
                "latency_ms": info.latency.map(|l| l.as_millis() as f64),
                "score": info.score,
                "last_seen_secs": last_seen_secs,
                "geo_group": info.geo_group,
            }));
        }

        if latency_count > 0 {
            avg_latency_ms /= latency_count as f64;
        }

        let connected = peers_json_array.len();

        json!({
            "total_peers": total_peers,
            "connected": connected,
            "inbound": inbound_count,
            "outbound": connected - inbound_count,
            "network_groups": geo_groups.len(),
            "avg_latency_ms": avg_latency_ms,
            "peers": peers_json_array,
        })
    }

    /// Get a summary of peer statistics
    pub fn peer_stats_summary(&self) -> String {
        let total_peers = self.peers.len();
        let connected = self.connected_peers.len();

        let mut inbound = 0;
        let mut outbound = 0;
        let mut avg_latency_ms = 0.0;
        let mut latency_count = 0;
        let mut geo_groups = HashSet::new();

        for info in self.peers.values() {
            if !info.connected {
                continue;
            }

            if info.inbound {
                inbound += 1;
            } else {
                outbound += 1;
            }

            if let Some(latency) = info.latency {
                avg_latency_ms += latency.as_millis() as f64;
                latency_count += 1;
            }

            if let Some(group) = &info.geo_group {
                geo_groups.insert(group.clone());
            }
        }

        if latency_count > 0 {
            avg_latency_ms /= latency_count as f64;
        }

        format!(
            "Peers: {}/{} connected ({} inbound, {} outbound), {} network groups, {:.2}ms avg latency",
            connected, total_peers, inbound, outbound, geo_groups.len(), avg_latency_ms
        )
    }

    /// Periodic maintenance task to update peer scores and evict peers if needed.
    /// Hands back the evicted peers so the caller can disconnect them.
    pub fn maintenance(&mut self) -> Vec<PeerId> {
        let now = Instant::now();
        let since_last_maintenance = now.duration_since(self.last_maintenance);
        self.last_maintenance = now;

        // Update scores based on idle time
        let penalties: Vec<(PeerId, f64)> = self
            .peers
            .iter()
            .filter(|(_, info)| info.connected)
            .map(|(id, info)| {
                // don't charge idle time the last run already counted
                let idle_time = now
                    .duration_since(info.last_message_time)
                    .min(since_last_maintenance);
                (*id, idle_time.as_secs() as f64 * self.idle_penalty)
            })
            .collect();
        let mut evicted: Vec<PeerId> = penalties
            .into_iter()
            .filter(|(id, penalty)| self.update_score(id, -penalty))
            .map(|(id, _)| id)
            .collect();

        // Evict peers if we're over the limit
        if self.connected_peers.len() > self.max_peers {
            let num_to_evict = self.connected_peers.len() - self.max_peers;
            let mut over_limit = self.get_eviction_candidates();
            over_limit.truncate(num_to_evict);

            for id in &over_limit {
                self.remove_peer(id);
            }
            evicted.extend(over_limit);
        }
        evicted
    }

    /// Update the peer's score due to an invalid bead from the peer.
    /// Returns true if the peer hit 0 and must be evicted.
    pub fn penalize_for_invalid_bead(&mut self, peer_id: &PeerId) -> bool {
        let Some(peer) = self.peers.get_mut(peer_id) else {
            return false;
        };
        let penalty = peer.score * peer.score_penalty_multiplier;
        peer.score_penalty_multiplier *= 2.0; // Double the penalty multiplier
        peer.last_message_time = Instant::now(); // Reset last message time
        self.update_score(peer_id, -penalty)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use libp2p::identity::Keypair;
    use std::net::{Ipv4Addr, Ipv6Addr};

    fn generate_peer_id() -> PeerId {
        let keypair = Keypair::generate_ed25519();
        PeerId::from(keypair.public())
    }

    #[test]
    fn test_add_remove_peer() {
        let mut manager = PeerManager::new(10);
        let peer_id = generate_peer_id();
        let ip = Some(IpAddr::V4(Ipv4Addr::new(192, 168, 1, 1)));

        manager.add_peer(peer_id, false, ip);
        assert_eq!(manager.num_connected_peers(), 1);

        manager.remove_peer(&peer_id);
        assert_eq!(manager.num_connected_peers(), 0);
    }

    #[test]
    fn test_geo_group_calculation() {
        let ipv4 = IpAddr::V4(Ipv4Addr::new(192, 168, 1, 1));
        let ipv6 = IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1));

        assert_eq!(PeerInfo::calculate_geo_group(ipv4), "v4-192.168");
        assert_eq!(PeerInfo::calculate_geo_group(ipv6), "v6-2001:db8");
    }

    #[test]
    fn test_peer_propagation_selection() {
        let mut manager = PeerManager::new(10);

        // Add peers with different geo groups
        let peer1 = generate_peer_id();
        let peer2 = generate_peer_id();
        let peer3 = generate_peer_id();

        manager.add_peer(
            peer1,
            false,
            Some(IpAddr::V4(Ipv4Addr::new(192, 168, 1, 1))),
        );
        manager.add_peer(
            peer2,
            false,
            Some(IpAddr::V4(Ipv4Addr::new(192, 168, 2, 1))),
        );
        manager.add_peer(peer3, false, Some(IpAddr::V4(Ipv4Addr::new(10, 0, 1, 1))));

        // Update scores
        manager.update_score(&peer1, 10.0);
        manager.update_score(&peer2, 5.0);
        manager.update_score(&peer3, 15.0);

        // Get top 2 peers for propagation
        let top_peers = manager.get_top_k_peers_for_propagation(2);
        assert_eq!(top_peers.len(), 2);

        // Should select peer3 (highest score) and either peer1 or peer2 (different geo group)
        assert!(top_peers.contains(&peer3));
    }

    #[test]
    fn test_pings_and_messages_do_not_raise_score() {
        let mut manager = PeerManager::new(10);
        let peer = generate_peer_id();
        manager.add_peer(peer, false, None);
        let initial = manager.peers[&peer].score;

        for _ in 0..1000 {
            manager.update_latency(&peer, Duration::from_millis(1));
            manager.mark_message(&peer);
        }
        assert_eq!(manager.peers[&peer].score, initial);
    }

    #[test]
    fn test_maintenance_evicts_stale_peer_over_limit() {
        let mut manager = PeerManager::new(1);
        let good = generate_peer_id();
        let bad = generate_peer_id();
        manager.add_peer(good, false, None);
        manager.add_peer(bad, false, None);
        manager.peers.get_mut(&bad).unwrap().last_message_time =
            Instant::now() - Duration::from_secs(301);

        assert_eq!(manager.maintenance(), vec![bad]);
        assert_eq!(manager.num_connected_peers(), 1);
        assert!(manager.peers[&good].connected);
        assert!(!manager.peers[&bad].connected);

        // under the limit now, nobody else goes
        assert!(manager.maintenance().is_empty());
    }

    #[test]
    fn test_idle_penalty_is_not_charged_twice() {
        let mut manager = PeerManager::new(10);
        let peer = generate_peer_id();
        manager.add_peer(peer, false, None);
        let start = manager.peers[&peer].score;
        let idle_since = Instant::now() - Duration::from_secs(60);
        manager.peers.get_mut(&peer).unwrap().last_message_time = idle_since;
        manager.last_maintenance = idle_since;

        manager.maintenance();
        let after_first = manager.peers[&peer].score;
        assert_eq!(start - after_first, 60.0 * manager.idle_penalty);

        // no time passed, so nothing new to charge
        manager.maintenance();
        assert_eq!(manager.peers[&peer].score, after_first);
    }

    #[test]
    fn test_score_hitting_zero_evicts_peer() {
        let mut manager = PeerManager::new(10);
        let peer = generate_peer_id();
        manager.add_peer(peer, false, None);

        assert!(!manager.update_score(&peer, -50.0));
        assert!(manager.update_score(&peer, -500.0));
        assert_eq!(manager.peers[&peer].score, 0.0);
        assert!(!manager.peers[&peer].connected);
        assert_eq!(manager.num_connected_peers(), 0);
    }

    #[test]
    fn test_invalid_bead_penalties_never_raise_score() {
        let mut manager = PeerManager::new(10);
        let peer = generate_peer_id();
        manager.add_peer(peer, false, None);

        let mut last = manager.peers[&peer].score;
        let mut evicted = false;
        for _ in 0..20 {
            evicted = manager.penalize_for_invalid_bead(&peer);
            let score = manager.peers[&peer].score;
            assert!(score <= last && score >= 0.0);
            last = score;
            if evicted {
                break;
            }
        }
        assert!(evicted);

        // a peer that comes back at 0 goes again on its next invalid bead
        manager.add_peer(peer, false, None);
        assert!(manager.penalize_for_invalid_bead(&peer));
    }
}
