//! Checks applied to beads received from peers or RPC before they enter the braid.
//!
//! Timestamp values never order or weigh beads. The only timestamp rule is structural, each
//! parent timestamp must equal that parent's own `start_timestamp` (`Braid::check_parent_timestamps`).

use std::cmp::Ordering;

use bitcoin::{CompactTarget, Target};

use crate::bead::Bead;
use crate::config::PoolNetwork;
use crate::error::BeadValidationError;
use crate::PLACEHOLDER_WEAK_TARGET;

/// Checks a received bead before it is added to the braid.
///
/// The bead's `weak_target` must be no easier than [`PLACEHOLDER_WEAK_TARGET`] (the lowest
/// difficulty allowed for now), and the header hash, under `network`'s rules, must meet it. Parents
/// must be unique and in strictly ascending hash order, and
/// `parent_bead_timestamps` must have one entry per parent.
///
/// # Arguments
/// * `bead` - The bead received from anywhere (such as gossip, bead-sync, or `addbead`).
/// * `network` - Network whose block-hash rules apply.
///
/// # Returns
/// `Ok(())` when every check passes.
///
/// # Errors
/// [`BeadValidationError`] when any check fails. The caller must drop the bead
/// without parking it or persisting it.
pub fn validate_bead(bead: &Bead, network: PoolNetwork) -> Result<(), BeadValidationError> {
    let header = &bead.block_header;
    let target = Target::from_compact(bead.committed_metadata.weak_target);
    // `weak_target` is self-declared, so bound it: no easier than the lowest difficulty the
    // network allows. Without this, a bead could claim the maximum target and need no work.
    if target > Target::from_compact(CompactTarget::from_consensus(PLACEHOLDER_WEAK_TARGET)) {
        return Err(BeadValidationError::WeakTargetTooEasy);
    }
    if !target.is_met_by(network.block_hash(header)) {
        return Err(BeadValidationError::InsufficientProofOfWork);
    }

    // Producers sort parents by hash before broadcasting (`propagate_valid_bead`,
    // the audit path in `stratum`), so the canonical layout is strictly ascending.
    let parents = &bead.committed_metadata.parents;
    for pair in parents.windows(2) {
        match pair[0].cmp(&pair[1]) {
            Ordering::Less => {}
            Ordering::Equal => return Err(BeadValidationError::DuplicateParents),
            Ordering::Greater => return Err(BeadValidationError::ParentsNotSorted),
        }
    }

    let timestamps = bead.committed_metadata.parent_bead_timestamps.0.len();
    if timestamps != parents.len() {
        return Err(BeadValidationError::ParentTimestampCountMismatch {
            parents: parents.len(),
            timestamps,
        });
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::utils::create_test_bead;
    use bitcoin::BlockHash;

    fn assert_variant(result: Result<(), BeadValidationError>, expected: &BeadValidationError) {
        match result {
            Err(error) => assert_eq!(&error, expected),
            Ok(()) => panic!("expected {expected}, validation succeeded"),
        }
    }

    #[test]
    fn validate_bead_accepts_a_bead_with_real_proof_of_work() {
        let bead = create_test_bead(1, None);
        assert!(validate_bead(&bead, PoolNetwork::Cpunet).is_ok());
    }

    #[test]
    fn validate_bead_rejects_missing_proof_of_work() {
        let mut bead = create_test_bead(1, None);
        bead.block_header.bits = CompactTarget::from_consensus(0x03000001);
        assert_variant(
            validate_bead(&bead, PoolNetwork::Cpunet),
            &BeadValidationError::InsufficientProofOfWork,
        );
    }

    #[test]
    fn validate_bead_rejects_weak_target_easier_than_minimum() {
        let mut bead = create_test_bead(1, None);
        // 0xffff << 240: a valid compact target above the minimum, so any hash would meet it.
        let too_easy = CompactTarget::from_consensus(0x2100ffff);
        assert!(
            Target::from_compact(too_easy)
                > Target::from_compact(CompactTarget::from_consensus(PLACEHOLDER_WEAK_TARGET)),
            "fixture must be easier than the floor"
        );
        bead.committed_metadata.weak_target = too_easy;
        assert_variant(
            validate_bead(&bead, PoolNetwork::Cpunet),
            &BeadValidationError::WeakTargetTooEasy,
        );
    }

    #[test]
    fn validate_bead_accepts_weak_target_at_the_minimum() {
        let mut bead = create_test_bead(1, None);
        bead.committed_metadata.weak_target =
            CompactTarget::from_consensus(PLACEHOLDER_WEAK_TARGET);
        assert!(validate_bead(&bead, PoolNetwork::Cpunet).is_ok());
    }

    #[test]
    fn validate_bead_rejects_duplicate_parents() {
        let parent = create_test_bead(1, None);
        let parent_hash = PoolNetwork::Cpunet.block_hash(&parent.block_header);
        let mut bead = create_test_bead(2, Some(parent_hash));
        let timestamp = bead.committed_metadata.parent_bead_timestamps.0[0];
        bead.committed_metadata.parents.push(parent_hash);
        bead.committed_metadata
            .parent_bead_timestamps
            .0
            .push(timestamp);

        assert_variant(
            validate_bead(&bead, PoolNetwork::Cpunet),
            &BeadValidationError::DuplicateParents,
        );
    }

    /// Two parent hashes, plus a child of both with a timestamp per parent.
    fn child_of_two() -> (BlockHash, BlockHash, Bead) {
        let first = PoolNetwork::Cpunet.block_hash(&create_test_bead(1, None).block_header);
        let second = PoolNetwork::Cpunet.block_hash(&create_test_bead(2, None).block_header);
        let (low, high) = if first < second {
            (first, second)
        } else {
            (second, first)
        };
        let mut child = create_test_bead(3, Some(low));
        let timestamp = child.committed_metadata.parent_bead_timestamps.0[0];
        child
            .committed_metadata
            .parent_bead_timestamps
            .0
            .push(timestamp);
        (low, high, child)
    }

    #[test]
    fn validate_bead_accepts_parents_in_ascending_order() {
        let (low, high, mut child) = child_of_two();
        child.committed_metadata.parents = vec![low, high];
        assert!(validate_bead(&child, PoolNetwork::Cpunet).is_ok());
    }

    #[test]
    fn validate_bead_rejects_parents_out_of_order() {
        let (low, high, mut child) = child_of_two();
        child.committed_metadata.parents = vec![high, low];
        assert_variant(
            validate_bead(&child, PoolNetwork::Cpunet),
            &BeadValidationError::ParentsNotSorted,
        );
    }

    #[test]
    fn validate_bead_rejects_parent_timestamp_count_mismatch() {
        let parent = create_test_bead(1, None);
        let parent_hash = PoolNetwork::Cpunet.block_hash(&parent.block_header);
        let mut bead = create_test_bead(2, Some(parent_hash));
        bead.committed_metadata.parent_bead_timestamps.0.clear();

        assert_variant(
            validate_bead(&bead, PoolNetwork::Cpunet),
            &BeadValidationError::ParentTimestampCountMismatch {
                parents: 1,
                timestamps: 0,
            },
        );
    }
}
