use crate::bead::Bead;
use crate::braid::{AddBeadStatus, Braid};
use crate::db::{BeadInsertData, BraidpoolDBTypes, DbAck, InsertTupleTypes};
use crate::debug;
use crate::error::BraidError;
use crate::warn;

/// Beads are resolved into [`BeadInsertData`] without re-referring to braid
/// for additional [`PeerManager`] updates such as peer_score.
#[derive(Debug, Default, Clone)]
pub struct IngestOutcome {
    /// Beads newly added to the braid, resolved for persistence being deterministic in nature.
    pub beads_to_persist: Vec<BeadInsertData>,
    /// Orphans promoted into the DAG by this batch order will remain
    /// according to deterministic order of parents being resolved.
    pub promoted_orphans: Vec<BeadInsertData>,
    /// Count of beads the braid rejected as invalid (for peer penalisation).
    /// however even if a single bead is rejected then it can be either already present
    /// or it can be non-extendable as being orphan bead any other reason should suffice
    /// for an error.
    pub invalid: usize,
    /// Count of beads that failed [`validate_bead`](crate::bead::validate::validate_bead).
    /// Kept apart from `invalid` because only bead sync penalizes these.
    pub failed_validation: usize,
    /// Count of beads newly added (for peer reward).
    pub added: usize,
}

impl IngestOutcome {
    /// Build the batch DB insert command for the persisted beads. Pass `ack` to
    /// be told the final insert result.
    pub fn into_db_command(self, ack: Option<DbAck>) -> Option<BraidpoolDBTypes> {
        if self.beads_to_persist.is_empty() {
            return None;
        }
        Some(BraidpoolDBTypes::InsertTupleTypes {
            query: InsertTupleTypes::InsertBeadsBatch {
                beads: self.beads_to_persist,
                removed_orphans: self.promoted_orphans,
                ack,
            },
        })
    }
}

/// Extend `braid` with a batch of `beads` during IBD, collecting what to persist
/// and the per-batch scoring counts for updating the `PeerManager` followed by
/// batched insertion into db instead of single insertion that will be formed as
/// and intermediate state in [`IngestOutcome`].
pub fn ingest_beads(braid: &mut Braid, beads: &[Bead]) -> Result<IngestOutcome, BraidError> {
    let mut outcome = IngestOutcome::default();
    for bead in beads {
        if braid
            .bead_index_mapping
            .contains_key(&braid.compute_bead_hash(bead))
        {
            debug!("Received a bead already present in DAG.");
            continue;
        }
        match braid.extend(bead) {
            AddBeadStatus::BeadAdded { promoted_orphans } => {
                outcome.added += 1;
                // Resolve against the braid now, while it is borrowable and the
                // bead is freshly indexed.
                outcome
                    .beads_to_persist
                    .push(BeadInsertData::resolve(braid, bead)?);
                outcome
                    .promoted_orphans
                    .extend(BeadInsertData::resolve_many(braid, &promoted_orphans)?);
            }
            AddBeadStatus::InvalidBead => outcome.invalid += 1,
            AddBeadStatus::FailedValidation(error) => {
                warn!(error = %error, "Dropping bead that failed validation");
                outcome.failed_validation += 1;
            }
            AddBeadStatus::DagAlreadyContainsBead => {
                debug!("Received a bead already present in DAG.");
            }
            AddBeadStatus::ParentsNotYetReceived => {
                debug!("Received an orphan bead.");
            }
        }
    }
    Ok(outcome)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::PoolNetwork;
    use crate::utils::create_test_bead;

    #[test]
    fn a_bead_failing_validation_is_counted_apart_from_invalid_beads() {
        let mut braid = Braid::new(vec![create_test_bead(1, None)], PoolNetwork::Cpunet);
        let mut bead = create_test_bead(2, None);
        bead.committed_metadata.weak_target = bitcoin::CompactTarget::from_consensus(0x2100ffff);

        let outcome = ingest_beads(&mut braid, &[bead]).unwrap();

        assert_eq!(outcome.failed_validation, 1);
        assert_eq!(outcome.invalid, 0);
        assert_eq!(outcome.added, 0);
        assert!(outcome.beads_to_persist.is_empty());
    }
}
