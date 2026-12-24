#![allow(non_snake_case)]
use crate::bead::Bead;
use crate::braid::Braid;
use crate::error::{BraidError, DBErrors};
use crate::utils::compute_block_hash;
use bitcoin::BlockHash;
pub mod audit_db_handlers;
pub mod db_handlers;
pub mod init_db;
#[derive(Debug, Clone)]
pub struct BeadInsertData {
    pub bead: Bead,
    /// Parent hash and the parent's start timestamp.
    pub parent_refs: Vec<(BlockHash, u32)>,
}

impl BeadInsertData {
    /// Resolves a bead into a [`BeadInsertData`] using the braid's index mapping.
    pub fn resolve(braid: &Braid, bead: &Bead) -> Result<Self, BraidError> {
        let bead_hash = braid.compute_bead_hash(bead);
        if !braid.bead_index_mapping.contains_key(&bead_hash) {
            return Err(BraidError::BeadNotIndexed { bead: bead_hash });
        }
        let parent_refs =
            bead.committed_metadata
                .parents
                .iter()
                .map(|parent_hash| {
                    let &parent_index = braid.bead_index_mapping.get(parent_hash).ok_or(
                        BraidError::MissingParent {
                            bead: bead_hash,
                            parent: *parent_hash,
                        },
                    )?;
                    Ok((
                        *parent_hash,
                        braid.beads[parent_index]
                            .committed_metadata
                            .start_timestamp
                            .to_consensus_u32(),
                    ))
                })
                .collect::<Result<_, BraidError>>()?;
        Ok(BeadInsertData {
            parent_refs,
            bead: bead.clone(),
        })
    }
    pub fn resolve_many<'a>(
        braid: &Braid,
        beads: impl IntoIterator<Item = &'a Bead>,
    ) -> Result<Vec<Self>, BraidError> {
        beads
            .into_iter()
            .map(|bead| Self::resolve(braid, bead))
            .collect()
    }
}

/// Resolves a newly-added bead and its promoted orphans against the braid index
/// for single bead insertion along with its if any resolved orphans.

pub async fn persist_added_bead<'a>(
    braid: &Braid,
    bead: &Bead,
    promoted_orphans: impl IntoIterator<Item = &'a Bead>,
    db_tx: &tokio::sync::mpsc::Sender<BraidpoolDBTypes>,
) -> Result<(), BraidError> {
    let bead_data = BeadInsertData::resolve(braid, bead)?;
    let removed_orphans = BeadInsertData::resolve_many(braid, promoted_orphans)?;
    if let Err(error) = db_tx
        .send(BraidpoolDBTypes::InsertTupleTypes {
            query: InsertTupleTypes::InsertBeadsBatch {
                beads: vec![bead_data],
                removed_orphans,
                ack: None,
            },
        })
        .await
    {
        tracing::error!(err = ?error.0, "Failed to send InsertBeadsBatch to DB handler");
        return Err(BraidError::PersistenceChannelClosed {
            bead: compute_block_hash(&bead.block_header, braid.network),
        });
    }
    Ok(())
}

/// Reports the final result of a DB write back to its sender.
pub type DbAck = tokio::sync::oneshot::Sender<Result<(), DBErrors>>;

#[derive(Debug)]
pub enum InsertTupleTypes {
    InsertBeadsBatch {
        beads: Vec<BeadInsertData>,
        removed_orphans: Vec<BeadInsertData>,
        ack: Option<DbAck>,
    },
}
#[derive(Debug)]
pub enum BraidpoolDBTypes {
    InsertTupleTypes { query: InsertTupleTypes },
}
