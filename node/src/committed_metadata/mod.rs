use crate::utils::BeadHash;
use bitcoin::absolute::Time;
use bitcoin::consensus::encode::Decodable;
use bitcoin::consensus::encode::Encodable;
use bitcoin::consensus::encode::Error;
use bitcoin::consensus::encode::VarInt;
use bitcoin::io::{self, Read, Write};
use bitcoin::CompactTarget;
use bitcoin::PublicKey;
use bitcoin::Txid;
use serde::Deserialize;
use serde::Serialize;
use std::str::FromStr;

/// Longest `payout_address` a bead may carry.
///
/// BIP173 limits a bech32 address to 90 characters, and a base58 address is
/// shorter than that, so 90 covers every form a payout can legitimately take.
pub const MAX_PAYOUT_ADDRESS_LEN: usize = 90;

/// Longest `miner_ip` a bead may carry.
///
/// An IPv6 literal is at most 45 characters, and a bracketed literal with a
/// port adds eight more.
pub const MAX_MINER_IP_LEN: usize = 53;

/// Maximum number of `committed_transactions` a bead may carry.
///
/// Matches the spec's 2-5 committed transactions limit and the
/// `limit_committed_transactions` DB trigger. Fewer than 2 (including 0) is
/// permitted for genesis beads, regtest, or an empty mempool.
pub const MAX_COMMITTED_TRANSACTIONS: usize = 5;

/// Validates `committed_transactions` against the max-5 and no-duplicate
/// constraints enforced by the `CommittedTransactions` DB table.
pub fn validate_committed_transactions(txids: &[Txid]) -> Result<(), String> {
    if txids.len() > MAX_COMMITTED_TRANSACTIONS {
        return Err(format!(
            "committed_transactions exceeds maximum of {}",
            MAX_COMMITTED_TRANSACTIONS
        ));
    }
    for (i, txid) in txids.iter().enumerate() {
        if txids[..i].contains(txid) {
            return Err("committed_transactions contains duplicate txid".to_string());
        }
    }
    Ok(())
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq, Default)]
pub struct TimeVec(pub Vec<Time>);

impl Encodable for TimeVec {
    fn consensus_encode<W: Write + ?Sized>(&self, w: &mut W) -> Result<usize, io::Error> {
        let mut len = 0;
        len += (self.0.len() as u64).consensus_encode(w)?;
        for time in &self.0 {
            len += time.to_consensus_u32().consensus_encode(w)?;
        }
        Ok(len)
    }
}

impl Decodable for TimeVec {
    fn consensus_decode<R: Read + ?Sized>(r: &mut R) -> Result<Self, Error> {
        let len = u64::consensus_decode(r)?;
        let mut vec = Vec::with_capacity(len as usize);
        for _ in 0..len {
            let time_u32 = u32::consensus_decode(r)?;
            let time = Time::from_consensus(time_u32).map_err(|_| {
                Error::from(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid parent bead timestamp in TimeVec",
                ))
            })?;
            vec.push(time);
        }
        Ok(TimeVec(vec))
    }
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq, Default)]
pub struct TxIdVec(pub Vec<Txid>);
impl Encodable for TxIdVec {
    fn consensus_encode<W: Write + ?Sized>(&self, w: &mut W) -> Result<usize, io::Error> {
        let mut len = 0;
        len += (self.0.len() as u64).consensus_encode(w)?;
        for txid in &self.0 {
            len += txid.consensus_encode(w)?;
        }
        Ok(len)
    }
}
impl Decodable for TxIdVec {
    fn consensus_decode<R: Read + ?Sized>(r: &mut R) -> Result<Self, Error> {
        let len = u64::consensus_decode(r)?;
        let mut vec = Vec::with_capacity(len as usize);
        for _ in 0..len {
            vec.push(Txid::consensus_decode(r)?);
        }
        Ok(Self(vec))
    }
}

//Changing the existing atrributes type mapping for inherit implementation of serializable and
//deserializable trait
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CommittedMetadata {
    pub transaction_ids: TxIdVec,
    /// The 2-5 transactions a miner introduces to the committed mempool
    pub committed_transactions: TxIdVec,
    pub parents: Vec<BeadHash>,
    pub parent_bead_timestamps: TimeVec,
    pub payout_address: String,
    pub start_timestamp: Time,
    pub comm_pub_key: PublicKey,
    //minimum possible target > which will be the weak target
    pub min_target: CompactTarget,
    //the weaker target locally apart from mainnet target ranging between the mainnet target and
    //minimum possible target
    pub weak_target: CompactTarget,
    pub miner_ip: String,
}
impl Default for CommittedMetadata {
    fn default() -> Self {
        Self {
            transaction_ids: TxIdVec(Vec::new()),
            committed_transactions: TxIdVec(Vec::new()),
            parents: Vec::new(),
            parent_bead_timestamps: TimeVec(Vec::new()),
            payout_address: "bc1".to_string(),
            start_timestamp: Time::MIN,
            comm_pub_key: PublicKey::from_str(
                "020202020202020202020202020202020202020202020202020202020202020202",
            )
            .unwrap(),
            min_target: CompactTarget::from_consensus(486604799),
            weak_target: CompactTarget::from_consensus(486604799),
            miner_ip: "127.0.0.1".to_string(),
        }
    }
}
impl Encodable for CommittedMetadata {
    fn consensus_encode<W: Write + ?Sized>(&self, w: &mut W) -> Result<usize, io::Error> {
        let mut len = 0;
        len += self.transaction_ids.consensus_encode(w)?;
        len += self.committed_transactions.consensus_encode(w)?;
        len += self.parents.consensus_encode(w)?;
        len += self.parent_bead_timestamps.consensus_encode(w)?;
        len += self.payout_address.consensus_encode(w)?;
        len += self
            .start_timestamp
            .to_consensus_u32()
            .consensus_encode(w)?;
        let pubkey_bytes = self.comm_pub_key.to_bytes();
        len += pubkey_bytes.consensus_encode(w)?;
        len += self.min_target.consensus_encode(w)?;
        len += self.weak_target.consensus_encode(w)?;
        len += self.miner_ip.consensus_encode(w)?;
        Ok(len)
    }
}

/// Decodes a length-prefixed string, refusing a length above `max` before
/// any of its bytes are read.
fn decode_bounded_string<R: Read + ?Sized>(
    r: &mut R,
    max: usize,
    too_long: &'static str,
) -> Result<String, Error> {
    let len = VarInt::consensus_decode(r)?.0;
    if len > max as u64 {
        return Err(Error::from(io::Error::new(
            io::ErrorKind::InvalidData,
            too_long,
        )));
    }
    let mut bytes = vec![0u8; len as usize];
    r.read_exact(&mut bytes)?;
    String::from_utf8(bytes).map_err(|_| {
        Error::from(io::Error::new(
            io::ErrorKind::InvalidData,
            "string is not valid UTF-8",
        ))
    })
}

/// Decodes `committed_transactions`, refusing a length above
/// `MAX_COMMITTED_TRANSACTIONS` before allocating or reading any txids,
/// and rejecting duplicate txids.
fn decode_bounded_committed_transactions<R: Read + ?Sized>(r: &mut R) -> Result<TxIdVec, Error> {
    let len = u64::consensus_decode(r)?;
    if len > MAX_COMMITTED_TRANSACTIONS as u64 {
        return Err(Error::from(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "committed_transactions exceeds maximum of {}",
                MAX_COMMITTED_TRANSACTIONS
            ),
        )));
    }
    let mut vec = Vec::with_capacity(len as usize);
    for _ in 0..len {
        vec.push(Txid::consensus_decode(r)?);
    }
    validate_committed_transactions(&vec)
        .map_err(|msg| Error::from(io::Error::new(io::ErrorKind::InvalidData, msg)))?;
    Ok(TxIdVec(vec))
}

impl Decodable for CommittedMetadata {
    fn consensus_decode<R: Read + ?Sized>(r: &mut R) -> Result<Self, Error> {
        let transaction_ids = TxIdVec::consensus_decode(r)?;
        let committed_transactions = decode_bounded_committed_transactions(r)?;
        let parents = Vec::<BeadHash>::consensus_decode(r)?;
        let parent_bead_timestamps = TimeVec::consensus_decode(r)?;
        let payout_address = decode_bounded_string(
            r,
            MAX_PAYOUT_ADDRESS_LEN,
            "payout_address is longer than any address format",
        )?;
        let start_timestamp = Time::from_consensus(u32::consensus_decode(r)?).map_err(|_| {
            Error::from(io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid start_timestamp in CommittedMetadata",
            ))
        })?;
        let comm_pub_key =
            PublicKey::from_slice(&Vec::<u8>::consensus_decode(r)?).map_err(|_| {
                Error::from(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid comm_pub_key in CommittedMetadata",
                ))
            })?;
        let min_target = CompactTarget::consensus_decode(r)?;
        let weak_target = CompactTarget::consensus_decode(r)?;
        let miner_ip = decode_bounded_string(
            r,
            MAX_MINER_IP_LEN,
            "miner_ip is longer than an address and port",
        )?;
        Ok(CommittedMetadata {
            transaction_ids,
            committed_transactions,
            parents,
            parent_bead_timestamps,
            payout_address,
            start_timestamp,
            comm_pub_key,
            min_target,
            weak_target,
            miner_ip,
        })
    }
}

#[cfg(test)]
mod tests;
