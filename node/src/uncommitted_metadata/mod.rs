use crate::committed_metadata::decode_bounded_string;
use bitcoin::absolute::Time;
use bitcoin::consensus::encode::Decodable;
use bitcoin::consensus::encode::Encodable;
use bitcoin::consensus::encode::Error;
use bitcoin::ecdsa::Signature;
use bitcoin::io::{self, Read, Write};
use bitcoin::EcdsaSighashType;
use core::str::FromStr;
use serde::Deserialize;
use serde::Serialize;

/// Longest signature string a bead may carry.
///
/// A DER ECDSA signature is at most 72 bytes and the sighash type adds one, so
/// the hex form is at most 73 * 2 characters.
pub const MAX_SIGNATURE_STR_LEN: usize = 146;

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct UnCommittedMetadata {
    pub extra_nonce_1: u64,
    pub extra_nonce_2: u64,
    pub broadcast_timestamp: Time,
    pub signature: Signature,
}
impl Default for UnCommittedMetadata {
    fn default() -> Self {
        let hex = "3046022100839c1fbc5304de944f697c9f4b1d01d1faeba32d751c0f7acb21ac8a0f436a72022100e89bd46bb3a5a62adc679f659b7ce876d83ee297c7a5587b2011c4fcc72eab45";
        let default_sig = Signature {
            signature: bitcoin::secp256k1::ecdsa::Signature::from_str(hex).unwrap(),
            sighash_type: EcdsaSighashType::All,
        };
        Self {
            extra_nonce_1: 0,
            extra_nonce_2: 0,
            broadcast_timestamp: Time::MIN,
            signature: default_sig,
        }
    }
}
impl Encodable for UnCommittedMetadata {
    fn consensus_encode<W: Write + ?Sized>(&self, w: &mut W) -> Result<usize, io::Error> {
        let mut len = 0;
        len += self.extra_nonce_1.consensus_encode(w)?;
        len += self.extra_nonce_2.consensus_encode(w)?;
        len += self
            .broadcast_timestamp
            .to_consensus_u32()
            .consensus_encode(w)?;
        len += self.signature.to_string().consensus_encode(w)?;
        Ok(len)
    }
}

impl Decodable for UnCommittedMetadata {
    fn consensus_decode<R: Read + ?Sized>(r: &mut R) -> Result<Self, Error> {
        let extra_nonce_1 = u64::consensus_decode(r)?;
        let extra_nonce_2 = u64::consensus_decode(r)?;
        let broadcast_timestamp =
            Time::from_consensus(u32::consensus_decode(r)?).map_err(|_| {
                Error::from(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid broadcast_timestamp in UnCommittedMetadata",
                ))
            })?;
        let signature_str = decode_bounded_string(
            r,
            MAX_SIGNATURE_STR_LEN,
            "signature is longer than any DER signature",
        )?;
        let signature = Signature::from_str(&signature_str).map_err(|_| {
            Error::from(io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid signature in UnCommittedMetadata",
            ))
        })?;

        Ok(UnCommittedMetadata {
            extra_nonce_1,
            extra_nonce_2,
            broadcast_timestamp,
            signature,
        })
    }
}
