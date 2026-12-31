use super::cap_sync_response;
use super::check_bounded;
use super::read_bounded;
use super::Bead;
use super::BeadCodec;
use super::BeadHash;
use super::BeadHashes;
use super::BeadRequest;
use super::BeadResponse;
use super::BeadSyncError;
use super::Beads;
use super::CommittedMetadata;
use super::UnCommittedMetadata;
use super::MAX_BEADS_PER_SYNC_RESPONSE;
use super::MAX_BEAD_HASHES_PER_MESSAGE;
use super::MAX_BEAD_SYNC_REQUEST_BYTES;
use super::MAX_BEAD_SYNC_RESPONSE_BYTES;
use crate::committed_metadata::TimeVec;
use crate::config::PoolNetwork;
use crate::utils::compute_block_hash;
use crate::utils::create_test_bead;
use crate::utils::test_utils::test_utility_functions::emit_bead;
use crate::utils::test_utils::test_utility_functions::*;
use bitcoin::absolute::Time;
use bitcoin::consensus::encode::deserialize;
use bitcoin::consensus::encode::Decodable;
use bitcoin::consensus::encode::Encodable;
use bitcoin::consensus::encode::Error as DeserializeError;
use bitcoin::consensus::serialize;
use bitcoin::ecdsa::Signature;
use bitcoin::hashes::Hash;
use bitcoin::secp256k1;
use bitcoin::BlockHash;
use bitcoin::CompactTarget;
use bitcoin::EcdsaSighashType;
use bitcoin::TxMerkleNode;
use bitcoin::Txid;
use bitcoin::{block::Header as BlockHeader, block::Version as BlockVersion};
use futures::executor::block_on;
use libp2p::request_response::Codec;
use std::io::Cursor;
use std::io::ErrorKind;
use std::str::FromStr;
#[test]

fn test_serialized_committed_metadata() {
    let _address = String::from("127.0.0.1:8000");
    let public_key = "020202020202020202020202020202020202020202020202020202020202020202"
        .parse::<bitcoin::PublicKey>()
        .unwrap();
    let socket = String::from("127.0.0.1");
    let time_val = Time::from_consensus(1653195600).unwrap();
    let parent_hash_set: Vec<BlockHash> = Vec::new();
    let time_hash_set = TimeVec(Vec::new());
    let weak_target = CompactTarget::from_unprefixed_hex("1d00ffff").unwrap();
    let min_target = CompactTarget::from_unprefixed_hex("1d00ffff").unwrap();
    let test_committed_metadata = TestCommittedMetadataBuilder::new()
        .comm_pub_key(public_key)
        .miner_ip(socket)
        .start_timestamp(time_val)
        .parents(parent_hash_set)
        .parent_bead_timestamps(time_hash_set)
        .payout_address(_address)
        .transactions(vec![])
        .min_target(min_target)
        .weak_target(weak_target)
        .build();
    let serialized_val = serialize(&test_committed_metadata);
    let deserialized_result: Result<CommittedMetadata, DeserializeError> =
        deserialize(&serialized_val);
    let deserialized_test = match deserialized_result {
        Ok(val) => val,
        Err(error) => {
            panic!(
                "An error occurred while deserializaing committed metadata {:?}",
                error
            );
        }
    };
    assert_eq!(deserialized_test, test_committed_metadata);
}
#[test]

fn test_serialized_uncommitted_metadata() {
    let hex = "3046022100839c1fbc5304de944f697c9f4b1d01d1faeba32d751c0f7acb21ac8a0f436a72022100e89bd46bb3a5a62adc679f659b7ce876d83ee297c7a5587b2011c4fcc72eab45";
    let sig = Signature {
        signature: secp256k1::ecdsa::Signature::from_str(hex).unwrap(),
        sighash_type: EcdsaSighashType::All,
    };
    let time_val = Time::from_consensus(1653195600).unwrap();
    let extra_nonce: u64 = 42;
    let test_uncommitted_metadata = TestUnCommittedMetadataBuilder::new()
        .broadcast_timestamp(time_val)
        .extra_nonce(extra_nonce, extra_nonce)
        .signature(sig)
        .build();
    let serialized_val = serialize(&test_uncommitted_metadata);

    let deserialized_result: Result<UnCommittedMetadata, DeserializeError> =
        deserialize(&serialized_val);
    let deserialized_test = match deserialized_result {
        Ok(val) => val,
        Err(error) => {
            panic!(
                "An error occurred while deserializaing uncommitted metadata {:?}",
                error
            );
        }
    };
    assert_eq!(deserialized_test, test_uncommitted_metadata);
}
#[test]

fn test_serialized_bead() {
    let _address = String::from("127.0.0.1:8000");
    let public_key = "020202020202020202020202020202020202020202020202020202020202020202"
        .parse::<bitcoin::PublicKey>()
        .unwrap();
    let socket = String::from("127.0.0.1");
    let time_hash_set = TimeVec(Vec::new());
    let parent_hash_set: Vec<BlockHash> = Vec::new();
    //Adding test txid
    let test_txid =
        Txid::from_str("8df401c7580ea2491d88d936ed0e16f3e6ea6c3d69eb9d9cf27652696a559e24").unwrap();
    let weak_target = CompactTarget::from_consensus(32);
    let min_target = CompactTarget::from_consensus(1);
    let time_val = Time::from_consensus(1653195600).unwrap();
    let test_committed_metadata = TestCommittedMetadataBuilder::new()
        .comm_pub_key(public_key)
        .miner_ip(socket)
        .start_timestamp(time_val)
        .parents(parent_hash_set)
        .parent_bead_timestamps(time_hash_set)
        .payout_address(_address)
        .min_target(min_target)
        .weak_target(weak_target)
        .transactions(vec![test_txid])
        .build();
    let extra_nonce: u64 = 42;
    let hex = "3046022100839c1fbc5304de944f697c9f4b1d01d1faeba32d751c0f7acb21ac8a0f436a72022100e89bd46bb3a5a62adc679f659b7ce876d83ee297c7a5587b2011c4fcc72eab45";
    let sig = Signature {
        signature: secp256k1::ecdsa::Signature::from_str(hex).unwrap(),
        sighash_type: EcdsaSighashType::All,
    };
    let test_uncommitted_metadata = TestUnCommittedMetadataBuilder::new()
        .broadcast_timestamp(time_val)
        .extra_nonce(extra_nonce, extra_nonce)
        .signature(sig)
        .build();
    let test_bytes: [u8; 32] = [0u8; 32];
    let test_block_header = BlockHeader {
        version: BlockVersion::TWO,
        prev_blockhash: BlockHash::from_byte_array(test_bytes),
        bits: CompactTarget::from_consensus(32),
        nonce: 1,
        time: 8328429,
        merkle_root: TxMerkleNode::from_byte_array(test_bytes),
    };
    let test_bead = TestBeadBuilder::new()
        .block_header(test_block_header)
        .committed_metadata(test_committed_metadata)
        .uncommitted_metadata(test_uncommitted_metadata)
        .build();
    let serialized_val = serialize(&test_bead);
    let deserialized_result: Result<Bead, DeserializeError> = deserialize(&serialized_val);
    let deserialized_bead = match deserialized_result {
        Ok(val) => val,
        Err(error) => {
            panic!("An error occurred while deserializaing bead {:?}", error);
        }
    };
    println!("{:?}  ", deserialized_bead);
    assert_eq!(deserialized_bead, test_bead);
}

#[test]
fn test_bead_request_serialization() {
    let request = BeadRequest::GetBeads(vec![BeadHash::from_byte_array([0u8; 32])].into());
    let mut buffer = Vec::new();
    request.consensus_encode(&mut buffer).unwrap();

    let decoded = BeadRequest::consensus_decode(&mut buffer.as_slice()).unwrap();
    assert_eq!(request, decoded);
}

#[test]
fn test_bead_response_serialization() {
    let _address = String::from("127.0.0.1:8000");
    let public_key = "020202020202020202020202020202020202020202020202020202020202020202"
        .parse::<bitcoin::PublicKey>()
        .unwrap();
    let socket = String::from("127.0.0.1");
    let time_hash_set = TimeVec(Vec::new());
    let parent_hash_set: Vec<BlockHash> = Vec::new();
    let weak_target = CompactTarget::from_unprefixed_hex("1d00ffff").unwrap();
    let min_target = CompactTarget::from_unprefixed_hex("1d00ffff").unwrap();
    let time_val = Time::from_consensus(1653195600).unwrap();
    let test_committed_metadata = TestCommittedMetadataBuilder::new()
        .comm_pub_key(public_key)
        .miner_ip(socket)
        .start_timestamp(time_val)
        .parents(parent_hash_set)
        .parent_bead_timestamps(time_hash_set)
        .payout_address(_address)
        .min_target(min_target)
        .weak_target(weak_target)
        .transactions(vec![])
        .build();
    let extra_nonce: u64 = 42;
    let hex = "3046022100839c1fbc5304de944f697c9f4b1d01d1faeba32d751c0f7acb21ac8a0f436a72022100e89bd46bb3a5a62adc679f659b7ce876d83ee297c7a5587b2011c4fcc72eab45";
    let sig = Signature {
        signature: secp256k1::ecdsa::Signature::from_str(hex).unwrap(),
        sighash_type: EcdsaSighashType::All,
    };
    let test_uncommitted_metadata = TestUnCommittedMetadataBuilder::new()
        .broadcast_timestamp(time_val)
        .extra_nonce(extra_nonce, extra_nonce)
        .signature(sig)
        .build();
    let test_bytes: [u8; 32] = [0u8; 32];
    let test_block_header = BlockHeader {
        version: BlockVersion::TWO,
        prev_blockhash: BlockHash::from_byte_array(test_bytes),
        bits: CompactTarget::from_consensus(32),
        nonce: 1,
        time: 8328429,
        merkle_root: TxMerkleNode::from_byte_array(test_bytes),
    };
    let test_bead = TestBeadBuilder::new()
        .block_header(test_block_header)
        .committed_metadata(test_committed_metadata)
        .uncommitted_metadata(test_uncommitted_metadata)
        .build();
    let response = BeadResponse::Beads(Beads(vec![test_bead]));
    let mut buffer = Vec::new();
    response.consensus_encode(&mut buffer).unwrap();
    let decoded = BeadResponse::consensus_decode(&mut buffer.as_slice()).unwrap();
    assert_eq!(response, decoded);
}

#[test]
fn test_codec_request_roundtrip() {
    let mut codec = BeadCodec::default();
    let request = BeadRequest::GetTips;

    // Serialize
    let mut buffer = Vec::new();
    request.consensus_encode(&mut buffer).unwrap();
    let io = Cursor::new(buffer);

    // Deserialize
    let protocol = libp2p::StreamProtocol::new("/braidpool/1.0.0");
    let decoded_request =
        block_on(codec.read_request(&protocol, &mut futures::io::AllowStdIo::new(io))).unwrap();
    assert_eq!(request, decoded_request);
}

#[test]
fn test_codec_response_roundtrip() {
    let mut codec = BeadCodec::default();
    let response = BeadResponse::Tips(BeadHashes(vec![
        BeadHash::from_byte_array([
            3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 1, 24, 12, 14, 35, 35, 34, 3, 42, 32, 32, 32,
            32, 4, 32, 24, 5, 12, 1,
        ]),
        BeadHash::from_byte_array([
            1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 2,
            3, 4, 5,
        ]),
    ]));

    // Serialize
    let mut buffer = Vec::new();
    response.consensus_encode(&mut buffer).unwrap();
    let io = Cursor::new(buffer);
    // Deserialize
    let protocol = libp2p::StreamProtocol::new("/braidpool/1.0.0");
    let decoded_response =
        block_on(codec.read_response(&protocol, &mut futures::io::AllowStdIo::new(io))).unwrap();
    assert_eq!(response, decoded_response);
}

#[test]
fn test_read_bounded_rejects_only_streams_over_max() {
    let read = |bytes: Vec<u8>, max: u64| {
        block_on(read_bounded(
            &mut futures::io::AllowStdIo::new(Cursor::new(bytes)),
            max,
        ))
    };

    assert_eq!(read(vec![0u8; 3], 4).unwrap().len(), 3);
    assert_eq!(read(vec![0u8; 4], 4).unwrap().len(), 4);
    let err = read(vec![0u8; 5], 4).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
}

#[test]
fn test_codec_request_over_cap_is_rejected_even_if_prefix_decodes() {
    // A valid GetTips is one byte; pad the stream past the cap. Plain
    // truncation would decode the prefix and accept it; the bounded read
    // must reject on size instead.
    let mut codec = BeadCodec::default();
    let mut buffer = Vec::new();
    BeadRequest::GetTips.consensus_encode(&mut buffer).unwrap();
    buffer.resize(MAX_BEAD_SYNC_REQUEST_BYTES as usize + 1, 0);

    let protocol = libp2p::StreamProtocol::new("/braidpool/1.0.0");
    let err = block_on(codec.read_request(
        &protocol,
        &mut futures::io::AllowStdIo::new(Cursor::new(buffer)),
    ))
    .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
}

#[test]
fn test_get_beads_after_serialization() {
    let mut codec = BeadCodec::default();
    let request =
        BeadRequest::GetBeadsAfter(BeadHashes(vec![BeadHash::from_byte_array([0u8; 32])]));

    // Serialize
    let mut buffer = Vec::new();
    request.consensus_encode(&mut buffer).unwrap();
    let io = Cursor::new(buffer);

    // Deserialize
    let protocol = libp2p::StreamProtocol::new("/braidpool/1.0.0");
    let decoded_request =
        block_on(codec.read_request(&protocol, &mut futures::io::AllowStdIo::new(io))).unwrap();
    assert_eq!(request, decoded_request);
}

// test codec for all bead request types
#[test]
fn test_bead_request_codec() {
    let mut codec = BeadCodec::default();

    for request in vec![
        BeadRequest::GetTips,
        BeadRequest::GetBeads(BeadHashes(Vec::from([BeadHash::from_byte_array(
            [0u8; 32],
        )]))),
        BeadRequest::GetGenesis,
        BeadRequest::GetAllBeads,
        BeadRequest::GetBeadsAfter(BeadHashes(vec![BeadHash::from_byte_array([0u8; 32])])),
    ] {
        // Serialize
        let mut buffer = Vec::new();
        request.consensus_encode(&mut buffer).unwrap();
        let io = Cursor::new(buffer);

        // Deserialize
        let protocol = libp2p::StreamProtocol::new("/braidpool/1.0.0");
        let decoded_request =
            block_on(codec.read_request(&protocol, &mut futures::io::AllowStdIo::new(io))).unwrap();
        assert_eq!(request, decoded_request);
    }
}

#[test]
fn test_bead_response_codec() {
    let mut codec = BeadCodec::default();

    // Create test bead for responses that need beads
    let test_bead = create_test_bead(1, None);
    let test_hash = BeadHash::from_byte_array([1u8; 32]);
    let test_hash2 = BeadHash::from_byte_array([2u8; 32]);

    // Test all BeadResponse variants
    let responses = vec![
        BeadResponse::Beads(Beads(vec![test_bead.clone()])),
        BeadResponse::Tips(BeadHashes(vec![test_hash, test_hash2])),
        BeadResponse::Genesis(BeadHashes(vec![test_hash])),
        BeadResponse::GetAllBeads(Beads(vec![test_bead.clone(), test_bead.clone()])),
        BeadResponse::GetBeadsAfter(BeadHashes(vec![compute_block_hash(
            &test_bead.block_header,
            PoolNetwork::Cpunet,
        )])),
        BeadResponse::Error(BeadSyncError::GenesisMismatch),
        BeadResponse::Error(BeadSyncError::BeadHashNotFound),
    ];

    for response in responses {
        // Serialize
        let mut buffer = Vec::new();
        response.consensus_encode(&mut buffer).unwrap();
        let io = Cursor::new(buffer);

        // Deserialize
        let protocol = libp2p::StreamProtocol::new("/braidpool/1.0.0");
        let decoded_response =
            block_on(codec.read_response(&protocol, &mut futures::io::AllowStdIo::new(io)))
                .unwrap();
        assert_eq!(response, decoded_response);
    }
}

#[test]
fn test_bead_sync_error_codec() {
    // Test BeadSyncError encoding/decoding directly (not through codec)
    let errors = vec![
        BeadSyncError::GenesisMismatch,
        BeadSyncError::BeadHashNotFound,
    ];

    for error in errors {
        // Serialize
        let mut buffer = Vec::new();
        error.consensus_encode(&mut buffer).unwrap();

        // Deserialize
        let mut cursor = Cursor::new(buffer);
        let decoded_error = BeadSyncError::consensus_decode(&mut cursor).unwrap();
        assert_eq!(error, decoded_error);
    }

    // Test invalid error type decoding
    let mut invalid_buffer = Vec::new();
    255u8.consensus_encode(&mut invalid_buffer).unwrap(); // Invalid error type
    let mut cursor = Cursor::new(invalid_buffer);
    let result = BeadSyncError::consensus_decode(&mut cursor);
    assert!(result.is_err(), "Should fail to decode invalid error type");
}

#[test]
fn test_write_request_over_cap_is_refused() {
    // The reader rejects anything over the cap, so the writer must not emit it:
    // the peer would otherwise see an unexplained decode failure.
    assert!(check_bounded(
        &vec![0u8; MAX_BEAD_SYNC_REQUEST_BYTES as usize],
        MAX_BEAD_SYNC_REQUEST_BYTES
    )
    .is_ok());

    let err = check_bounded(
        &vec![0u8; MAX_BEAD_SYNC_REQUEST_BYTES as usize + 1],
        MAX_BEAD_SYNC_REQUEST_BYTES,
    )
    .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
}

#[test]
fn test_cap_sync_response_trims_to_the_batch_size() {
    let bead = emit_bead();
    let mut beads = vec![bead.clone(); MAX_BEADS_PER_SYNC_RESPONSE + 3];

    let dropped = cap_sync_response(&mut beads);

    assert_eq!(dropped, 3);
    assert_eq!(beads.len(), MAX_BEADS_PER_SYNC_RESPONSE);
    assert_eq!(beads[0], bead);
}

#[test]
fn test_cap_sync_response_leaves_a_response_within_the_cap_alone() {
    let mut beads = vec![emit_bead(), emit_bead()];
    let before = beads.clone();

    assert_eq!(cap_sync_response(&mut beads), 0);
    assert_eq!(beads, before);

    let mut empty: Vec<Bead> = Vec::new();
    assert_eq!(cap_sync_response(&mut empty), 0);
    assert!(empty.is_empty());
}

#[test]
fn test_a_capped_response_encodes_within_the_byte_cap() {
    // The two caps have to agree: a response the sender is allowed to build has
    // to be one the reader is allowed to accept, or honest sync stalls.
    let mut beads = vec![emit_bead(); MAX_BEADS_PER_SYNC_RESPONSE + 10];
    cap_sync_response(&mut beads);

    let mut buffer = Vec::new();
    BeadResponse::Beads(Beads(beads))
        .consensus_encode(&mut buffer)
        .expect("a capped response encodes");

    assert!(
        buffer.len() as u64 <= MAX_BEAD_SYNC_RESPONSE_BYTES,
        "a capped response is {} bytes, over the {} byte cap the reader enforces",
        buffer.len(),
        MAX_BEAD_SYNC_RESPONSE_BYTES
    );
}

/// A sender picks the element count on the wire, and the decode loop reads that
/// many. A byte cap on the whole message does not bound it, because small
/// elements fit in huge numbers, so the count itself has to be refused.
#[test]
fn test_beads_length_over_the_cap_is_refused_before_reading() {
    use bitcoin::consensus::encode::{deserialize, VarInt};

    let mut bytes = Vec::new();
    VarInt((MAX_BEADS_PER_SYNC_RESPONSE + 1) as u64)
        .consensus_encode(&mut bytes)
        .unwrap();
    // Nothing follows the length: a decoder that trusted it would run out of
    // input, and one that checks it first refuses without reading an element.
    let err = deserialize::<Beads>(&bytes).expect_err("an over-long count must not decode");
    assert!(
        format!("{err:?}").contains("length exceeds the protocol maximum"),
        "refused for the wrong reason: {err:?}"
    );

    let mut at_cap = Vec::new();
    VarInt(MAX_BEADS_PER_SYNC_RESPONSE as u64)
        .consensus_encode(&mut at_cap)
        .unwrap();
    let err = deserialize::<Beads>(&at_cap).expect_err("no elements follow, so this still fails");
    assert!(
        !format!("{err:?}").contains("length exceeds the protocol maximum"),
        "a count at the cap must be allowed through to the element reads: {err:?}"
    );
}

#[test]
fn test_bead_hashes_length_over_the_cap_is_refused() {
    use bitcoin::consensus::encode::{deserialize, VarInt};

    let mut bytes = Vec::new();
    VarInt((MAX_BEAD_HASHES_PER_MESSAGE + 1) as u64)
        .consensus_encode(&mut bytes)
        .unwrap();
    let err = deserialize::<BeadHashes>(&bytes).expect_err("an over-long count must not decode");
    assert!(
        format!("{err:?}").contains("length exceeds the protocol maximum"),
        "refused for the wrong reason: {err:?}"
    );
}

#[test]
fn test_a_full_hash_page_still_decodes() {
    use crate::sync::IBD_HASH_PAGE_MAX;

    // `GetBeadsAfter` answers with up to a page of hashes, and all of it must decode.
    let page = BeadHashes(vec![
        BeadHash::from_byte_array([0u8; 32]);
        IBD_HASH_PAGE_MAX
    ]);
    let hashes = deserialize::<BeadHashes>(&serialize(&page)).expect("a full page must decode");
    assert_eq!(hashes, page);
}

#[test]
fn test_codec_does_not_write_a_request_over_the_cap() {
    let hashes =
        vec![BeadHash::from_byte_array([0u8; 32]); MAX_BEAD_SYNC_REQUEST_BYTES as usize / 32];
    let protocol = libp2p::StreamProtocol::new("/braidpool/1.0.0");
    let mut written = futures::io::Cursor::new(Vec::new());

    let err = block_on(BeadCodec::default().write_request(
        &protocol,
        &mut written,
        BeadRequest::GetBeads(BeadHashes(hashes)),
    ))
    .expect_err("a request over the cap must not be sent");

    assert_eq!(err.kind(), ErrorKind::InvalidData);
    assert!(
        written.into_inner().is_empty(),
        "nothing may reach the wire"
    );
}

#[test]
fn test_cap_sync_response_caps_a_repeated_hash() {
    // One known hash repeated is a cheap request for many copies of a bead.
    let mut hashes = vec![BeadHash::from_byte_array([7u8; 32]); MAX_BEADS_PER_SYNC_RESPONSE * 2];
    assert_eq!(cap_sync_response(&mut hashes), MAX_BEADS_PER_SYNC_RESPONSE);
    assert_eq!(hashes.len(), MAX_BEADS_PER_SYNC_RESPONSE);
}

fn maximal_bead() -> Bead {
    use crate::committed_metadata::{
        MAX_MINER_IP_LEN, MAX_PARENTS_PER_BEAD, MAX_PAYOUT_ADDRESS_LEN, MAX_TXIDS_PER_BEAD,
    };

    let mut bead = emit_bead();
    // The default signature is a 72-byte DER signature, the longest there is.
    bead.uncommitted_metadata = UnCommittedMetadata::default();
    let base = bead.committed_metadata.clone();
    bead.committed_metadata = CommittedMetadata {
        transaction_ids: crate::committed_metadata::TxIdVec(vec![
            Txid::all_zeros();
            MAX_TXIDS_PER_BEAD
        ]),
        parents: vec![BlockHash::all_zeros(); MAX_PARENTS_PER_BEAD],
        parent_bead_timestamps: TimeVec(vec![Time::MIN; MAX_PARENTS_PER_BEAD]),
        payout_address: "b".repeat(MAX_PAYOUT_ADDRESS_LEN),
        miner_ip: "1".repeat(MAX_MINER_IP_LEN),
        comm_pub_key: bitcoin::PublicKey::new_uncompressed(base.comm_pub_key.inner),
        ..base
    };
    bead
}

#[test]
fn test_a_maximal_honest_bead_fits_max_bead_size() {
    use super::MAX_BEAD_SIZE;

    let bead = maximal_bead();
    let bytes = serialize(&bead);

    assert_eq!(bytes.len() as u64, MAX_BEAD_SIZE);
    assert_eq!(deserialize::<Bead>(&bytes).unwrap(), bead);
}

#[test]
fn test_per_bead_counts_over_the_cap_are_refused_before_reading() {
    use crate::committed_metadata::{MAX_PARENTS_PER_BEAD, MAX_TXIDS_PER_BEAD};
    use bitcoin::consensus::encode::VarInt;

    let refused = |err: DeserializeError| matches!(err, DeserializeError::Io(ref e) if e.kind() == bitcoin::io::ErrorKind::InvalidData);

    // Nothing follows the count, so a decoder that trusted it would hit the end
    // of the input instead of refusing the count itself.
    let txids = serialize(&(MAX_TXIDS_PER_BEAD as u64 + 1));
    assert!(refused(
        deserialize::<crate::committed_metadata::TxIdVec>(&txids).unwrap_err()
    ));
    let txids_at_cap = serialize(&(MAX_TXIDS_PER_BEAD as u64));
    assert!(!refused(
        deserialize::<crate::committed_metadata::TxIdVec>(&txids_at_cap).unwrap_err()
    ));

    let times = serialize(&(MAX_PARENTS_PER_BEAD as u64 + 1));
    assert!(refused(deserialize::<TimeVec>(&times).unwrap_err()));

    let mut parents = serialize(&0u64);
    VarInt(MAX_PARENTS_PER_BEAD as u64 + 1)
        .consensus_encode(&mut parents)
        .unwrap();
    assert!(refused(
        deserialize::<CommittedMetadata>(&parents).unwrap_err()
    ));
}

#[test]
fn test_signature_longer_than_a_der_signature_is_refused() {
    use crate::uncommitted_metadata::MAX_SIGNATURE_STR_LEN;
    use bitcoin::consensus::encode::VarInt;

    let mut bytes = serialize(&0u64);
    bytes.extend(serialize(&0u64));
    bytes.extend(serialize(&Time::MIN.to_consensus_u32()));
    VarInt(MAX_SIGNATURE_STR_LEN as u64 + 1)
        .consensus_encode(&mut bytes)
        .unwrap();
    let err = deserialize::<UnCommittedMetadata>(&bytes).unwrap_err();
    assert!(
        matches!(err, DeserializeError::Io(ref e) if e.kind() == bitcoin::io::ErrorKind::InvalidData),
        "expected the bound error, not running out of input: {err:?}"
    );
}

#[test]
fn test_response_at_the_byte_bound_is_read_and_one_byte_over_is_refused() {
    use futures::io::AsyncReadExt;

    // A valid empty response padded to the given size, without holding the
    // padding in memory.
    let stream = |total: u64| {
        let mut prefix = Vec::new();
        BeadResponse::Beads(Beads(Vec::new()))
            .consensus_encode(&mut prefix)
            .unwrap();
        let pad = total - prefix.len() as u64;
        futures::io::AllowStdIo::new(Cursor::new(prefix)).chain(futures::io::repeat(0).take(pad))
    };
    let protocol = libp2p::StreamProtocol::new("/braidpool/1.0.0");
    let mut codec = BeadCodec::default();

    let at_bound =
        block_on(codec.read_response(&protocol, &mut stream(MAX_BEAD_SYNC_RESPONSE_BYTES)))
            .expect("a response at the bound is read");
    assert_eq!(at_bound, BeadResponse::Beads(Beads(Vec::new())));

    // The prefix still decodes, so only the size check can refuse this.
    let err =
        block_on(codec.read_response(&protocol, &mut stream(MAX_BEAD_SYNC_RESPONSE_BYTES + 1)))
            .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
}
