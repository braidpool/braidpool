// Bitcoin Imports
use crate::config::PoolNetwork;
use crate::{
    bead::Bead,
    committed_metadata::{CommittedMetadata, TimeVec, TxIdVec},
    uncommitted_metadata::UnCommittedMetadata,
};
use ::bitcoin::BlockHash;
use bitcoin::{
    absolute::Time,
    block::{Header as BlockHeader, Version as BlockVersion},
    ecdsa::Signature,
    hashes::Hash,
    secp256k1, CompactTarget, EcdsaSighashType, TxMerkleNode,
};
// Standard Imports
#[allow(unused_imports)]
use tracing::{debug, error, info, trace, warn};

pub mod test_utils;

// External Type Aliases
pub type BeadHash = BlockHash;
pub type Byte = u8;
pub type Bytes = Vec<Byte>;

// Internal Type Aliases
#[allow(dead_code)]
pub(crate) type Relatives = HashSet<BeadHash>;

// Error Definitions
use std::{
    collections::HashSet,
    fs,
    io::{ErrorKind, Write},
    net::IpAddr,
    path::{Path, PathBuf},
    str::FromStr,
};
/// Computes a bead's block hash under the rules of `network`.
pub fn compute_block_hash(block_header: &BlockHeader, network: PoolNetwork) -> BlockHash {
    network.block_hash(block_header)
}

/// Get list of actual local IPv4 addresses for servers binding to 0.0.0.0
///
/// Returns all IPv4 addresses found on network interfaces.
/// Returns empty vector if no interfaces found or on error.
pub fn get_local_ipv4_addresses() -> Vec<IpAddr> {
    if_addrs::get_if_addrs()
        .unwrap_or_default()
        .into_iter()
        .filter_map(|iface| {
            if let if_addrs::IfAddr::V4(ref addr) = iface.addr {
                Some(IpAddr::V4(addr.ip))
            } else {
                None
            }
        })
        .collect()
}

/// Log server listening endpoints with actual IP addresses
///
/// When binding to 0.0.0.0, this enumerates all non-loopback IPv4 interfaces
/// and return each available endpoint. Otherwise, logs the configured address.
///
/// # Arguments
/// * `bind_host` - The configured hostname (e.g., "0.0.0.0", "127.0.0.1", or specific IP)
/// * `port` - The port number the server is listening on
/// * `protocol` - Protocol prefix for the URL (e.g., "stratum+tcp", "http")
pub fn server_endpoints(bind_host: &str, port: u16, protocol: &str) -> Vec<String> {
    if bind_host == "0.0.0.0" {
        let local_ips = get_local_ipv4_addresses();
        if local_ips.is_empty() {
            Vec::new()
        } else {
            local_ips
                .into_iter()
                .map(|ip| format!("{}://{}:{}", protocol, ip, port))
                .collect()
        }
    } else {
        vec![format!("{}://{}:{}", protocol, bind_host, port)]
    }
}
/// Resolves the node's data directory, creating it if it does not exist yet.
pub fn resolve_datadir(datadir: &Path) -> std::io::Result<PathBuf> {
    let datadir_str = datadir.to_str().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "Invalid datadir path encoding",
        )
    })?;
    let expanded = shellexpand::full(datadir_str).map_err(|e| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("Shell expansion failed: {}", e),
        )
    })?;
    let datadir_path = PathBuf::from(&*expanded);

    match fs::metadata(&datadir_path) {
        Ok(metadata) => {
            if !metadata.is_dir() {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!(
                        "Data directory exists but is not a directory: {}",
                        datadir_path.display()
                    ),
                ));
            }
            info!(datadir = %datadir_path.display(), "Using existing data directory");
        }

        Err(error) if error.kind() == ErrorKind::NotFound => {
            info!(datadir = %datadir_path.display(), "Creating new data directory");
            fs::create_dir_all(&datadir_path)?;
        }
        Err(error) => {
            error!(
                datadir = %datadir_path.display(),
                error = %error,
                "Failed to read data directory metadata"
            );
            return Err(error);
        }
    }

    Ok(datadir_path)
}

/// Writes a new keystore file that only its owner can read.
///
/// The mode is set when the file is created, so the key is never on disk with
/// the default permissions. Fails if the file already exists.
pub fn create_keystore(path: &Path, key: &[u8]) -> std::io::Result<()> {
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o400);
    }
    options.open(path)?.write_all(key)
}

// Helper function to create test beads
pub fn create_test_bead(nonce: u32, prev_hash: Option<BlockHash>) -> Bead {
    let public_key = "020202020202020202020202020202020202020202020202020202020202020202"
        .parse::<bitcoin::PublicKey>()
        .unwrap();
    let time_hash_set = TimeVec(Vec::new());
    let mut parent_hash_set: Vec<BlockHash> = Vec::new();
    if let Some(hash) = prev_hash {
        parent_hash_set.push(hash);
    }
    let weak_target = CompactTarget::from_consensus(486604799);
    let min_target = CompactTarget::from_consensus(486604799);
    let time_val = Time::from_consensus(1653195600).unwrap();
    let test_committed_metadata: CommittedMetadata = CommittedMetadata {
        comm_pub_key: public_key,
        min_target: min_target,
        miner_ip: "".to_string(),
        transaction_ids: TxIdVec(vec![]),
        parents: parent_hash_set,
        parent_bead_timestamps: time_hash_set,
        payout_address: String::from(""),
        start_timestamp: time_val,
        weak_target: weak_target,
    };
    let extra_nonce_1 = rand::random::<u64>();
    let extra_nonce_2 = rand::random::<u64>();

    let hex = "3046022100839c1fbc5304de944f697c9f4b1d01d1faeba32d751c0f7acb21ac8a0f436a72022100e89bd46bb3a5a62adc679f659b7ce876d83ee297c7a5587b2011c4fcc72eab45";
    let sig = Signature {
        signature: secp256k1::ecdsa::Signature::from_str(hex).unwrap(),
        sighash_type: EcdsaSighashType::All,
    };
    let test_uncommitted_metadata = UnCommittedMetadata {
        broadcast_timestamp: time_val,
        extra_nonce_1: extra_nonce_1,
        extra_nonce_2: extra_nonce_2,
        signature: sig,
    };
    let test_bytes: [u8; 32] = [0u8; 32];
    let test_block_header = BlockHeader {
        version: BlockVersion::TWO,
        prev_blockhash: prev_hash.unwrap_or(BlockHash::from_byte_array(test_bytes)),
        bits: CompactTarget::from_consensus(486604799),
        nonce: nonce,
        time: 8328429,
        merkle_root: TxMerkleNode::from_byte_array(test_bytes),
    };
    Bead {
        block_header: test_block_header,
        committed_metadata: test_committed_metadata,
        uncommitted_metadata: test_uncommitted_metadata,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn unique_temp_test_path(label: &str) -> PathBuf {
        let suffix = rand::random::<u8>();
        std::env::temp_dir().join(format!(
            "braidpool-test-{}-{}-{:02x}",
            label,
            std::process::id(),
            suffix
        ))
    }

    #[test]
    fn resolve_datadir_creates_missing_directory() {
        let root = unique_temp_test_path("test_create");
        let nested = root.join("test_nested").join("datadir");

        let resolved = resolve_datadir(&nested).expect("Missing directory creation failed.");

        assert_eq!(resolved, nested);
        assert!(nested.is_dir());

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn resolve_datadir_accepts_existing_directory() {
        let dir = unique_temp_test_path("test_existing");
        fs::create_dir_all(&dir).expect("Test directory creation failed.");

        let resolved = resolve_datadir(&dir).expect("Existing directory not resolved.");

        assert_eq!(resolved, dir);
        assert!(dir.is_dir());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn resolve_datadir_rejects_path_that_is_not_a_directory() {
        let file_path = unique_temp_test_path("test_file");
        fs::write(&file_path, b"not a directory").expect("Test file creation failed.");

        let error = resolve_datadir(&file_path).expect_err("a file must not be accepted");

        assert_eq!(error.kind(), ErrorKind::InvalidInput);
        assert!(file_path.is_file());

        let _ = fs::remove_file(&file_path);
    }

    #[cfg(unix)]
    #[test]
    fn create_keystore_is_readable_only_by_owner() {
        use std::os::unix::fs::PermissionsExt;
        let path = unique_temp_test_path("test_keystore");

        create_keystore(&path, b"key").expect("Keystore creation failed.");

        let mode = fs::metadata(&path).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o400);
        assert_eq!(fs::read(&path).unwrap(), b"key");

        let _ = fs::remove_file(&path);
    }

    #[test]
    fn create_keystore_does_not_overwrite_existing_file() {
        let path = unique_temp_test_path("test_keystore_existing");
        fs::write(&path, b"old key").expect("Test file creation failed.");

        let error = create_keystore(&path, b"new key").expect_err("must not overwrite a keystore");

        assert_eq!(error.kind(), ErrorKind::AlreadyExists);
        assert_eq!(fs::read(&path).unwrap(), b"old key");

        let _ = fs::remove_file(&path);
    }

    #[test]
    fn server_endpoints_returns_single_endpoint_for_specific_host() {
        let result = server_endpoints("127.0.0.1", 8080, "http");
        assert_eq!(result, vec!["http://127.0.0.1:8080"]);
    }

    #[test]
    fn server_endpoints_expands_all_interfaces_when_ips_provided() {
        let local_ips = get_local_ipv4_addresses();
        if local_ips.is_empty() {
            // Some CI sandboxes may report no interfaces; in that case ensure the function returns empty too.
            let result = server_endpoints("0.0.0.0", 3333, "stratum+tcp");
            assert!(result.is_empty());
        } else {
            let expected: Vec<String> = local_ips
                .into_iter()
                .map(|ip| format!("stratum+tcp://{}:3333", ip))
                .collect();
            let result = server_endpoints("0.0.0.0", 3333, "stratum+tcp");
            assert_eq!(result, expected);
        }
    }
}
