use clap::Parser;
use std::net::SocketAddr;
use std::path::PathBuf;

/// Default data directory path for Linux
#[cfg(target_os = "linux")]
const DEFAULT_DATADIR: &str = "~/.braidpool/";

/// Default data directory path for macOS
#[cfg(target_os = "macos")]
const DEFAULT_DATADIR: &str = "~/Library/Application Support/braidpool/";

/// Default Bitcoin RPC cookie path for Linux
#[cfg(target_os = "linux")]
const DEFAULT_RPC_COOKIE: &str = "~/.bitcoin/.cookie";

/// Default Bitcoin RPC cookie path for macOS
#[cfg(target_os = "macos")]
const DEFAULT_RPC_COOKIE: &str = "~/Library/Application Support/Bitcoin/.cookie";

/// Default IPC socket path for Unix platforms (Linux/macOS) — Unix domain socket
#[cfg(any(target_os = "linux", target_os = "macos"))]
const DEFAULT_IPC_SOCKET: &str = "/tmp/bitcoin-cpunet.sock";

#[derive(Parser, Debug, Clone)]
#[command(name = "braid", about = "Braidpool Node CLI")]
pub struct Cli {
    /// Braid data directory
    #[arg(long, default_value = DEFAULT_DATADIR)]
    pub datadir: PathBuf,

    /// Bind to a given address and always listen on it
    #[arg(long, default_value = "0.0.0.0:6680")]
    pub bind: String,

    /// Add a node to connect to and attempt to keep the connection open. This option can be
    /// specified multiple times
    #[arg(long)]
    pub addnode: Option<Vec<String>>,

    /// Connect to this bitcoin node
    #[arg(long, default_value = "0.0.0.0")]
    pub bitcoin: String,

    /// Use this port for bitcoin RPC
    #[arg(long, default_value = "8332")]
    pub rpcport: u16,

    /// Use this username for bitcoin RPC
    #[arg(long)]
    pub rpcuser: Option<String>,

    /// Use this password for bitcoin RPC
    #[arg(long)]
    pub rpcpass: Option<String>,

    ///Required cli param to be passed during spawning of braidpool-node
    #[arg(long, required = true)]
    pub network: String,

    /// Use this cookie file for bitcoin RPC
    #[arg(long, default_value = DEFAULT_RPC_COOKIE)]
    pub rpccookie: Option<String>,

    /// TCP port for the local Stratum server
    #[arg(long, default_value_t = 3333)]
    pub stratum_port: u16,

    /// TCP port for an optional TLS Stratum listener (`stratum+ssl://`).
    #[arg(long, requires_all = ["stratum_tls_cert", "stratum_tls_key"])]
    pub stratum_tls_port: Option<u16>,

    /// PEM certificate chain for the TLS Stratum listener.
    #[arg(long, requires_all = ["stratum_tls_port", "stratum_tls_key"])]
    pub stratum_tls_cert: Option<PathBuf>,

    /// PEM private key for the TLS Stratum listener .
    #[arg(long, requires_all = ["stratum_tls_port", "stratum_tls_cert"])]
    pub stratum_tls_key: Option<PathBuf>,

    /// Bind address for the local node RPC server
    #[arg(long, default_value = "127.0.0.1:6682")]
    pub rpc_bind: SocketAddr,

    /// Path to Bitcoin Core IPC socket (Unix domain socket on Linux/macOS)
    #[arg(long, default_value = DEFAULT_IPC_SOCKET)]
    pub ipc_socket: String,

    /// Enable audit mode (proxy to upstream pool)
    #[arg(long, default_value = "false")]
    pub audit: bool,

    /// Upstream pool hostname (required if audit is enabled)
    #[arg(long)]
    pub upstream_host: Option<String>,

    /// Upstream pool port the default is 3334 (for Ocean)
    #[arg(long, default_value = "3334")]
    pub upstream_port: u16,

    /// Upstream pool username (Bitcoin address for payout)
    #[arg(long)]
    pub upstream_username: Option<String>,

    /// Upstream pool password (default: "x")
    #[arg(long, default_value = "x")]
    pub upstream_password: String,

    /// Weak difficulty for the miner in audit mode
    #[arg(long)]
    pub miner_difficulty: Option<f64>,

    /// Maximum number of simultaneous downstream miner connections.
    /// New connections are rejected once this limit is reached.
    #[arg(long, default_value_t = crate::MAX_DOWNSTREAM_CONNECTIONS, value_parser = parse_nonzero_usize)]
    pub max_downstream_connections: usize,
}

fn parse_nonzero_usize(s: &str) -> Result<usize, String> {
    let n: usize = s
        .parse()
        .map_err(|e: std::num::ParseIntError| e.to_string())?;
    if n == 0 {
        Err("must be at least 1".to_string())
    } else {
        Ok(n)
    }
}

#[cfg(test)]
mod tests {
    use super::Cli;
    use clap::Parser;

    #[test]
    fn rpc_bind_parses_socket_address() {
        let cli = Cli::try_parse_from([
            "braid",
            "--network",
            "cpunet",
            "--rpc-bind",
            "127.0.0.1:1234",
        ])
        .unwrap();

        assert_eq!(cli.rpc_bind.ip().to_string(), "127.0.0.1");
        assert_eq!(cli.rpc_bind.port(), 1234);
    }
    #[test]
    fn rpc_bind_rejects_address_without_port() {
        let result = Cli::try_parse_from(["braid", "--rpc-bind", "127.0.0.1"]);

        assert!(result.is_err());
    }
}
