//! Optional TLS listener for the stratum server (`stratum+ssl://`).

use super::DownstreamConnection;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, SystemTime};
use std::{fs, io::Error};
use tokio::net::TcpListener;
use tokio::sync::{mpsc, watch, Semaphore};
use tokio_rustls::rustls::crypto::aws_lc_rs;
use tokio_rustls::rustls::pki_types::pem::PemObject;
use tokio_rustls::rustls::pki_types::{CertificateDer, PrivateKeyDer};
use tokio_rustls::rustls::server::{ClientHello, ResolvesServerCert};
use tokio_rustls::rustls::sign::CertifiedKey;
use tokio_rustls::rustls::ServerConfig;
use tokio_rustls::TlsAcceptor;
use tracing::{debug, info, warn};

/// How often the certificate and key files are checked for changes.
/// it is an estimate can be modified later .
pub const CERTIFICATE_RELOAD_INTERVAL: Duration = Duration::from_secs(60);

/// How long a client has to complete the TLS handshake.
pub const TLS_HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(10);

/// Maximum number of TLS handshakes in progress at once.
const MAX_PENDING_TLS_HANDSHAKES: usize = 256;

/// Capacity of the channel carrying handshaken connections to the stratum server.
const TLS_READY_CHANNEL_CAPACITY: usize = 64;

/// Read the PEM certificate chain and private key and check that they match.
pub fn load_certified_key(
    cert_path: &Path,
    key_path: &Path,
) -> Result<Arc<CertifiedKey>, std::io::Error> {
    let chain = CertificateDer::pem_file_iter(cert_path)
        .map_err(|e| Error::other(format!("Failed to read {}: {e}", cert_path.display())))?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| Error::other(format!("Failed to parse {}: {e}", cert_path.display())))?;
    if chain.is_empty() {
        return Err(Error::other(format!(
            "No certificates in {}",
            cert_path.display()
        )));
    }
    let key = PrivateKeyDer::from_pem_file(key_path)
        .map_err(|e| Error::other(format!("Failed to read {}: {e}", key_path.display())))?;
    let certified_key = CertifiedKey::from_der(chain, key, &aws_lc_rs::default_provider())
        .map_err(|e| {
            Error::other(format!(
                "Key {} does not match {}: {e}",
                key_path.display(),
                cert_path.display()
            ))
        })?;
    Ok(Arc::new(certified_key))
}

/// Serves whatever certificate the reload task last published.
#[derive(Debug)]
struct ReloadingCertificateResolver {
    current: watch::Receiver<Arc<CertifiedKey>>,
}

impl ResolvesServerCert for ReloadingCertificateResolver {
    fn resolve(&self, _client_hello: ClientHello<'_>) -> Option<Arc<CertifiedKey>> {
        Some(self.current.borrow().clone())
    }
}

/// Modification time and length of a file; `None` when it cannot be read.
type FileStamp = Option<(Option<SystemTime>, u64)>;

fn record_metadata(path: &Path) -> FileStamp {
    let metadata = fs::metadata(path).ok()?;
    Some((metadata.modified().ok(), metadata.len()))
}

/// Re-read the certificate and key whenever their stamps change.
///
/// A failed reload keeps the previous key and logs a warning; the stamps only
/// advance on success, so a half-written renewal is retried on the next tick.
/// Stops once every receiver is dropped.
async fn run_certificate_reloader(
    // Certificate path by either rootCA or by self signed certificate.
    cert_path: PathBuf,
    // Private key for certificate generation.
    key_path: PathBuf,
    // Watcher channel containing the lates resolved `CertifiedKey` upon refersh cycle.
    sender: watch::Sender<Arc<CertifiedKey>>,
    // Metadatat saved wrt to the certificate .pem file as and when modified.
    mut last_stamps: (FileStamp, FileStamp),
    // Interval between each reload checker.
    interval: Duration,
) {
    let mut ticker = tokio::time::interval(interval);
    ticker.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);
    ticker.tick().await;
    loop {
        tokio::select! {
            _ = sender.closed() => return,
            _ = ticker.tick() => {
                // Loading the metadata state .
                let stamps = (record_metadata(&cert_path), record_metadata(&key_path));
                // If no change then no need to reload and re-verify certified key.
                if stamps == last_stamps {
                    continue;
                }
                // Reloading the certificate and reverifying it .
                match load_certified_key(&cert_path, &key_path) {
                    Ok(key) => {
                        last_stamps = stamps;
                        info!(cert = %cert_path.display(), "Reloaded stratum TLS certificate");
                        if sender.send(key).is_err() {
                            return;
                        }
                    }
                    Err(error) => warn!(%error, "Keeping the previous stratum TLS certificate"),
                }
            }
        }
    }
}

/// Load the certificate and key, start the reloader and build the acceptor.
pub fn tls_acceptor_from_files(
    cert_path: PathBuf,
    key_path: PathBuf,
    reload_interval: Duration,
) -> Result<TlsAcceptor, Error> {
    let stamps = (record_metadata(&cert_path), record_metadata(&key_path));
    let initial_key = load_certified_key(&cert_path, &key_path)?;
    let (sender, receiver) = watch::channel(initial_key);
    tokio::spawn(run_certificate_reloader(
        cert_path,
        key_path,
        sender,
        stamps,
        reload_interval,
    ));
    let config = ServerConfig::builder_with_provider(Arc::new(aws_lc_rs::default_provider()))
        .with_safe_default_protocol_versions()
        .map_err(|e| Error::other(format!("Failed to select TLS versions: {e}")))?
        .with_no_client_auth()
        .with_cert_resolver(Arc::new(ReloadingCertificateResolver { current: receiver }));
    Ok(TlsAcceptor::from(Arc::new(config)))
}

/// Accept TLS connections on `listener` and hand finished handshakes to the
/// returned receiver, which goes to [`super::Server::set_tls_incoming`].
pub fn spawn_tls_listener(
    listener: TcpListener,
    acceptor: TlsAcceptor,
    handshake_timeout: Duration,
) -> mpsc::Receiver<DownstreamConnection> {
    let (ready_tx, ready_rx) = mpsc::channel::<DownstreamConnection>(TLS_READY_CHANNEL_CAPACITY);
    let pending = Arc::new(Semaphore::new(MAX_PENDING_TLS_HANDSHAKES));
    tokio::spawn(async move {
        loop {
            let (stream, peer_addr) = tokio::select! {
                _ = ready_tx.closed() => return,
                accepted = listener.accept() => match accepted {
                    Ok(accepted) => accepted,
                    Err(error) => {
                        warn!(%error, "TLS accept failed");
                        continue;
                    }
                },
            };
            let Ok(permit) = pending.clone().try_acquire_owned() else {
                warn!(peer = %peer_addr, "Too many pending TLS handshakes, rejecting");
                continue;
            };
            let acceptor = acceptor.clone();
            let ready_tx = ready_tx.clone();
            tokio::spawn(async move {
                let tls_stream =
                    match tokio::time::timeout(handshake_timeout, acceptor.accept(stream)).await {
                        Ok(Ok(tls_stream)) => tls_stream,
                        Ok(Err(error)) => {
                            debug!(peer = %peer_addr, %error, "TLS handshake failed");
                            return;
                        }
                        Err(_) => {
                            debug!(peer = %peer_addr, "TLS handshake timed out");
                            return;
                        }
                    };
                // Dropping the acquired semaphore resetting the count by 1.
                drop(permit);
                let (reader, writer) = tokio::io::split(tls_stream);
                let _ = ready_tx
                    .send((Box::new(reader), Box::new(writer), peer_addr))
                    .await;
            });
        }
    });
    ready_rx
}

#[cfg(test)]
mod tests {
    use super::*;
    use tokio::io::{AsyncReadExt, AsyncWriteExt};
    use tokio::net::TcpStream;
    use tokio_rustls::rustls::pki_types::ServerName;
    use tokio_rustls::rustls::{ClientConfig, RootCertStore};
    use tokio_rustls::TlsConnector;

    /// Write a fresh self-signed certificate and key for `localhost` into
    /// `dir` as `<stem>.pem` / `<stem>.key`; returns both paths and the cert DER.
    fn write_pair(dir: &Path, stem: &str) -> (PathBuf, PathBuf, Vec<u8>) {
        let certified = rcgen::generate_simple_self_signed(vec!["localhost".into()]).unwrap();
        let cert_path = dir.join(format!("{stem}.pem"));
        let key_path = dir.join(format!("{stem}.key"));
        fs::write(&cert_path, certified.cert.pem()).unwrap();
        fs::write(&key_path, certified.key_pair.serialize_pem()).unwrap();
        (cert_path, key_path, certified.cert.der().to_vec())
    }

    /// A TLS client that trusts only `cert_der`.
    pub(crate) fn client_trusting(cert_der: Vec<u8>) -> TlsConnector {
        let mut roots = RootCertStore::empty();
        roots.add(CertificateDer::from(cert_der)).unwrap();
        let config = ClientConfig::builder_with_provider(Arc::new(aws_lc_rs::default_provider()))
            .with_safe_default_protocol_versions()
            .unwrap()
            .with_root_certificates(roots)
            .with_no_client_auth();
        TlsConnector::from(Arc::new(config))
    }

    /// Complete a handshake against `addr` and return the leaf cert it served.
    async fn served_certificate(
        addr: std::net::SocketAddr,
        trusted: Vec<u8>,
    ) -> Result<Vec<u8>, Error> {
        let stream = TcpStream::connect(addr).await?;
        let tls = client_trusting(trusted)
            .connect(ServerName::try_from("localhost").unwrap(), stream)
            .await?;
        let (_, connection) = tls.get_ref();
        Ok(connection.peer_certificates().unwrap()[0].to_vec())
    }

    #[test]
    fn matching_certificate_and_key_load() {
        let dir = tempfile::tempdir().unwrap();
        let (cert, key, der) = write_pair(dir.path(), "a");
        let loaded = load_certified_key(&cert, &key).unwrap();
        assert_eq!(loaded.cert[0].as_ref(), der.as_slice());
    }

    #[test]
    fn mismatched_key_is_rejected() {
        let dir = tempfile::tempdir().unwrap();
        let (cert, _, _) = write_pair(dir.path(), "a");
        let (_, other_key, _) = write_pair(dir.path(), "b");
        let error = load_certified_key(&cert, &other_key).unwrap_err();
        assert!(error.to_string().contains("does not match"), "{error}");
    }

    #[test]
    fn missing_certificate_is_rejected_with_its_path() {
        let dir = tempfile::tempdir().unwrap();
        let (_, key, _) = write_pair(dir.path(), "a");
        let error = load_certified_key(&dir.path().join("missing.pem"), &key).unwrap_err();
        assert!(error.to_string().contains("missing.pem"), "{error}");
    }

    #[tokio::test]
    async fn handshake_delivers_a_working_connection() {
        let dir = tempfile::tempdir().unwrap();
        let (cert, key, der) = write_pair(dir.path(), "a");
        let acceptor = tls_acceptor_from_files(cert, key, CERTIFICATE_RELOAD_INTERVAL).unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let mut incoming = spawn_tls_listener(listener, acceptor, TLS_HANDSHAKE_TIMEOUT);

        let stream = TcpStream::connect(addr).await.unwrap();
        let mut client = client_trusting(der)
            .connect(ServerName::try_from("localhost").unwrap(), stream)
            .await
            .unwrap();
        let (mut reader, mut writer, _) = incoming.recv().await.unwrap();

        client.write_all(b"ping").await.unwrap();
        let mut buf = [0u8; 4];
        reader.read_exact(&mut buf).await.unwrap();
        assert_eq!(&buf, b"ping");
        writer.write_all(b"pong").await.unwrap();
        writer.flush().await.unwrap();
        client.read_exact(&mut buf).await.unwrap();
        assert_eq!(&buf, b"pong");
    }

    #[tokio::test]
    async fn silent_client_times_out_and_is_never_delivered() {
        let dir = tempfile::tempdir().unwrap();
        let (cert, key, _) = write_pair(dir.path(), "a");
        let acceptor = tls_acceptor_from_files(cert, key, CERTIFICATE_RELOAD_INTERVAL).unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let mut incoming = spawn_tls_listener(listener, acceptor, Duration::from_millis(50));

        let mut silent = TcpStream::connect(addr).await.unwrap();
        // The server closes the socket once the handshake times out.
        let mut buf = [0u8; 1];
        let read = tokio::time::timeout(Duration::from_secs(2), silent.read(&mut buf))
            .await
            .expect("server should close a silent client after the handshake timeout");
        assert!(matches!(read, Ok(0) | Err(_)));
        assert!(incoming.try_recv().is_err());
    }

    #[tokio::test]
    async fn reloader_serves_renewed_certificate_and_survives_a_bad_one() {
        let dir = tempfile::tempdir().unwrap();
        let (cert, key, first_der) = write_pair(dir.path(), "live");
        let acceptor =
            tls_acceptor_from_files(cert.clone(), key.clone(), Duration::from_millis(10)).unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let _incoming = spawn_tls_listener(listener, acceptor, TLS_HANDSHAKE_TIMEOUT);
        assert_eq!(
            served_certificate(addr, first_der.clone()).await.unwrap(),
            first_der
        );

        // An unparsable renewal keeps the old certificate.
        fs::write(&cert, b"not a certificate").unwrap();
        tokio::time::sleep(Duration::from_millis(100)).await;
        assert_eq!(
            served_certificate(addr, first_der.clone()).await.unwrap(),
            first_der
        );

        // A later valid renewal is still picked up.
        let (new_cert, new_key, second_der) = write_pair(dir.path(), "renewed");
        fs::copy(&new_cert, &cert).unwrap();
        fs::copy(&new_key, &key).unwrap();
        let deadline = tokio::time::Instant::now() + Duration::from_secs(5);
        loop {
            if let Ok(served) = served_certificate(addr, second_der.clone()).await {
                assert_eq!(served, second_der);
                break;
            }
            assert!(tokio::time::Instant::now() < deadline, "renewal not served");
            tokio::time::sleep(Duration::from_millis(20)).await;
        }
    }
}
