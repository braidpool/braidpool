import { WebSocketServer } from 'ws';
import dotenv from 'dotenv';
import fetchBitcoinPrices from './utils/fetchBitcoinPrices.js';
import fetchGlobalCryptoData from './utils/fetchGlobalData.js';
import { fetchHashrateStats } from './utils/fetchHashrate.js';
import { fetchLatencyData } from './utils/fetchLatency.js';
import { fetchReward } from './utils/fetchRewards.js';
import { handleWebSocketConnection } from './ws/handleWebSocketConnection.js';
import { fetchBlockDetails } from './utils/fetchBlockDetails.js';
import { fetchAllNodeData } from './utils/fetchBlockChainInfo.js';
import { fetchPoolInfo } from './utils/fetchPoolInfo.js';
import { fetchMempoolStats } from './utils/fetchMempoolStats.js';
import {
  clearStreamError,
  getNodeHealthDiagnostics,
  recordNodeHealthError,
  setLatestNodeHealthPayload,
  setStreamError,
} from './utils/classifyRpcError.js';
dotenv.config();

const PORT = process.env.WS_PORT || 5000;
const wss = new WebSocketServer({ port: PORT });

const BITCOIN_PRICE_URL = process.env.BITCOIN_PRICE_URL;
const BITCOIN_PRICE_URL_SUFFIX = process.env.BITCOIN_PRICE_URL_SUFFIX;
const CRYPTO_URL = process.env.CRYPTO_URL;

wss.on('connection', (ws) => handleWebSocketConnection(ws, wss));

// Send combined data to all connected WebSocket clients
async function sendDataToClients() {
  const [bitcoinPrice, globalCryptoData] = await Promise.all([
    fetchBitcoinPrices(BITCOIN_PRICE_URL, BITCOIN_PRICE_URL_SUFFIX),
    fetchGlobalCryptoData(CRYPTO_URL, 'USD'),
  ]);

  if (bitcoinPrice && globalCryptoData) {
    const data = {
      type: 'bitcoin_update',
      data: {
        price: bitcoinPrice,
        global_stats: {
          market_cap: globalCryptoData.marketCap,
          market_cap_change: globalCryptoData.marketCapChange,
          active_cryptocurrencies: globalCryptoData.activeCryptocurrencies,
          active_markets: globalCryptoData.activeMarkets,
          bitcoin_dominance: globalCryptoData.bitcoinDominance,
          last_updated: globalCryptoData.lastUpdated,
        },
        time: new Date().toLocaleString(),
      },
    };

    console.log('Broadcasting update:', data);

    wss.clients.forEach((client) => {
      if (client.readyState === client.OPEN) {
        client.send(JSON.stringify(data));
      }
    });
  }
}
function broadcastPayload(payload) {
  const serialized = JSON.stringify(payload);
  wss.clients.forEach((client) => {
    if (client.readyState === client.OPEN) {
      client.send(serialized);
    }
  });
}

function broadcastNodeHealthEntry(entry) {
  const { logs } = getNodeHealthDiagnostics();
  broadcastPayload({
    type: 'node_health_error',
    data: {
      error: entry,
      logs,
    },
  });
}

function broadcastNodeError(err, method) {
  const entry = recordNodeHealthError(err, method);
  broadcastNodeHealthEntry(entry);
  return entry;
}

function broadcastStreamError(err, method, source) {
  const entry = broadcastNodeError(err, method);
  const errorPayload = {
    type: 'error',
    data: {
      id: entry.id,
      source,
      title: entry.message,
      hint: entry.hint,
      severity: entry.severity,
      message: entry.errorLine,
      timestamp: Date.now(),
      error: entry.code || 'UNKNOWN_ERROR',
    },
  };
  setStreamError(source, errorPayload);
  broadcastPayload(errorPayload);
}

async function sendNodeHealthData() {
  try {
    const nodeHealthData = await fetchAllNodeData();
    setLatestNodeHealthPayload(nodeHealthData);
    broadcastPayload(nodeHealthData);
  } catch (err) {
    broadcastNodeError(err, 'fetchAllNodeData');
    throw err;
  }
}
async function sendPoolInfo() {
  try {
    const stats = await fetchPoolInfo({
      onError: (err) => broadcastStreamError(err, 'fetchPoolInfo', 'pool'),
      onSuccess: () => clearStreamError('pool'),
    });

    if (stats) {
      const mempoolData = {
        type: 'pool_update',
        data: stats,
        time: new Date().toLocaleString(),
      };

      broadcastPayload(mempoolData);
    }
  } catch (err) {
    console.error('[Server] fetchPoolStats failed:', err.message);
    broadcastStreamError(err, 'fetchPoolInfo', 'pool');
  }
}
async function sendReward() {
  try {
    let hadError = false;
    const stats = await fetchReward({
      onError: (err) => {
        hadError = true;
        broadcastStreamError(err, 'fetchReward', 'rewards');
      },
      onSuccess: () => clearStreamError('rewards'),
    });

    if (stats && !hadError) {
      const mempoolData = {
        type: 'reward_update',
        data: stats,
        time: new Date().toLocaleString(),
      };

      broadcastPayload(mempoolData);
    }
  } catch (err) {
    console.error('[Server] Rewards failed:', err.message);
    broadcastStreamError(err, 'fetchReward', 'rewards');
  }
}
async function sendMempoolData() {
  try {
    const stats = await fetchMempoolStats({
      onError: (err) =>
        broadcastStreamError(err, 'fetchMempoolStats', 'mempool'),
      onSuccess: () => clearStreamError('mempool'),
    });

    if (stats) {
      const mempoolData = {
        type: 'mempool_update',
        data: stats,
        time: new Date().toLocaleString(),
      };

      broadcastPayload(mempoolData);
    }
  } catch (err) {
    console.error('[Server] fetchMempoolStats failed:', err.message);
    broadcastStreamError(err, 'fetchMempoolStats', 'mempool');
  }
}

function runPollCycle() {
  sendDataToClients().catch((err) =>
    console.error('[Server] sendDataToClients failed:', err)
  );

  fetchBlockDetails(wss, {
    onNodeHealthError: (entry) => broadcastNodeHealthEntry(entry),
  }).catch((err) => {
    console.error('[Server] fetchBlockDetails failed:', err);
    broadcastStreamError(err, 'fetchBlockDetails', 'block_details');
  });

  fetchHashrateStats(wss, {
    onError: (err) =>
      broadcastStreamError(err, 'fetchHashrateStats', 'hashrate'),
    onSuccess: () => clearStreamError('hashrate'),
  }).catch((err) => {
    console.error('[Server] fetchHashrateStats failed:', err);
    broadcastStreamError(err, 'fetchHashrateStats', 'hashrate');
  });

  fetchLatencyData(wss, {
    onError: (err) => broadcastStreamError(err, 'fetchLatencyData', 'latency'),
    onSuccess: () => clearStreamError('latency'),
  }).catch((err) => {
    console.error('[Server] fetchLatencyData failed:', err);
    broadcastStreamError(err, 'fetchLatencyData', 'latency');
  });

  sendReward();
  sendNodeHealthData().catch((err) =>
    console.error('[Server] fetchNodeHealth failed ', err)
  );
  sendPoolInfo();
  sendMempoolData();
}

runPollCycle();
setInterval(runPollCycle, 30000); // 30-second interval

console.log(`WebSocket server running on ws://localhost:${PORT}`);
