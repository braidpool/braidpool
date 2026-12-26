const MAX_LOG_ENTRIES = 50;

let latestNodeHealthPayload = null;
let latestActiveNodeError = null;
const nodeErrorLogs = [];
const activeStreamErrors = new Map();

const EXTERNAL_API_METHODS = new Set([
  'fetchMempoolStats',
  'fetchReward',
  'fetchPoolInfo',
]);

function parseRpcErrorPayload(err) {
  if (
    err?.response?.data?.error &&
    typeof err.response.data.error === 'object'
  ) {
    return err.response.data.error;
  }

  if (typeof err?.message === 'string') {
    try {
      const parsed = JSON.parse(err.message);
      if (
        parsed &&
        typeof parsed === 'object' &&
        ('code' in parsed || 'message' in parsed)
      ) {
        return parsed;
      }
    } catch {
      // Not a JSON RPC error string
    }
  }

  return null;
}

function makeId() {
  return `${Date.now()}-${Math.random().toString(36).slice(2, 8)}`;
}

export function classifyRpcError(err, method = 'node_rpc') {
  const timestamp = new Date().toISOString();
  const code = err?.code;
  const status = err?.response?.status;
  const rawMessage = err?.message || String(err || 'Unknown RPC error');
  const rpcError = parseRpcErrorPayload(err);

  const raw = {
    method,
    code: rpcError?.code ?? code,
    status,
    message: rpcError?.message ?? rawMessage,
  };

  if (EXTERNAL_API_METHODS.has(method)) {
    if (
      code === 'ECONNREFUSED' ||
      code === 'ENOTFOUND' ||
      code === 'EAI_AGAIN' ||
      /ECONNREFUSED|ENOTFOUND|Invalid URL/i.test(rawMessage)
    ) {
      return {
        id: makeId(),
        timestamp,
        severity: 'error',
        category: 'connection',
        method,
        code: code || 'ENOTFOUND',
        message: 'External data API unreachable',
        errorLine: `Could not reach upstream data API during ${method} (${rawMessage}).`,
        hint: 'Check internet connectivity and MEMPOOL_URL in dashboard/api/.env.',
        raw,
      };
    }

    if (
      code === 'ETIMEDOUT' ||
      code === 'ECONNABORTED' ||
      /timeout/i.test(rawMessage)
    ) {
      return {
        id: makeId(),
        timestamp,
        severity: 'error',
        category: 'timeout',
        method,
        code: code || 'ETIMEDOUT',
        message: 'External data API timeout',
        errorLine: `Upstream API request ${method} timed out (${rawMessage}).`,
        hint: 'Upstream Mempool or price API took too long to respond. Retry shortly or verify MEMPOOL_URL.',
        raw,
      };
    }

    if (status) {
      return {
        id: makeId(),
        timestamp,
        severity: 'error',
        category: 'unknown',
        method,
        code: status,
        message:
          status === 429 ? 'Upstream API rate limited' : 'Upstream API error',
        errorLine: `${method} failed with HTTP ${status} (${rawMessage}).`,
        hint:
          status === 429
            ? 'Too many requests to upstream API; wait for the rate limit window to reset.'
            : 'Check upstream API availability and dashboard/api/.env configuration.',
        raw,
      };
    }

    return {
      id: makeId(),
      timestamp,
      severity: 'error',
      category: 'unknown',
      method,
      code,
      message: 'Data fetch failed',
      errorLine: `${method}: ${rawMessage}`,
      hint: 'Inspect Technical Details and check dashboard API logs.',
      raw,
    };
  }

  if (
    code === 'ECONNREFUSED' ||
    code === 'ENOTFOUND' ||
    code === 'EAI_AGAIN' ||
    /ECONNREFUSED|Invalid URL/i.test(rawMessage)
  ) {
    return {
      id: makeId(),
      timestamp,
      severity: 'warning',
      category: 'connection',
      method,
      code: code || 'ECONNREFUSED',
      message: 'Node RPC offline',
      errorLine: `Could not connect to node RPC during ${method} (${rawMessage}).`,
      hint: 'Start your Bitcoin / Braidpool node and verify BRAIDPOOL_URL in dashboard/api/.env.',
      raw,
    };
  }

  if (
    code === 'ETIMEDOUT' ||
    code === 'ECONNABORTED' ||
    /timeout/i.test(rawMessage)
  ) {
    return {
      id: `${Date.now()}-${Math.random().toString(36).slice(2, 8)}`,
      timestamp,
      severity: 'error',
      category: 'timeout',
      method,
      code: code || 'ETIMEDOUT',
      message: 'Node RPC timeout',
      errorLine: `RPC call ${method} timed out (${rawMessage}).`,
      hint: 'The node may be under heavy load or syncing. Check node CPU/disk I/O and RPC timeout.',
      raw,
    };
  }

  if (
    status === 401 ||
    status === 403 ||
    /401|403|unauthorized/i.test(rawMessage)
  ) {
    return {
      id: `${Date.now()}-${Math.random().toString(36).slice(2, 8)}`,
      timestamp,
      severity: 'error',
      category: 'auth',
      method,
      code: status || 401,
      message: 'Node RPC authentication failed',
      errorLine: `RPC server rejected credentials for ${method} (HTTP ${status || 401}).`,
      hint: 'Check RPC_USER and RPC_PASS in dashboard/api/.env match your node configuration.',
      raw,
    };
  }

  if (rpcError) {
    if (rpcError.code === -28) {
      return {
        id: `${Date.now()}-${Math.random().toString(36).slice(2, 8)}`,
        timestamp,
        severity: 'warning',
        category: 'warmup',
        method,
        code: rpcError.code,
        message: 'Node is starting up',
        errorLine:
          rpcError.message || 'Node is warming up or loading block index.',
        hint: 'Wait for the Bitcoin / Braidpool node to finish loading or reindexing blocks.',
        raw,
      };
    }

    return {
      id: `${Date.now()}-${Math.random().toString(36).slice(2, 8)}`,
      timestamp,
      severity: 'error',
      category: 'rpc',
      method,
      code: rpcError.code,
      message:
        rpcError.code === -32601
          ? 'RPC method not supported'
          : 'Node RPC error',
      errorLine: `${rpcError.message || rawMessage}${rpcError.code !== undefined ? ` (code ${rpcError.code})` : ''}`,
      hint: 'Check node RPC configuration, sync status, and node debug logs.',
      raw,
    };
  }

  return {
    id: `${Date.now()}-${Math.random().toString(36).slice(2, 8)}`,
    timestamp,
    severity: 'error',
    category: 'unknown',
    method,
    code,
    message: 'Node data fetch failed',
    errorLine: `${method}: ${rawMessage}`,
    hint: 'Inspect Technical Details below and check the node and dashboard API logs.',
    raw,
  };
}

export function setLatestNodeHealthPayload(payload) {
  latestNodeHealthPayload = payload;
  latestActiveNodeError = null;
}

export function recordNodeHealthError(err, method = 'node_rpc') {
  const classified = classifyRpcError(err, method);
  latestActiveNodeError = classified;
  nodeErrorLogs.unshift(classified);
  if (nodeErrorLogs.length > MAX_LOG_ENTRIES) {
    nodeErrorLogs.length = MAX_LOG_ENTRIES;
  }
  return classified;
}

export function getNodeHealthDiagnostics() {
  return {
    latestPayload: latestNodeHealthPayload,
    activeError: latestActiveNodeError,
    logs: [...nodeErrorLogs],
  };
}

export function setStreamError(source, errorPayload) {
  activeStreamErrors.set(source, errorPayload);
}

export function clearStreamError(source) {
  activeStreamErrors.delete(source);
}

export function getActiveStreamErrors() {
  return Array.from(activeStreamErrors.values());
}
