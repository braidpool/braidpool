import {
  classifyRpcError,
  clearStreamError,
  getActiveStreamErrors,
  getNodeHealthDiagnostics,
  recordNodeHealthError,
  setStreamError,
} from '../classifyRpcError';

describe('classifyRpcError', () => {
  it('classifies Node RPC ECONNREFUSED as warning ("Node RPC offline")', () => {
    const err = Object.assign(
      new Error('connect ECONNREFUSED 127.0.0.1:8332'),
      {
        code: 'ECONNREFUSED',
      }
    );
    const result = classifyRpcError(err, 'fetchHashrateStats');

    expect(result.severity).toBe('warning');
    expect(result.category).toBe('connection');
    expect(result.message).toBe('Node RPC offline');
    expect(result.method).toBe('fetchHashrateStats');
  });

  it('classifies Node RPC HTTP 401 as error ("Node RPC authentication failed")', () => {
    const err = Object.assign(
      new Error('Request failed with status code 401'),
      {
        response: { status: 401 },
      }
    );
    const result = classifyRpcError(err, 'fetchAllNodeData');

    expect(result.severity).toBe('error');
    expect(result.category).toBe('auth');
    expect(result.message).toBe('Node RPC authentication failed');
  });

  it('classifies Bitcoin Core warmup code -28 as warning', () => {
    const err = {
      message: 'Loading block index...',
      response: {
        status: 500,
        data: { error: { code: -28, message: 'Loading block index...' } },
      },
    };
    const result = classifyRpcError(err, 'fetchBlockDetails');

    expect(result.severity).toBe('warning');
    expect(result.category).toBe('warmup');
    expect(result.message).toBe('Node is starting up');
  });

  it('classifies external API connection failures accurately without labeling them Node RPC', () => {
    const err = Object.assign(
      new Error('getaddrinfo ENOTFOUND mempool.space'),
      {
        code: 'ENOTFOUND',
      }
    );
    const result = classifyRpcError(err, 'fetchMempoolStats');

    expect(result.severity).toBe('error');
    expect(result.message).toBe('External data API unreachable');
    expect(result.errorLine).toContain('fetchMempoolStats');
  });

  it('classifies external API HTTP 429 rate limits', () => {
    const err = Object.assign(new Error('Too Many Requests'), {
      response: { status: 429 },
    });
    const result = classifyRpcError(err, 'fetchReward');

    expect(result.severity).toBe('error');
    expect(result.message).toBe('Upstream API rate limited');
  });

  it('records diagnostics and tracks active stream errors per source', () => {
    const err = Object.assign(new Error('RPC timeout'), { code: 'ETIMEDOUT' });
    const entry = recordNodeHealthError(err, 'fetchLatencyData');
    const diagnostics = getNodeHealthDiagnostics();

    expect(diagnostics.activeError?.id).toBe(entry.id);
    expect(diagnostics.logs[0]?.id).toBe(entry.id);

    const payload = {
      type: 'error',
      data: { id: entry.id, source: 'latency', message: entry.errorLine },
    };
    setStreamError('latency', payload);
    expect(getActiveStreamErrors()).toContainEqual(payload);

    clearStreamError('latency');
    expect(getActiveStreamErrors()).not.toContainEqual(payload);
  });
});
