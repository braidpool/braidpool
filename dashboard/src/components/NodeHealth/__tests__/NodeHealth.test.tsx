import { render, screen, act, fireEvent } from '@testing-library/react';
import '@testing-library/jest-dom';
import NodeHealth from '../NodeHealth';

class WebSocketMock {
  static instances: WebSocketMock[] = [];
  private _readyState: number = WebSocket.CONNECTING; // Explicitly type as number

  constructor() {
    WebSocketMock.instances.push(this);
    setTimeout(() => {
      this._readyState = WebSocket.OPEN;
      this.onopen?.();
    }, 10);
  }

  get readyState(): number {
    return this._readyState;
  }
  onopen: (() => void) | null = null;
  onmessage: ((event: { data: string }) => void) | null = null;
  onerror: ((event: Event) => void) | null = null;
  onclose: (() => void) | null = null;

  send = jest.fn();
  close = jest.fn(() => {
    this._readyState = WebSocket.CLOSED;
    this.onclose?.();
  });
}

beforeAll(() => {
  global.WebSocket = WebSocketMock as any;
});

afterEach(() => {
  WebSocketMock.instances = [];
  jest.clearAllMocks();
});

const mockData = {
  type: 'node_health_data',
  data: {
    blockchainInfo: {
      blocks: 100,
      headers: 100,
      size_on_disk: 1073741824,
      bestblockhash: 'abcd1234efgh5678ijkl9012mnop3456qrst7890uvwx',
      chain: 'main',
      verificationprogress: 0.99,
      difficulty: 1234567,
      pruned: false,
    },
    peerInfo: [{ id: 1, addr: '127.0.0.1', subver: 'v0.1', pingtime: 0.1 }],
    networkInfo: {
      connections: 10,
      connections_in: 4,
      connections_out: 6,
    },
    mempoolInfo: {
      size: 5,
      usage: 1000000,
      maxmempool: 3000000,
    },
    netTotals: {
      totalbytesrecv: 1000,
      totalbytessent: 2000,
    },
    lastUpdated: new Date().toISOString(),
  },
};

describe('NodeHealth - WebSocket', () => {
  it('renders loading state initially', () => {
    render(<NodeHealth />);
    expect(screen.getByText(/Loading.../i)).toBeInTheDocument();
  });

  it('renders blockchain tab after receiving data', async () => {
    render(<NodeHealth />);
    const ws = WebSocketMock.instances[0];

    await act(async () => {
      ws.onmessage?.({ data: JSON.stringify(mockData) });
    });

    expect(screen.getByText(/block height/i)).toBeInTheDocument();
  });
  it('handles WebSocket error ', async () => {
    render(<NodeHealth />);
    const ws = WebSocketMock.instances[0];

    await act(() => {
      ws.onerror?.(new Event('error'));
    });

    expect(screen.getByText(/Node Diagnostics & Logs/i)).toBeInTheDocument();
    expect(screen.getByText(/Backend offline/i)).toBeInTheDocument();
  });

  it('displays node_health_error diagnostics when node RPC fails', async () => {
    render(<NodeHealth />);
    const ws = WebSocketMock.instances[0];

    await act(async () => {
      ws.onmessage?.({
        data: JSON.stringify({
          type: 'node_health_error',
          data: {
            error: {
              id: 'err-1',
              timestamp: '2026-12-09T12:00:00.000Z',
              severity: 'error',
              category: 'auth',
              method: 'fetchAllNodeData',
              code: 401,
              message: 'Node RPC authentication failed',
              errorLine:
                'RPC server rejected credentials for fetchAllNodeData (HTTP 401).',
              hint: 'Check RPC_USER and RPC_PASS in dashboard/api/.env match your node configuration.',
              raw: { method: 'fetchAllNodeData', status: 401 },
            },
            logs: [
              {
                id: 'err-1',
                timestamp: '2026-12-09T12:00:00.000Z',
                severity: 'error',
                category: 'auth',
                method: 'fetchAllNodeData',
                code: 401,
                message: 'Node RPC authentication failed',
                errorLine:
                  'RPC server rejected credentials for fetchAllNodeData (HTTP 401).',
                hint: 'Check RPC_USER and RPC_PASS in dashboard/api/.env match your node configuration.',
                raw: { method: 'fetchAllNodeData', status: 401 },
              },
            ],
          },
        }),
      });
    });

    expect(
      screen.getByText(/Node RPC authentication failed/i)
    ).toBeInTheDocument();
    expect(screen.getByText('fetchAllNodeData')).toBeInTheDocument();
    expect(
      screen.getByText(/RPC server rejected credentials for fetchAllNodeData/i)
    ).toBeInTheDocument();
    fireEvent.click(screen.getByRole('button', { name: /details/i }));
    expect(screen.getByText('Technical Details')).toBeInTheDocument();
  });

  it('shows live node warnings in Logs / Diagnostics sub-tab', async () => {
    render(<NodeHealth />);
    const ws = WebSocketMock.instances[0];

    const dataWithWarnings = {
      ...mockData,
      data: {
        ...mockData.data,
        blockchainInfo: {
          ...mockData.data.blockchainInfo,
          blocks: 90,
          headers: 100,
        },
        networkInfo: {
          ...mockData.data.networkInfo,
          connections: 0,
          warnings: 'Warning: unknown block rules activated',
        },
      },
    };

    await act(async () => {
      ws.onmessage?.({ data: JSON.stringify(dataWithWarnings) });
    });

    fireEvent.click(screen.getByText(/Logs \/ Diagnostics/i));

    expect(screen.getByText(/Node network warning/i)).toBeInTheDocument();
    expect(screen.getByText(/No connected peers/i)).toBeInTheDocument();
    expect(
      screen.getByText(/Node syncing behind chain tip/i)
    ).toBeInTheDocument();
  });

  it('handles WebSocket close event', async () => {
    render(<NodeHealth />);
    const ws = WebSocketMock.instances[0];

    await act(() => {
      ws.close();
    });

    expect(ws.readyState).toBe(WebSocket.CLOSED);
  });

  it('switches tabs correctly', async () => {
    render(<NodeHealth />);
    const ws = WebSocketMock.instances[0];

    await act(async () => {
      ws.onmessage?.({ data: JSON.stringify(mockData) });
    });

    const peersTab = screen.getByText(/peers/i);
    await act(() => {
      peersTab.click();
    });

    expect(screen.getByText(/127.0.0.1/i)).toBeInTheDocument();
  });

  it('deduplicates repeated logs with count badge and filters by All, Errors, and Warnings', async () => {
    render(<NodeHealth />);
    const ws = WebSocketMock.instances[0];

    await act(async () => {
      ws.onmessage?.({
        data: JSON.stringify({
          type: 'node_health_error',
          data: {
            error: null,
            logs: [
              {
                id: 'warn-1',
                timestamp: '2026-12-09T12:00:00.000Z',
                severity: 'warning',
                category: 'connection',
                method: 'fetchAllNodeData',
                code: 'ECONNREFUSED',
                message: 'Node RPC offline',
                errorLine:
                  'Could not connect to node RPC during fetchAllNodeData.',
                raw: { code: 'ECONNREFUSED' },
              },
              {
                id: 'warn-2',
                timestamp: '2026-12-09T12:01:00.000Z',
                severity: 'warning',
                category: 'connection',
                method: 'fetchAllNodeData',
                code: 'ECONNREFUSED',
                message: 'Node RPC offline',
                errorLine:
                  'Could not connect to node RPC during fetchAllNodeData.',
                raw: { code: 'ECONNREFUSED' },
              },
              {
                id: 'err-1',
                timestamp: '2026-12-09T12:02:00.000Z',
                severity: 'error',
                category: 'auth',
                method: 'fetchAllNodeData',
                code: 401,
                message: 'Node RPC authentication failed',
                errorLine: 'RPC server rejected credentials (HTTP 401).',
                raw: { status: 401 },
              },
            ],
          },
        }),
      });
    });

    // Duplicate warnings collapse into a single row with repeat count 2
    expect(screen.getAllByText('Node RPC offline')).toHaveLength(1);
    expect(screen.getByLabelText('Repeated 2 times')).toBeInTheDocument();

    // Plain-text filter tabs with counts
    expect(screen.getByRole('tab', { name: 'All (2)' })).toBeInTheDocument();
    expect(screen.getByRole('tab', { name: 'Errors (1)' })).toBeInTheDocument();
    expect(
      screen.getByRole('tab', { name: 'Warnings (1)' })
    ).toBeInTheDocument();

    // Filter to Errors only
    fireEvent.click(screen.getByRole('tab', { name: 'Errors (1)' }));
    expect(
      screen.getByText('Node RPC authentication failed')
    ).toBeInTheDocument();
    expect(screen.queryByText('Node RPC offline')).not.toBeInTheDocument();

    // Filter to Warnings only
    fireEvent.click(screen.getByRole('tab', { name: 'Warnings (1)' }));
    expect(screen.getByText('Node RPC offline')).toBeInTheDocument();
    expect(
      screen.queryByText('Node RPC authentication failed')
    ).not.toBeInTheDocument();
  });

  it('auto-opens Logs / Diagnostics tab and highlights matching entry on ?errorId= even when node data is present', async () => {
    window.history.pushState({}, '', '/node-health?errorId=err-42');

    try {
      render(<NodeHealth />);
      const ws = WebSocketMock.instances[0];

      await act(async () => {
        ws.onmessage?.({ data: JSON.stringify(mockData) });
        ws.onmessage?.({
          data: JSON.stringify({
            type: 'node_health_error',
            data: {
              error: null,
              logs: [
                {
                  id: 'err-42',
                  timestamp: '2026-12-09T12:05:00.000Z',
                  severity: 'error',
                  category: 'timeout',
                  method: 'fetchLatencyData',
                  code: 'ETIMEDOUT',
                  message: 'Node RPC timeout',
                  errorLine: 'RPC call fetchLatencyData timed out.',
                  raw: { code: 'ETIMEDOUT' },
                },
              ],
            },
          }),
        });
        // Stream-scoped error broadcast should not be duplicated as a WebSocket row
        ws.onmessage?.({
          data: JSON.stringify({
            type: 'error',
            data: {
              id: 'err-42',
              source: 'latency',
              title: 'Node RPC timeout',
              message: 'RPC call fetchLatencyData timed out.',
            },
          }),
        });
      });

      expect(screen.getAllByText('Node RPC timeout')).toHaveLength(1);
      expect(screen.getByText('fetchLatencyData')).toBeInTheDocument();
      // Technical Details should stay collapsed until user clicks Details
      expect(screen.queryByText('Technical Details')).not.toBeInTheDocument();
    } finally {
      window.history.pushState({}, '', '/');
    }
  });
});
