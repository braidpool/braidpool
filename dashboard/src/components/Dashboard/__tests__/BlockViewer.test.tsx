import '@testing-library/jest-dom';
import { render, screen, waitFor, fireEvent } from '@testing-library/react';
import BlockViewer from '../BlockViewer';
import * as Utils from '../Utils';
import { Block } from '../Types';

// Mock WebSocket for testing
const originalWebSocket = global.WebSocket;

class MockWebSocket {
  onopen: Function | null = () => {};
  onmessage: Function | null = () => {};
  onerror: Function | null = () => {};
  onclose: Function | null = () => {};
  protected timers: ReturnType<typeof setTimeout>[] = [];
  close = jest.fn(() => {
    this.timers.forEach(clearTimeout);
    this.timers = [];
  });
  send = jest.fn();
  readyState = 1;
  url: string;

  protected schedule(fn: () => void, ms: number) {
    this.timers.push(setTimeout(fn, ms));
  }

  constructor(url: string) {
    if (
      !url.startsWith('ws://') &&
      !url.startsWith('wss://') &&
      !url.startsWith('http://') &&
      !url.startsWith('https://')
    ) {
      throw new SyntaxError('Invalid WebSocket URL');
    }
    this.url = url;
    this.schedule(() => this.onopen?.({}), 10); // Simulate connection open
  }
}

global.WebSocket = MockWebSocket as any;

jest.mock('../RecentBlocksTable', () => () => (
  <div data-testid="recent-blocks-table" />
));
jest.mock('../BlockDialog', () => ({ hash, onClose }: any) => (
  <div data-testid="block-dialog">
    Block Dialog: {hash}
    <button onClick={onClose}>Close</button>
  </div>
));

jest.mock('../../../theme/colors', () => ({
  primary: '#ff0000',
  paper: '#121212',
}));

describe('BlockViewer Component', () => {
  const createMockBlock = (id: string, height: number): Block => ({
    id,
    height,
    version: 1,
    timestamp: Date.now(),
    bits: 0,
    nonce: 0,
    difficulty: 0,
    merkle_root: '',
    tx_count: 100,
    size: 1000,
    weight: 2000,
    previousblockhash: 'prev',
    mediantime: Date.now(),
    stale: false,
    extras: {
      reward: 625000000,
      coinbaseRaw: '',
      orphans: [],
      medianFee: 12,
      feeRange: [10, 20, 15],
      totalFees: 0,
      avgFee: 0,
      avgFeeRate: 0,
      utxoSetChange: 0,
      avgTxSize: 0,
      totalInputs: 0,
      totalOutputs: 0,
      totalOutputAmt: 0,
      segwitTotalTxs: 0,
      segwitTotalSize: 0,
      segwitTotalWeight: 0,
      virtualSize: 0,
      coinbaseAddress: '',
      coinbaseAddresses: [],
      coinbaseSignature: '',
      coinbaseSignatureAscii: '',
    },
  });

  const mockBlocks = [
    createMockBlock('abc123', 12345),
    createMockBlock('def456', 12344),
  ];

  beforeEach(() => {
    global.WebSocket = MockWebSocket as any;
    jest.spyOn(Utils, 'fetchPreviousBlocks').mockResolvedValue(mockBlocks);
  });

  afterEach(() => {
    jest.restoreAllMocks();
  });

  afterAll(() => {
    global.WebSocket = originalWebSocket;
  });

  it('shows loading state initially', async () => {
    render(<BlockViewer />);
    expect(screen.getByText(/loading blocks/i)).toBeInTheDocument();
    await waitFor(() =>
      expect(screen.queryByText(/loading blocks/i)).not.toBeInTheDocument()
    );
  });

  it('displays fetched blocks after loading', async () => {
    render(<BlockViewer />);
    await waitFor(() => {
      expect(screen.getByText(/block explorer/i)).toBeInTheDocument();
      expect(screen.getByTestId('recent-blocks-table')).toBeInTheDocument();
    });
  });

  it('shows "No blocks available" if fetch returns empty array', async () => {
    (Utils.fetchPreviousBlocks as jest.Mock).mockResolvedValue([]);
    render(<BlockViewer />);
    await waitFor(() => {
      expect(screen.getByText(/no blocks available/i)).toBeInTheDocument();
    });
  });

  it('shows compact warning icon button and reveals details on click when backend is unreachable', async () => {
    (Utils.fetchPreviousBlocks as jest.Mock).mockRejectedValue(
      new Error('Failed to fetch')
    );
    render(<BlockViewer />);
    await waitFor(() => {
      expect(screen.getByRole('status')).toBeInTheDocument();
      expect(
        screen.getByRole('button', { name: /service offline/i })
      ).toBeInTheDocument();
    });
    expect(
      screen.queryByText(/start the local block\/mempool api/i)
    ).not.toBeInTheDocument();

    fireEvent.click(screen.getByRole('button', { name: /service offline/i }));
    expect(screen.getByText('Error:')).toBeInTheDocument();
    expect(screen.getByText(/could not reach/i)).toBeInTheDocument();
    expect(screen.getByText('Possible fix:')).toBeInTheDocument();
    expect(
      screen.getByText(/start the local block\/mempool api/i)
    ).toBeInTheDocument();
    expect(
      screen.queryByRole('link', { name: /view details in node health/i })
    ).not.toBeInTheDocument();
  });

  it('shows compact error icon button when backend returns a server error', async () => {
    (Utils.fetchPreviousBlocks as jest.Mock).mockRejectedValue(
      new Error('Network response was not ok')
    );
    render(<BlockViewer />);
    await waitFor(() => {
      expect(screen.getByRole('alert')).toBeInTheDocument();
    });
    const chip = screen.getByRole('button', {
      name: /failed to load blocks/i,
    });
    expect(chip).toBeInTheDocument();

    fireEvent.click(chip);
    expect(
      screen.getByRole('link', { name: /view details in node health/i })
    ).toHaveAttribute('href', '/node-health');
  });

  it('shows Last updated timestamp once blocks are loaded', async () => {
    render(<BlockViewer />);
    await waitFor(() => {
      expect(screen.getByText(/last updated:/i)).toBeInTheDocument();
    });
  });

  it('keeps blocks visible and shows compact warning icon button on live WebSocket disconnect', async () => {
    class DisconnectMockWebSocket extends MockWebSocket {
      constructor(url: string) {
        super(url);
        this.schedule(() => {
          this.onclose?.({ code: 1006, reason: '' });
        }, 25);
      }
    }

    global.WebSocket = DisconnectMockWebSocket as any;

    render(<BlockViewer />);
    await waitFor(() => {
      expect(screen.getByText(/block explorer/i)).toBeInTheDocument();
      expect(screen.getByRole('status')).toBeInTheDocument();
      expect(
        screen.getByRole('button', { name: /connection lost/i })
      ).toBeInTheDocument();
    });
  });

  it('opens block dialog when a block is clicked', async () => {
    render(<BlockViewer />);
    await waitFor(() => screen.getByText(/block explorer/i));
    const blockCard = screen.getAllByText(/txs/i)[0];
    fireEvent.click(blockCard);
    expect(await screen.findByTestId('block-dialog')).toBeInTheDocument();
    fireEvent.click(screen.getByText(/close/i));
    expect(screen.queryByTestId('block-dialog')).not.toBeInTheDocument();
  });

  it('shows WebSocket connected status', async () => {
    render(<BlockViewer />);
    await waitFor(() =>
      expect(screen.getByText(/connected/i)).toBeInTheDocument()
    );
  });

  it('shows WebSocket disconnected on error', async () => {
    class ErrorMockWebSocket extends MockWebSocket {
      constructor(url: string) {
        super(url);
        this.schedule(() => this.onerror?.(new Event('error')), 10);
      }
    }

    global.WebSocket = ErrorMockWebSocket as any;

    render(<BlockViewer />);
    await waitFor(() =>
      expect(screen.getByText(/disconnected/i)).toBeInTheDocument()
    );
  });

  it('processes new block from WebSocket message', async () => {
    class MessageMockWebSocket extends MockWebSocket {
      constructor(url: string) {
        super(url);
        this.schedule(() => {
          this.onmessage?.({
            data: JSON.stringify({
              block: createMockBlock('ws-new-block', 12346),
            }),
          });
        }, 20);
      }
    }

    global.WebSocket = MessageMockWebSocket as any;

    render(<BlockViewer />);
    await waitFor(() => {
      expect(screen.getByText(/connected/i)).toBeInTheDocument();
      expect(screen.getByTestId('recent-blocks-table')).toBeInTheDocument();
    });
  });
});
