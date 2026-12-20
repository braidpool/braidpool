import '@testing-library/jest-dom';
import { render, screen, fireEvent, waitFor } from '@testing-library/react';
import ContextualError from '../ContextualError';

describe('ContextualError', () => {
  const mockWriteText = jest.fn();

  beforeEach(() => {
    jest.clearAllMocks();
    Object.assign(navigator, {
      clipboard: {
        writeText: mockWriteText,
      },
    });
  });

  it('renders error message without More info button when details are omitted', () => {
    render(<ContextualError message="WebSocket connection failed" />);

    expect(screen.getByText('WebSocket connection failed')).toBeInTheDocument();
    expect(screen.queryByText('More info')).not.toBeInTheDocument();
  });

  it('toggles technical details panel when More info is clicked', () => {
    render(
      <ContextualError
        message="Connection error"
        details={{ code: 500, endpoint: 'ws://localhost:8080' }}
      />
    );

    const toggleBtn = screen.getByRole('button', { name: /more info/i });
    expect(toggleBtn).toHaveAttribute('aria-expanded', 'false');
    expect(screen.queryByText('Technical Details')).not.toBeInTheDocument();

    fireEvent.click(toggleBtn);

    expect(toggleBtn).toHaveAttribute('aria-expanded', 'true');
    expect(screen.getByText('Less info')).toBeInTheDocument();
    expect(screen.getByText('Technical Details')).toBeInTheDocument();
    expect(screen.getByText(/"code": 500/)).toBeInTheDocument();

    fireEvent.click(toggleBtn);
    expect(screen.queryByText('Technical Details')).not.toBeInTheDocument();
  });

  it('copies details to clipboard when Copy button is clicked', async () => {
    mockWriteText.mockResolvedValueOnce(undefined);

    render(
      <ContextualError
        message="RPC Error"
        details="Make sure the node is running"
      />
    );

    fireEvent.click(screen.getByRole('button', { name: /more info/i }));
    fireEvent.click(screen.getByRole('button', { name: /copy/i }));

    await waitFor(() => {
      expect(mockWriteText).toHaveBeenCalledWith(
        'Make sure the node is running'
      );
      expect(screen.getByText('Copied!')).toBeInTheDocument();
    });
  });

  it('renders warning styling and hides suggestion until expanded', () => {
    render(
      <ContextualError
        severity="warning"
        message="Backend offline"
        hint="Start the dashboard API and node to view live data."
      />
    );

    const banner = screen.getByRole('status');
    expect(banner).toHaveClass(
      'bg-[#d4a017]/15',
      'border-[#d4a017]/80',
      'text-[#f3d27a]'
    );
    expect(screen.getByText('Backend offline')).toBeInTheDocument();
    expect(
      screen.queryByText('Start the dashboard API and node to view live data.')
    ).not.toBeInTheDocument();

    fireEvent.click(screen.getByRole('button', { name: /more info/i }));
    expect(screen.getByText('Possible fix:')).toBeInTheDocument();
    expect(
      screen.getByText('Start the dashboard API and node to view live data.')
    ).toBeInTheDocument();
  });

  it('defaults to alert role with bold red border error styling when severity is omitted', () => {
    render(<ContextualError message="Node RPC failed" />);

    const banner = screen.getByRole('alert');
    expect(banner).toHaveClass(
      'bg-red-900/20',
      'border-red-500/70',
      'text-red-200'
    );
  });

  it('renders compact chip with Suggestion and Node Health link when showNodeHealthLink is true', () => {
    render(
      <ContextualError
        compact
        showNodeHealthLink
        severity="warning"
        message="Backend offline"
        hint="Start the local API to view live blocks."
        details={{ endpoint: 'http://localhost:8999/api/v1/blocks' }}
      />
    );

    expect(screen.getByRole('status')).toBeInTheDocument();
    expect(screen.queryByText('More info')).not.toBeInTheDocument();
    expect(
      screen.queryByText('Start the local API to view live blocks.')
    ).not.toBeInTheDocument();

    fireEvent.click(screen.getByRole('button', { name: /backend offline/i }));

    expect(screen.getByText('Possible fix:')).toBeInTheDocument();
    expect(
      screen.getByText('Start the local API to view live blocks.')
    ).toBeInTheDocument();
    expect(
      screen.getByRole('link', { name: /view details in node health/i })
    ).toHaveAttribute('href', '/node-health');
    expect(screen.queryByText('Technical Details')).not.toBeInTheDocument();
  });

  it('renders compact chip with inline Technical Details when showNodeHealthLink is omitted', () => {
    render(
      <ContextualError
        compact
        severity="error"
        message="Parse error"
        details={{ raw: 'bad-json' }}
      />
    );

    fireEvent.click(screen.getByRole('button', { name: /parse error/i }));
    expect(screen.getByText('Technical Details')).toBeInTheDocument();
    expect(screen.getByText(/bad-json/)).toBeInTheDocument();
  });

  it('downloads log file with warning_log_ prefix when severity is warning', () => {
    const createObjectURLMock = jest.fn(() => 'blob:mock-url');
    const revokeObjectURLMock = jest.fn();
    URL.createObjectURL = createObjectURLMock;
    URL.revokeObjectURL = revokeObjectURLMock;

    const clickSpy = jest
      .spyOn(HTMLAnchorElement.prototype, 'click')
      .mockImplementation(() => {});
    const appendSpy = jest.spyOn(document.body, 'appendChild');

    render(
      <ContextualError
        severity="warning"
        message="Backend not connected"
        details={{ endpoint: 'ws://localhost:5000' }}
      />
    );

    fireEvent.click(screen.getByRole('button', { name: /more info/i }));
    fireEvent.click(screen.getByRole('button', { name: /download/i }));

    const anchor = appendSpy.mock.calls
      .map(([node]) => node)
      .find(
        (node): node is HTMLAnchorElement => node instanceof HTMLAnchorElement
      );

    expect(anchor).toBeDefined();
    expect(anchor?.download).toMatch(/^warning_log_.*\.txt$/);
    expect(clickSpy).toHaveBeenCalledTimes(1);
    expect(revokeObjectURLMock).toHaveBeenCalledWith('blob:mock-url');

    clickSpy.mockRestore();
    appendSpy.mockRestore();
  });

  it('downloads log file with error_log_ prefix by default', () => {
    const createObjectURLMock = jest.fn(() => 'blob:mock-url');
    const revokeObjectURLMock = jest.fn();
    URL.createObjectURL = createObjectURLMock;
    URL.revokeObjectURL = revokeObjectURLMock;

    const clickSpy = jest
      .spyOn(HTMLAnchorElement.prototype, 'click')
      .mockImplementation(() => {});
    const appendSpy = jest.spyOn(document.body, 'appendChild');

    render(
      <ContextualError message="Node RPC failed" details={{ code: -28 }} />
    );

    fireEvent.click(screen.getByRole('button', { name: /more info/i }));
    fireEvent.click(screen.getByRole('button', { name: /download/i }));

    const anchor = appendSpy.mock.calls
      .map(([node]) => node)
      .find(
        (node): node is HTMLAnchorElement => node instanceof HTMLAnchorElement
      );

    expect(anchor).toBeDefined();
    expect(anchor?.download).toMatch(/^error_log_.*\.txt$/);
    expect(clickSpy).toHaveBeenCalledTimes(1);
    expect(revokeObjectURLMock).toHaveBeenCalledWith('blob:mock-url');

    clickSpy.mockRestore();
    appendSpy.mockRestore();
  });
});
