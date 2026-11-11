import React, { useEffect, useRef, useState } from 'react';
import RecentBlocksTable from './RecentBlocksTable';
import colors from '../../theme/colors';
import { Block } from './Types';
import { fetchPreviousBlocks } from './Utils';
import BlockInfoDialog from './BlockDialog';
import { getBraidPoolBlocksUrl, WEBSOCKET_URLS } from '../../URLs';
import { Clock, Loader } from 'lucide-react';
import ContextualError, {
  ContextualErrorSeverity,
} from '../common/ContextualError';

const isNetworkConnectionError = (message: string): boolean =>
  /failed to fetch|networkerror|load failed|econnrefused|err_connection_refused/i.test(
    message
  );

const BlockViewer: React.FC = () => {
  const [nextBlock, setNextBlock] = useState<Block | null>(null);
  const [previousBlocks, setPreviousBlocks] = useState<Block[]>([]);
  const [isConnected, setIsConnected] = useState(false);
  const [isLoading, setIsLoading] = useState(true);
  const [selectedBlock, setSelectedBlock] = useState<string | null>(null);
  const [lastUpdated, setLastUpdated] = useState<string | null>(null);
  const [error, setError] = useState<string | null>(null);
  const [errorHint, setErrorHint] = useState<string | undefined>(undefined);
  const [errorLine, setErrorLine] = useState<string | undefined>(undefined);
  const [errorSeverity, setErrorSeverity] =
    useState<ContextualErrorSeverity>('error');
  const [errorDetails, setErrorDetails] = useState<unknown>(undefined);

  const hasConnectedRef = useRef(false);
  const errorSourceRef = useRef<'http' | 'ws' | null>(null);

  const setBanner = (
    message: string,
    severity: ContextualErrorSeverity,
    hint: string,
    details: unknown,
    errLine?: string
  ) => {
    setError(message);
    setErrorSeverity(severity);
    setErrorHint(hint);
    setErrorDetails(details);
    setErrorLine(errLine);
  };

  const clearBanner = (source?: 'http' | 'ws') => {
    if (source === 'http' && errorSourceRef.current === 'ws') return;
    errorSourceRef.current = null;
    setError(null);
    setErrorHint(undefined);
    setErrorDetails(undefined);
    setErrorLine(undefined);
  };

  useEffect(() => {
    let isMounted = true;

    const getBlocks = async () => {
      setIsLoading(true);
      try {
        const data = await fetchPreviousBlocks();
        if (!isMounted) return;
        setPreviousBlocks(data);
        setLastUpdated(new Date().toLocaleTimeString());
        clearBanner('http');
      } catch (err) {
        if (!isMounted) return;
        console.log('Could not load blocks');
        const message =
          err instanceof Error ? err.message : 'Failed to load blocks';
        const isOffline = isNetworkConnectionError(message);
        const blocksEndpoint = getBraidPoolBlocksUrl();
        let blocksHost = blocksEndpoint;
        try {
          blocksHost = new URL(blocksEndpoint).host;
        } catch {
          // Keep full endpoint if URL parsing fails
        }
        errorSourceRef.current = 'http';
        setBanner(
          isOffline
            ? `Service offline (${blocksHost})`
            : 'Failed to load blocks',
          isOffline ? 'warning' : 'error',
          isOffline
            ? `Start the local block/mempool API at ${blocksHost} to view live blocks.`
            : `The server returned an error (${message}).`,
          {
            component: 'BlockViewer',
            action: 'fetchPreviousBlocks',
            endpoint: blocksEndpoint,
            method: 'GET',
            error: message,
          },
          isOffline ? `Could not reach ${blocksEndpoint}` : undefined
        );
      } finally {
        if (isMounted) {
          setIsLoading(false);
        }
      }
    };

    getBlocks();

    return () => {
      isMounted = false;
    };
  }, []);

  // Setup WebSocket for next block updates via mempool API - Note - it shows 8080but works as backend for API's websocket
  useEffect(() => {
    let isMounted = true;
    const socket = new WebSocket(WEBSOCKET_URLS.BLOCK_VIEWER_WEBSOCKET);

    socket.onopen = () => {
      if (!isMounted) return;
      hasConnectedRef.current = true;
      setIsConnected(true);
      socket.send(
        JSON.stringify({
          action: 'want',
          data: ['blocks'],
        })
      );
    };

    socket.onmessage = (event: MessageEvent) => {
      if (!isMounted) return;
      try {
        const data = JSON.parse(event.data);

        if (data.type === 'error') {
          const msg =
            typeof data.data === 'string'
              ? data.data
              : data.data?.message || data.message || 'Unknown backend error';
          errorSourceRef.current = 'ws';
          setBanner('Stream error', 'error', `Backend reported: ${msg}`, {
            component: 'BlockViewer',
            endpoint: WEBSOCKET_URLS.BLOCK_VIEWER_WEBSOCKET,
            payload: data,
          });
          return;
        }

        if (data.block) {
          setNextBlock(data.block);
          setLastUpdated(new Date().toLocaleTimeString());
          clearBanner();
          // Add to previous blocks if not already there
          setPreviousBlocks((prev) => {
            const exists = prev.some((b) => b.id === data.block.id);
            if (!exists) {
              return [data.block, ...prev.slice(0, 14)]; // Keep only 15 blocks
            }
            return prev;
          });
        }
      } catch (err) {
        console.error('Failed to parse WS message', err);
        errorSourceRef.current = 'ws';
        setBanner(
          'Invalid stream data',
          'error',
          'The block stream sent malformed data. Check Technical Details below.',
          {
            component: 'BlockViewer',
            endpoint: WEBSOCKET_URLS.BLOCK_VIEWER_WEBSOCKET,
            rawData: event.data,
            error: err instanceof Error ? err.message : String(err),
          }
        );
      }
    };

    socket.onerror = (err) => {
      if (!isMounted) return;
      console.error('WebSocket error:', err);
      setIsConnected(false);
      setError((prev) => {
        if (prev) return prev;
        errorSourceRef.current = 'ws';
        setErrorSeverity('warning');
        setErrorHint(
          'Start the local block WebSocket service to receive live block updates.'
        );
        setErrorLine(
          `WebSocket at ${WEBSOCKET_URLS.BLOCK_VIEWER_WEBSOCKET} is not responding.`
        );
        setErrorDetails(undefined);
        return 'Live stream offline';
      });
    };

    socket.onclose = (event: CloseEvent) => {
      if (!isMounted) return;
      setIsConnected(false);
      console.log('WebSocket disconnected');
      if (hasConnectedRef.current) {
        errorSourceRef.current = 'ws';
        setBanner(
          'Connection lost',
          'warning',
          'Restart the backend service to resume live updates.',
          undefined,
          `WebSocket closed (code ${event?.code}: ${event?.reason || 'Connection closed'}).`
        );
      }
    };

    return () => {
      isMounted = false;
      socket.onopen = null;
      socket.onmessage = null;
      socket.onerror = null;
      socket.onclose = null;
      if (socket.readyState === WebSocket.OPEN) {
        socket.close();
      }
    };
  }, []);

  if (isLoading) {
    return (
      <div className="flex items-center justify-center h-full w-full">
        <div className="flex flex-col items-center">
          <Loader className="h-8 w-8 text-[#0077B6] animate-spin" />
          <p className="mt-4 text-[#0077B6]">Loading blocks...</p>
        </div>
      </div>
    );
  }

  // Combine next block with previous blocks and avoid duplicates
  const allBlocks = nextBlock
    ? [nextBlock, ...previousBlocks.filter((b) => b.id !== nextBlock.id)]
    : previousBlocks;

  if (allBlocks.length === 0) {
    return (
      <div className="max-w-screen w-full p-4">
        <div className="flex flex-wrap items-start justify-between gap-2 mb-4">
          <h2 className="text-white text-xl font-bold">Block Explorer</h2>
          {error && (
            <ContextualError
              compact
              align="right"
              showNodeHealthLink={errorSeverity === 'error'}
              severity={errorSeverity}
              message={error}
              errorLine={errorLine}
              hint={errorHint}
              details={errorDetails}
            />
          )}
        </div>
        <div className="flex items-center justify-center py-12 text-gray-400 text-sm">
          No blocks available
        </div>
      </div>
    );
  }

  // Calculate maximum block size for relative sizing
  const maxBlockSize = Math.max(...allBlocks.map((block) => block.size), 1);

  return (
    <div className="max-w-screen w-full overflow-x-hidden">
      <div className="p-4">
        <div className="flex flex-wrap items-start justify-between gap-2 mb-4">
          <h2 className="text-white text-xl font-bold">Block Explorer</h2>
          <div className="flex flex-col items-end gap-2">
            {lastUpdated && (
              <div className="flex items-center gap-1.5 text-sm text-gray-500">
                <Clock className="w-3.5 h-3.5" />
                <span>Last updated: {lastUpdated}</span>
              </div>
            )}
            {error && (
              <ContextualError
                compact
                align="right"
                showNodeHealthLink={errorSeverity === 'error'}
                severity={errorSeverity}
                message={error}
                errorLine={errorLine}
                hint={errorHint}
                details={errorDetails}
              />
            )}
          </div>
        </div>
        <div
          className="flex items-end gap-4 overflow-x-auto pb-4"
          style={{
            scrollbarWidth: 'thin',
            scrollbarColor: `${colors.primary} ${colors.paper}`,
          }}
        >
          {allBlocks.map((block, idx) => {
            const feeRange = block.extras?.feeRange?.map((fee) =>
              Math.round(fee)
            );
            const minFee = feeRange ? Math.min(...feeRange) : 0;
            const maxFee = feeRange ? Math.max(...feeRange) : 0;
            const blockHeightPercent = Math.min(
              100,
              (block.size / maxBlockSize) * 100
            );

            return (
              <div
                key={block.id}
                className="flex flex-col items-center min-w-[180px]"
              >
                {/* Highlight the next block */}
                {idx === 0 && nextBlock && (
                  <div className="text-green-400 text-xs mb-1">Next</div>
                )}

                {/* Block visualization */}
                <div
                  className={`w-full rounded-t-md ${idx === 0 ? 'bg-green-500' : 'bg-blue-500'} relative overflow-hidden transition-all duration-300`}
                  style={{
                    height: `${blockHeightPercent}%`,
                    minHeight: '80px',
                  }}
                  onClick={() => setSelectedBlock(block.id)}
                >
                  <div className="absolute bottom-0 left-0 right-0 p-2 bg-black bg-opacity-50">
                    <div className="text-white text-center font-bold">
                      {(block.extras?.reward / 100000000).toFixed(2) || 0} BTC
                    </div>
                    <div className="text-white text-center text-sm">
                      {block.tx_count.toLocaleString()} txs
                    </div>
                  </div>
                </div>

                {/* Block footer */}
                <div className="w-full bg-gray-800 rounded-b-md p-3">
                  <div className="text-white text-center text-sm">
                    Height: {block.height}
                  </div>
                  <div className="text-yellow-400 text-center text-xs">
                    {minFee} - {maxFee} sat/vB
                  </div>
                  <div className="text-gray-400 text-center text-xs mt-1">
                    ~{Math.round(block.extras?.medianFee) || 0} sat/vB median
                  </div>
                </div>
              </div>
            );
          })}
        </div>

        <div className="text-gray-500 text-xs mt-2">
          {isConnected ? (
            <span className="text-green-400">●</span>
          ) : (
            <span className="text-red-400">●</span>
          )}{' '}
          {isConnected ? 'Connected' : 'Disconnected'}
        </div>
      </div>
      {selectedBlock && (
        <BlockInfoDialog
          hash={selectedBlock}
          onClose={() => setSelectedBlock(null)}
        />
      )}
      <RecentBlocksTable blocks={allBlocks} />
    </div>
  );
};

export default BlockViewer;
