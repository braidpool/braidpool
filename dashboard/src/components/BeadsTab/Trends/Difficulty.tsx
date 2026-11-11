import { useEffect, useRef, useState } from 'react';
import { Clock } from 'lucide-react';
import ContextualError, {
  ContextualErrorSeverity,
} from '../../common/ContextualError';
import AdvancedChart from '../AdvancedChart';
import { WEBSOCKET_URLS } from '@/URLs';

export const Difficulty = () => {
  const [isConnected, setIsConnected] = useState(false);
  const [error, setError] = useState<string | null>(null);
  const [errorDetails, setErrorDetails] = useState<unknown>(null);
  const [errorLine, setErrorLine] = useState<string | undefined>(undefined);
  const [errorSeverity, setErrorSeverity] =
    useState<ContextualErrorSeverity>('error');
  const [errorHint, setErrorHint] = useState<string | undefined>(undefined);
  const [errorId, setErrorId] = useState<string | null>(null);
  const [lastUpdated, setLastUpdated] = useState<string | null>(null);
  const wsRef = useRef<WebSocket | null>(null);
  const hasConnectedRef = useRef(false);
  const [chartData, setChartData] = useState<
    { value: number; timestamp: number }[]
  >([]);

  const clearErrorState = () => {
    setError(null);
    setErrorDetails(null);
    setErrorLine(undefined);
    setErrorSeverity('error');
    setErrorHint(undefined);
    setErrorId(null);
  };

  useEffect(() => {
    let isMounted = true;
    hasConnectedRef.current = false;
    const ws = new WebSocket(WEBSOCKET_URLS.MAIN_WEBSOCKET);
    wsRef.current = ws;

    ws.onopen = () => {
      if (!isMounted) return;
      hasConnectedRef.current = true;
      setIsConnected(true);
      clearErrorState();
    };

    ws.onerror = (error) => {
      console.error('[Difficulty] WebSocket error:', error);
      setIsConnected(false);
      setError('Backend offline');
      setErrorSeverity('warning');
      setErrorLine(
        `Could not connect to WebSocket at ${WEBSOCKET_URLS.MAIN_WEBSOCKET}.`
      );
      setErrorHint(
        'Start the dashboard API server to view network difficulty.'
      );
      setErrorDetails({
        component: 'Difficulty',
        endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
        eventType: error.type,
        readyState: ws.readyState,
      });
    };

    ws.onmessage = (event) => {
      if (!isMounted) return;
      try {
        const message = JSON.parse(event.data);
        if (message.type === 'error') {
          if (
            typeof message.data === 'object' &&
            message.data?.source &&
            message.data.source !== 'hashrate'
          ) {
            return;
          }
          const rawMsg =
            typeof message.data === 'string'
              ? message.data
              : message.data?.message || 'Unknown error';
          const shortTitle =
            (typeof message.data === 'object' && message.data?.title) ||
            (rawMsg.includes(': ') ? rawMsg.split(': ')[0] : rawMsg);
          const id =
            typeof message.data === 'object' && message.data?.id
              ? message.data.id
              : null;
          setError(shortTitle);
          setErrorSeverity('error');
          setErrorLine(rawMsg);
          setErrorHint(
            (typeof message.data === 'object' && message.data?.hint) ||
              'Check the dashboard API server logs and node connection.'
          );
          setErrorId(id);
          setErrorDetails({
            component: 'Difficulty',
            endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
            payload: message,
          });
          return;
        }
        if (message.type === 'hashrate_data') {
          const { networkDifficulty, timestamp } = message.data;

          setChartData((prevData) => {
            const newPoint = {
              value: parseFloat(networkDifficulty.toFixed(2)), // Trillion unit
              timestamp: new Date(timestamp).getTime(),
            };

            const updated = [...prevData, newPoint];
            return updated.slice(-10);
          });
          setLastUpdated(new Date().toLocaleTimeString());
          clearErrorState();
        }
      } catch (e) {
        console.error('[Difficulty] Message parse error:', e);
        setError('Failed to parse data');
        setErrorSeverity('error');
        setErrorLine('Received malformed JSON from the WebSocket stream.');
        setErrorHint('Check the dashboard API output for invalid payloads.');
        setErrorDetails({
          component: 'Difficulty',
          endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
          error: e instanceof Error ? e.message : String(e),
          rawPayload: event.data,
        });
      }
    };

    ws.onclose = (event?: CloseEvent) => {
      if (!isMounted) return;
      console.log('[Difficulty] WebSocket closed');
      setIsConnected(false);
      if (hasConnectedRef.current) {
        setError('Connection lost');
        setErrorSeverity('warning');
        setErrorLine(
          `WebSocket closed (code ${event?.code ?? 1006}: ${event?.reason || 'Connection closed'}).`
        );
        setErrorHint(
          'Restart the dashboard API server to resume difficulty updates.'
        );
        setErrorDetails({
          component: 'Difficulty',
          endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
          eventType: 'close',
          code: event?.code,
          reason: event?.reason || 'Connection closed',
        });
      }
    };

    return () => {
      isMounted = false;
      ws.onopen = null;
      ws.onclose = null;
      ws.onerror = null;
      ws.onmessage = null;
      if (ws.readyState === WebSocket.OPEN) {
        ws.close();
      }
    };
  }, []);

  return (
    <div className="space-y-6 ">
      {(lastUpdated || error) && (
        <div className="flex flex-wrap items-center justify-end gap-3">
          {lastUpdated && (
            <div className="flex items-center gap-1.5 text-xs text-gray-500">
              <Clock className="w-3.5 h-3.5" />
              <span>Last updated: {lastUpdated}</span>
            </div>
          )}
          {error && (
            <ContextualError
              compact
              align="right"
              showNodeHealthLink={errorSeverity === 'error' && Boolean(errorId)}
              nodeHealthHref={
                errorId
                  ? `/node-health?errorId=${encodeURIComponent(errorId)}`
                  : '/node-health'
              }
              severity={errorSeverity}
              message={error}
              errorLine={errorLine}
              hint={errorHint}
              details={errorDetails}
            />
          )}
        </div>
      )}
      <div>
        <AdvancedChart
          data={chartData}
          yLabel="Difficulty"
          unit="T"
          lineColor="#8884d8"
          title="Network Difficulty"
          description="Bitcoin network difficulty over time (in Trillions)"
          headerRight={
            <div className="bg-purple-900/30 px-3 py-1 rounded-md">
              <span className="text-purple-300 font-mono">
                Current Difficulty :{' '}
                {chartData.length > 0
                  ? `${chartData[chartData.length - 1].value} T`
                  : !isConnected || error
                    ? 'No data'
                    : 'Loading...'}
              </span>
            </div>
          }
          downloadFileName="network-difficulty"
        />
      </div>
    </div>
  );
};
