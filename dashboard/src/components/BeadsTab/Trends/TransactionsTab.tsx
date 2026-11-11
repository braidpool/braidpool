import { useState, useEffect, useRef } from 'react';
import { Clock } from 'lucide-react';
import ContextualError, {
  ContextualErrorSeverity,
} from '../../common/ContextualError';
import AdvancedChart from '../AdvancedChart';
import AnimatedStatCard from '../AnimatedStatCard';
import {
  TransactionTabProps,
  TransactionDataItem,
  TransactionStats,
} from '../lib/Types';
import { WEBSOCKET_URLS } from '../../../URLs';
import { MAX_HISTORY_LENGTH } from '../Constants';

export default function TransactionsTab({ timeRange }: TransactionTabProps) {
  const [chartData, setChartData] = useState<TransactionDataItem[]>([]);
  const [stats, setStats] = useState<TransactionStats>({
    txRate: 0,
    mempoolSize: 0,
    avgFeeRate: 0,
    avgTxSize: 0,
  });

  const [isLoading, setIsLoading] = useState<boolean>(true);
  const [isConnected, setIsConnected] = useState<boolean>(false);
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

  const clearErrorState = () => {
    setError(null);
    setErrorDetails(null);
    setErrorLine(undefined);
    setErrorSeverity('error');
    setErrorHint(undefined);
    setErrorId(null);
  };

  useEffect(() => {
    hasConnectedRef.current = false;
    const ws = new WebSocket(WEBSOCKET_URLS.MAIN_WEBSOCKET);
    let isMounted = true;
    wsRef.current = ws;

    ws.onopen = () => {
      if (!isMounted) return;
      hasConnectedRef.current = true;
      setIsConnected(true);
      setIsLoading(false);
      clearErrorState();
    };

    ws.onerror = (error) => {
      setIsConnected(false);
      setIsLoading(false);
      setError('Backend offline');
      setErrorSeverity('warning');
      setErrorLine(
        `Could not connect to WebSocket at ${WEBSOCKET_URLS.MAIN_WEBSOCKET}.`
      );
      setErrorHint(
        'Start the dashboard API server to view transaction statistics.'
      );
      setErrorDetails({
        component: 'TransactionsTab',
        endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
        eventType: error.type,
        readyState: ws.readyState,
        timeRange,
      });
      console.error('[TransactionsTab] WebSocket error:', error);
    };

    ws.onmessage = (event) => {
      if (!isMounted) return;
      try {
        const parsed = JSON.parse(event.data);

        if (parsed.type === 'error') {
          if (
            typeof parsed.data === 'object' &&
            parsed.data?.source &&
            parsed.data.source !== 'block_details'
          ) {
            return;
          }
          const rawMsg =
            typeof parsed.data === 'string'
              ? parsed.data
              : parsed.data?.message || 'Unknown error';
          const shortTitle =
            (typeof parsed.data === 'object' && parsed.data?.title) ||
            (rawMsg.includes(': ') ? rawMsg.split(': ')[0] : rawMsg);
          const id =
            typeof parsed.data === 'object' && parsed.data?.id
              ? parsed.data.id
              : null;
          setError(shortTitle);
          setErrorSeverity('error');
          setErrorLine(rawMsg);
          setErrorHint(
            (typeof parsed.data === 'object' && parsed.data?.hint) ||
              'Check the dashboard API server logs and node connection.'
          );
          setErrorId(id);
          setErrorDetails({
            component: 'TransactionsTab',
            endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
            payload: parsed,
          });
          return;
        }

        if (
          parsed.type === 'block_data' &&
          parsed.data?.txCount !== undefined
        ) {
          const now = new Date();
          const timeStamp = now.getTime();

          const newEntry: TransactionDataItem = {
            value: parsed.data.txCount,
            label: now.toLocaleTimeString('en-GB', {
              hour: '2-digit',
              minute: '2-digit',
              second: '2-digit',
            }),
            date: now,
            timestamp: timeStamp,
          };

          setChartData((prev) => {
            const lastEntry = prev[prev.length - 1];
            if (lastEntry && lastEntry.timestamp === timeStamp) return prev;

            const updated = [...prev, newEntry];
            if (updated.length > MAX_HISTORY_LENGTH) updated.shift();
            return updated;
          });
        }

        if (parsed.type === 'transaction_stats' && parsed.data) {
          setStats({
            txRate: parsed.data.txRate || 0,
            mempoolSize: parsed.data.mempoolSize || 0,
            avgFeeRate: parsed.data.avgFeeRate || 0,
            avgTxSize: parsed.data.avgTxSize || 0,
            averagingWindow: parsed.data.averagingWindow || 0,
          });
          setLastUpdated(new Date().toLocaleTimeString());
          clearErrorState();
        }
      } catch (e) {
        setIsLoading(false);
        setError('Failed to parse data');
        setErrorSeverity('error');
        setErrorLine('Received malformed JSON from the WebSocket stream.');
        setErrorHint('Check the dashboard API output for invalid payloads.');
        setErrorDetails({
          component: 'TransactionsTab',
          endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
          error: e instanceof Error ? e.message : String(e),
          rawPayload: event.data,
        });
        console.error('[TransactionsTab] WebSocket message parse error:', e);
      }
    };
    ws.onclose = (event?: CloseEvent) => {
      if (!isMounted) return;
      console.log('WebSocket disconnected');
      setIsConnected(false);
      if (hasConnectedRef.current) {
        setError('Connection lost');
        setErrorSeverity('warning');
        setErrorLine(
          `WebSocket closed (code ${event?.code ?? 1006}: ${event?.reason || 'Connection closed'}).`
        );
        setErrorHint(
          'Restart the dashboard API server to resume transaction updates.'
        );
        setErrorDetails({
          component: 'TransactionsTab',
          endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
          eventType: 'close',
          code: event?.code,
          reason: event?.reason || 'Connection closed',
          timeRange,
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
  }, [timeRange]);

  const getCurrentRate = () => stats?.txRate || 0;
  const getRateLabel = () =>
    `Moving Avg (${stats?.averagingWindow || 0} blocks)`;

  return (
    <div className="space-y-4 ">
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
          data={chartData.slice(-10)}
          yLabel="Transactions per Block"
          unit="tx"
          lineColor="#8884d8"
          title="Transaction Activity"
          description={
            <>
              Real-time transaction statistics
              {!isConnected && !error && (
                <div className="text-sm text-yellow-400 mt-1">Disconnected</div>
              )}
            </>
          }
          headerRight={
            <div className="flex items-center gap-4">
              <div className="bg-purple-900/30 px-3 py-1 rounded-md">
                <div className="text-center">
                  <span className="text-purple-300 font-mono text-lg">
                    {getCurrentRate()
                      ? `${getCurrentRate().toFixed(1)} tx/min`
                      : isLoading
                        ? 'Loading...'
                        : 'No data'}
                  </span>
                  <div className="text-xs text-purple-400 mt-1">
                    {getRateLabel()}
                  </div>
                </div>
              </div>
            </div>
          }
          downloadFileName="transaction-activity"
        />
      </div>

      <div className="grid sm:grid-cols-1 md:grid-cols-2 lg:grid-cols-3 gap-6">
        <AnimatedStatCard
          title="Mempool Size"
          value={
            stats?.mempoolSize
              ? `${stats.mempoolSize.toLocaleString()} tx`
              : isLoading
                ? 'Loading...'
                : 'No data'
          }
        />
        <AnimatedStatCard
          title="Avg Fee Rate"
          value={
            stats?.avgFeeRate
              ? `${stats.avgFeeRate.toFixed(1)} sat/vB`
              : isLoading
                ? 'Loading...'
                : 'No data'
          }
        />
        <AnimatedStatCard
          title="Avg Tx Size"
          value={
            stats?.avgTxSize
              ? `${Math.round(stats.avgTxSize)} vB`
              : isLoading
                ? 'Loading...'
                : 'No data'
          }
        />
      </div>
    </div>
  );
}
