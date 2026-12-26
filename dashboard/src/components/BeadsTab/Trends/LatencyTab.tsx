import { useState, useEffect, useRef } from 'react';
import { Clock } from 'lucide-react';
import ContextualError, {
  ContextualErrorSeverity,
} from '../../common/ContextualError';
import AdvancedChart from '../AdvancedChart';
import AnimatedStatCard from '../AnimatedStatCard';
import {
  LatencyData,
  LatencyWebSocketMessage,
  LatencyHistoryEntry,
} from '../lib/Types';
import { WEBSOCKET_URLS } from '../../../URLs';
import { MAX_LATENCY_HISTORY } from '../Constants';

export default function LatencyTab({ timeRange }: { timeRange: string }) {
  const [latencyData, setLatencyData] = useState<LatencyData>({
    chartData: [],
    averageLatency: 'Loading',
    peakLatency: 'Loading',
    peerCount: 0,
    validPings: 0,
    timestamp: 0,
  });

  const [isLoading, setIsLoading] = useState(true);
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

  const latencyHistory = useRef<LatencyHistoryEntry[]>([]);

  const clearErrorState = () => {
    setError(null);
    setErrorDetails(null);
    setErrorLine(undefined);
    setErrorSeverity('error');
    setErrorHint(undefined);
    setErrorId(null);
  };

  // Process incoming data
  const processLatencyData = (
    data: LatencyWebSocketMessage['data']
  ): LatencyData => {
    const { averageLatency, peakLatency, peerCount, validPings, timestamp } =
      data;

    const time = new Date(timestamp).getTime();

    const newEntry: LatencyHistoryEntry = {
      value: averageLatency,
      label: new Date(timestamp).toLocaleTimeString(),
      date: new Date(timestamp).toISOString(),
      timestamp: time,
    };

    const lastEntry = latencyHistory.current[latencyHistory.current.length - 1];

    if (lastEntry && lastEntry.timestamp === time) {
      return {
        ...latencyData,
        chartData: [...latencyHistory.current],
        averageLatency: `${averageLatency.toFixed(0)}ms`,
        peakLatency: `${peakLatency}ms`,
        peerCount,
        validPings,
        timestamp: time,
      };
    }

    if (latencyHistory.current.length >= MAX_LATENCY_HISTORY) {
      latencyHistory.current.shift();
    }

    latencyHistory.current.push(newEntry);

    return {
      chartData: [...latencyHistory.current],
      averageLatency: `${averageLatency.toFixed(0)}ms`,
      peakLatency: `${peakLatency}ms`,
      peerCount,
      validPings,
      timestamp: time,
    };
  };

  // ✅ WebSocket connection
  useEffect(() => {
    latencyHistory.current = [];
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
      console.error('[LatencyTab] WebSocket error:', error);
      setIsConnected(false);
      setIsLoading(false);
      setError('Backend offline');
      setErrorSeverity('warning');
      setErrorLine(
        `Could not connect to WebSocket at ${WEBSOCKET_URLS.MAIN_WEBSOCKET}.`
      );
      setErrorHint('Start the dashboard API server to view latency data.');
      setErrorDetails({
        component: 'LatencyTab',
        endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
        eventType: error.type,
        readyState: ws.readyState,
        timeRange,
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
            message.data.source !== 'latency'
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
            component: 'LatencyTab',
            endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
            payload: message,
          });
          setIsLoading(false);
          return;
        }
        if (message.type === 'latency_data') {
          const processed = processLatencyData(
            (message as LatencyWebSocketMessage).data
          );
          setLatencyData(processed);
          setIsLoading(false);
          setLastUpdated(new Date().toLocaleTimeString());
          clearErrorState();
        }
      } catch (e) {
        console.error('[LatencyTab] WebSocket message parse error:', e);
        setIsLoading(false);
        setError('Failed to parse data');
        setErrorSeverity('error');
        setErrorLine('Received malformed JSON from the WebSocket stream.');
        setErrorHint('Check the dashboard API output for invalid payloads.');
        setErrorDetails({
          component: 'LatencyTab',
          endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
          error: e instanceof Error ? e.message : String(e),
          rawPayload: event.data,
        });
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
          'Restart the dashboard API server to resume live latency updates.'
        );
        setErrorDetails({
          component: 'LatencyTab',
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

  // ✅ Chart data extraction
  const chartData = latencyData.chartData.slice(-10).map((d) => ({
    value: d.value,
    timestamp: d.timestamp,
  }));

  // ✅ Loading UI
  if ((isLoading || !isConnected) && !error) {
    return (
      <div className="p-8 text-center text-gray-400">
        Loading latency data...
      </div>
    );
  }

  // ✅ Render UI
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
          data={chartData}
          yLabel="Latency"
          unit="ms"
          lineColor="#8884d8"
          title="Network Latency"
          description="Real-time latency measurements from peer nodes"
          headerRight={
            <div className="bg-purple-900/30 px-3 py-1 rounded-md">
              <span className="text-purple-300 font-mono">
                Avg: {latencyData.averageLatency} | {latencyData.validPings}/
                {latencyData.peerCount} peers
              </span>
            </div>
          }
          downloadFileName="network-latency"
        />
      </div>

      <div className="grid sm:grid-cols-1 md:grid-cols-2 lg:grid-cols-3 gap-6">
        <AnimatedStatCard
          title="Average Latency"
          value={latencyData.averageLatency}
        />
        <AnimatedStatCard
          title="Peak Latency"
          value={latencyData.peakLatency}
        />
        <AnimatedStatCard
          title="Active Peers"
          value={`${latencyData.validPings}/${latencyData.peerCount}`}
        />
      </div>
    </div>
  );
}
