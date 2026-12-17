import React, { useEffect, useRef, useState } from 'react';
import ContextualError, {
  ContextualErrorSeverity,
} from '../../common/ContextualError';
import {
  LineChart,
  Line,
  XAxis,
  YAxis,
  Tooltip,
  Legend,
  ResponsiveContainer,
  CartesianGrid,
} from 'recharts';
import { calculateRewardAnalytics } from '../lib/Utils';
import { RewardPoint } from '../lib/Types';
import { StatCard } from './RewardStats';
import { WEBSOCKET_URLS } from '@/URLs';
import { downloadSvgFromContainer } from '../../../utils/downloadSvg';
import { Clock, Download } from 'lucide-react';

export function RewardsDashboard() {
  const [rewardHistory, setRewardHistory] = useState<RewardPoint[]>([]);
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
  const rewardsChartRef = useRef<HTMLDivElement | null>(null);

  const clearErrorState = () => {
    setError(null);
    setErrorDetails(null);
    setErrorLine(undefined);
    setErrorSeverity('error');
    setErrorHint(undefined);
    setErrorId(null);
  };

  const handleDownloadRewardsChart = () => {
    if (!rewardsChartRef.current) return;
    downloadSvgFromContainer(rewardsChartRef.current, 'block-rewards-chart');
  };

  useEffect(() => {
    hasConnectedRef.current = false;
    const ws = new WebSocket(WEBSOCKET_URLS.MAIN_WEBSOCKET);
    wsRef.current = ws;
    let isMounted = true;

    ws.onopen = () => {
      if (!isMounted) return;
      hasConnectedRef.current = true;
      console.log('WebSocket connected');
      clearErrorState();
    };

    ws.onmessage = (event) => {
      if (!isMounted) return;
      try {
        const message = JSON.parse(event.data);
        if (message.type === 'error') {
          if (
            typeof message.data === 'object' &&
            message.data?.source &&
            message.data.source !== 'rewards'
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
            component: 'RewardsDashboard',
            endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
            payload: message,
          });
          return;
        }
        if (message.type === 'reward_update') {
          let rawData = message.data;

          if (Array.isArray(rawData)) {
            const parsedData = rawData.map((d: any) => ({
              height: Number(d.height),
              timestamp: d.timestamp,
              rewardBTC: Number(d.rewardBTC),
              rewardUSD: Number(d.rewardUSD),
            }));

            setRewardHistory(parsedData);
            setLastUpdated(new Date().toLocaleTimeString());
            clearErrorState();
          } else {
            console.error('Expected array but got:', typeof rawData, rawData);
            setError('Invalid reward data format');
            setErrorSeverity('error');
            setErrorLine(
              `Expected an array of reward entries, got ${typeof rawData}.`
            );
            setErrorHint('Check the dashboard API reward_update payload.');
            setErrorDetails({
              component: 'RewardsDashboard',
              endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
              expected: 'array',
              receivedType: typeof rawData,
              payload: rawData,
            });
          }
        }
      } catch (err) {
        console.error('WebSocket JSON error:', err);
        setError('Failed to parse data');
        setErrorSeverity('error');
        setErrorLine('Received malformed JSON from the WebSocket stream.');
        setErrorHint('Check the dashboard API output for invalid payloads.');
        setErrorDetails({
          component: 'RewardsDashboard',
          endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
          error: err instanceof Error ? err.message : String(err),
          rawPayload: event.data,
        });
      }
    };

    ws.onerror = (error) => {
      console.error('WebSocket error:', error);
      setError('Backend offline');
      setErrorSeverity('warning');
      setErrorLine(
        `Could not connect to WebSocket at ${WEBSOCKET_URLS.MAIN_WEBSOCKET}.`
      );
      setErrorHint('Start the dashboard API server to view reward analytics.');
      setErrorDetails({
        component: 'RewardsDashboard',
        endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
        eventType: error.type,
        readyState: ws.readyState,
      });
    };

    ws.onclose = (event?: CloseEvent) => {
      if (!isMounted) return;
      console.log('WebSocket disconnected');
      if (hasConnectedRef.current) {
        setError('Connection lost');
        setErrorSeverity('warning');
        setErrorLine(
          `WebSocket closed (code ${event?.code ?? 1006}: ${event?.reason || 'Connection closed'}).`
        );
        setErrorHint(
          'Restart the dashboard API server to resume reward updates.'
        );
        setErrorDetails({
          component: 'RewardsDashboard',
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

  const analytics = calculateRewardAnalytics(rewardHistory);

  return (
    <div className="space-y-6">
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
      {/* Analytics Cards */}
      <div className="w-full  p-6 rounded-xl border border-gray-700">
        <h2 className="text-white text-lg font-semibold mb-4">
          Reward Analytics
        </h2>

        {rewardHistory.length === 0 ? (
          <div className="flex items-center justify-center h-32">
            <div className="text-gray-400">
              {error
                ? 'No reward data available'
                : 'Waiting for reward data...'}
            </div>
          </div>
        ) : (
          <div className="grid sm:grid-cols-1 md:grid-cols-2 lg:grid-cols-4 gap-4">
            <StatCard
              title="Average Per Block"
              btcValue={analytics.avgBTC}
              usdValue={analytics.avgUSD}
            />

            <StatCard
              title="Last Hour"
              btcValue={analytics.rewardsPerHour.BTC}
              usdValue={analytics.rewardsPerHour.USD}
              blocks={analytics.rewardsPerHour.blocks}
              timeframe="in last hour"
            />

            <StatCard
              title="Last Week"
              btcValue={analytics.rewardsPerWeek.BTC}
              usdValue={analytics.rewardsPerWeek.USD}
              blocks={analytics.rewardsPerWeek.blocks}
              timeframe="in last week"
            />

            <StatCard
              title="Last Month"
              btcValue={analytics.rewardsPerMonth.BTC}
              usdValue={analytics.rewardsPerMonth.USD}
              blocks={analytics.rewardsPerMonth.blocks}
              timeframe="in last month"
            />
          </div>
        )}
      </div>

      {/* Chart */}
      <div className="w-full h-[400px] p-6 rounded-xl border border-gray-700 relative">
        <div className="flex justify-between items-center mb-4">
          <div className="flex items-center gap-2">
            <h2 className="text-white text-lg font-semibold">Block Rewards</h2>
            <button
              onClick={handleDownloadRewardsChart}
              className="p-1.5 rounded text-gray-500 hover:text-gray-300 hover:bg-gray-800 transition-colors"
              aria-label="Download Reward chart"
            >
              <Download className="w-4 h-4" />
            </button>
          </div>
          <span className="text-gray-400 pt-2 text-sm">
            ({rewardHistory.length} blocks)
          </span>
        </div>

        {rewardHistory.length === 0 ? (
          <div className="flex items-center justify-center h-full">
            <div className="text-gray-400">
              {error ? 'No block data available' : 'Waiting for block data...'}
            </div>
          </div>
        ) : (
          <div ref={rewardsChartRef} className="w-full h-[90%]">
            <ResponsiveContainer width="100%" height="100%">
              <LineChart data={rewardHistory}>
                <CartesianGrid strokeDasharray="3 3" stroke="#333" />
                <XAxis dataKey="height" stroke="#aaa" />
                <YAxis
                  yAxisId="left"
                  stroke="#fbbf24"
                  domain={['auto', 'auto']}
                />
                <YAxis
                  yAxisId="right"
                  orientation="right"
                  stroke="#60a5fa"
                  domain={['auto', 'auto']}
                />
                <Tooltip
                  content={({ active, payload, label }) => {
                    if (active && payload && payload.length) {
                      const timestamp = payload[0]?.payload?.timestamp;
                      const formattedTime = timestamp
                        ? new Date(timestamp).toLocaleTimeString()
                        : 'N/A';

                      return (
                        <div className=" bg-[#1a1a1a] text-gray-400 sm:text-xs md:text-base border border-xl border-gray-500 p-2 rounded-sm">
                          <p>Height: {label}</p>
                          <p>Time: {formattedTime}</p>
                          {payload.map((item, index) => {
                            const value =
                              typeof item.value === 'number'
                                ? item.value.toFixed(2)
                                : item.value;
                            return (
                              <p key={index}>
                                {item.name}: {value}
                              </p>
                            );
                          })}
                        </div>
                      );
                    }
                    return null;
                  }}
                />

                <Legend />
                <Line
                  yAxisId="left"
                  type="monotone"
                  dataKey="rewardBTC"
                  stroke="#fbbf24"
                  name="BTC Reward"
                  dot={false}
                />
                <Line
                  yAxisId="right"
                  type="monotone"
                  dataKey="rewardUSD"
                  stroke="#60a5fa"
                  name="USD Reward"
                  dot={false}
                />
              </LineChart>
            </ResponsiveContainer>
          </div>
        )}
      </div>
    </div>
  );
}
