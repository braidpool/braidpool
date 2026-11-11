import { useEffect, useState, useRef } from 'react';
import ContextualError, {
  ContextualErrorSeverity,
} from '../common/ContextualError';
import colors from '../../theme/colors';
import AnimatedStatCard from '../BeadsTab/AnimatedStatCard';
import {
  LineChart,
  Line,
  Legend,
  BarChart,
  Bar,
  XAxis,
  YAxis,
  Tooltip,
  ResponsiveContainer,
  CartesianGrid,
} from 'recharts';
import {
  Fee,
  BlockFeeHistoryItem,
  MempoolData,
  FeeDistributionItem,
} from './Types';
import { currencyLabels, currencyColors } from './Constants';
import { WEBSOCKET_URLS } from '@/URLs';
import { Clock, Loader, Download } from 'lucide-react';
import { downloadSvgFromContainer } from '../../utils/downloadSvg';

const MempoolLatencyStats = () => {
  const wsRef = useRef<WebSocket | null>(null);
  const hasConnectedRef = useRef(false);

  const [mempoolData, setMempoolData] = useState<MempoolData | null>(null);
  const [selectedView, setSelectedView] = useState<
    'btc' | 'usd' | 'eur' | 'jpy' | 'all'
  >('all');
  const [blockFeeHistory, setBlockFeeHistory] = useState<BlockFeeHistoryItem[]>(
    []
  );
  const [wsConnected, setWsConnected] = useState(false);
  const [error, setError] = useState<string | null>(null);
  const [errorDetails, setErrorDetails] = useState<unknown>(null);
  const [errorLine, setErrorLine] = useState<string | undefined>(undefined);
  const [errorSeverity, setErrorSeverity] =
    useState<ContextualErrorSeverity>('error');
  const [errorHint, setErrorHint] = useState<string | undefined>(undefined);
  const [errorId, setErrorId] = useState<string | null>(null);
  const [lastUpdated, setLastUpdated] = useState<string | null>(null);
  const feeDistChartRef = useRef<HTMLDivElement | null>(null);
  const blockFeeChartRef = useRef<HTMLDivElement | null>(null);

  const clearErrorState = () => {
    setError(null);
    setErrorDetails(null);
    setErrorLine(undefined);
    setErrorSeverity('error');
    setErrorHint(undefined);
    setErrorId(null);
  };

  const handleDownloadFeeDist = () => {
    if (!feeDistChartRef.current) return;
    downloadSvgFromContainer(
      feeDistChartRef.current,
      'mempool-fee-distribution'
    );
  };

  const handleDownloadBlockFees = () => {
    if (!blockFeeChartRef.current) return;
    downloadSvgFromContainer(blockFeeChartRef.current, 'mempool-block-fees');
  };

  useEffect(() => {
    hasConnectedRef.current = false;
    const ws = new WebSocket(WEBSOCKET_URLS.MAIN_WEBSOCKET);
    wsRef.current = ws;
    ws.onopen = () => {
      hasConnectedRef.current = true;
      setWsConnected(true);
      clearErrorState();
      console.log('[WebSocket] Connected');
    };
    ws.onerror = (err) => {
      setWsConnected(false);
      setError('Backend offline');
      setErrorSeverity('warning');
      setErrorLine(
        `Could not connect to WebSocket at ${WEBSOCKET_URLS.MAIN_WEBSOCKET}.`
      );
      setErrorHint(
        'Start the dashboard API server to view mempool statistics.'
      );
      setErrorDetails({
        component: 'MempoolLatencyStats',
        endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
        eventType: err.type,
        readyState: ws.readyState,
      });
      console.error('[WebSocket] Error:', err);
    };
    ws.onmessage = (event) => {
      try {
        const msg = JSON.parse(event.data);
        if (msg.type === 'error') {
          if (
            typeof msg.data === 'object' &&
            msg.data?.source &&
            msg.data.source !== 'mempool'
          ) {
            return;
          }
          const rawMsg =
            typeof msg.data === 'string'
              ? msg.data
              : msg.data?.message || 'Unknown error';
          const shortTitle =
            (typeof msg.data === 'object' && msg.data?.title) ||
            (rawMsg.includes(': ') ? rawMsg.split(': ')[0] : rawMsg);
          const id =
            typeof msg.data === 'object' && msg.data?.id ? msg.data.id : null;
          setError(shortTitle);
          setErrorSeverity('error');
          setErrorLine(rawMsg);
          setErrorHint(
            (typeof msg.data === 'object' && msg.data?.hint) ||
              'Check the dashboard API server logs and node connection.'
          );
          setErrorId(id);
          setErrorDetails({
            component: 'MempoolLatencyStats',
            endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
            payload: msg,
          });
          return;
        }
        if (msg.type === 'mempool_update') {
          const data = msg.data;
          setMempoolData(data);
          setLastUpdated(new Date().toLocaleTimeString());
          clearErrorState();
          const latest = data?.block_fee_history?.[0];
          if (latest) {
            setBlockFeeHistory((prev) => {
              const isDuplicate = prev.some(
                (item) => item.height === latest.height
              );
              if (isDuplicate) return prev;

              const newHistory = [...prev, latest];
              return newHistory.slice(-50).sort((a, b) => {
                const aTime = a.timestamp || new Date(a.time).getTime() / 1000;
                const bTime = b.timestamp || new Date(b.time).getTime() / 1000;
                return aTime - bTime;
              });
            });
          }
        }
      } catch (e) {
        console.error('WebSocket message parse error:', e);
        setError('Failed to parse data');
        setErrorSeverity('error');
        setErrorLine('Received malformed JSON from the WebSocket stream.');
        setErrorHint('Check the dashboard API output for invalid payloads.');
        setErrorDetails({
          component: 'MempoolLatencyStats',
          endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
          error: e instanceof Error ? e.message : String(e),
          rawPayload: event.data,
        });
      }
    };

    ws.onclose = (event?: CloseEvent) => {
      setWsConnected(false);
      console.log('[WebSocket] Disconnected');
      if (hasConnectedRef.current) {
        setError('Connection lost');
        setErrorSeverity('warning');
        setErrorLine(
          `WebSocket closed (code ${event?.code ?? 1006}: ${event?.reason || 'Connection closed'}).`
        );
        setErrorHint(
          'Restart the dashboard API server to resume live mempool updates.'
        );
        setErrorDetails({
          component: 'MempoolLatencyStats',
          endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
          eventType: 'close',
          code: event?.code,
          reason: event?.reason || 'Connection closed',
        });
      }
    };

    return () => {
      ws.onopen = null;
      ws.onclose = null;
      ws.onerror = null;
      ws.onmessage = null;
      if (ws.readyState === WebSocket.OPEN) {
        ws.close();
      }
    };
  }, []);

  if (!mempoolData) {
    return (
      <div className="w-full p-4">
        {error ? (
          <>
            <div className="flex justify-end mb-4">
              <ContextualError
                compact
                align="right"
                showNodeHealthLink={
                  errorSeverity === 'error' && Boolean(errorId)
                }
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
            </div>
            <div className="flex items-center justify-center py-12 text-gray-400 text-sm">
              No mempool data available
            </div>
          </>
        ) : (
          <div className="flex flex-col items-center justify-center h-full py-12">
            <Loader className="h-8 w-8 text-[#0077B6] animate-spin" />
            <p className="mt-4 text-[#0077B6]">Loading Mempool Stats...</p>
          </div>
        )}
      </div>
    );
  }

  const fees = mempoolData?.fees || {};
  const next: Fee | undefined = mempoolData?.next_block_fees;
  const feeDist = mempoolData?.fee_distribution || {};

  const feeDistChartData: FeeDistributionItem[] = Object.entries(feeDist).map(
    ([label, value]) => ({
      name: label,
      value: value || 0,
    })
  );

  const blockFeeChartData = blockFeeHistory.map(
    (item: BlockFeeHistoryItem) => ({
      time: item.time || String(item.timestamp || ''),
      btc: isNaN(Number(item.btc)) ? 0 : Number(item.btc),
      usd: isNaN(Number(item.usd)) ? 0 : Number(item.usd),
      eur: isNaN(Number(item.eur)) ? 0 : Number(item.eur),
      jpy: isNaN(Number(item.jpy)) ? 0 : Number(item.jpy),
    })
  );

  return (
    <div className="flex flex-col gap-8 p-6 text-gray-100">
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
      {/* --- Overview --- */}
      <section className="rounded-xl p-3 shadow-sm">
        <div className="grid sm:grid-cols-1 md:grid-cols-4 gap-4 mb-6">
          <AnimatedStatCard
            title="Size (vB)"
            value={String(mempoolData?.mempool?.vsize || '--')}
          />
          <AnimatedStatCard
            title="Transactions"
            value={String(mempoolData?.mempool?.count || '--')}
          />
          <AnimatedStatCard
            title="Total Fees (BTC | USD)"
            value={`${Number(mempoolData?.mempool?.total_fee_btc).toFixed(6)} BTC | $${Number(
              mempoolData?.mempool?.total_fee_usd
            ).toFixed(2)}`}
          />
          <AnimatedStatCard
            title="Next Block Fees"
            value={`${next?.sats_per_vbyte ?? '--'} sats/vB | $${Number(
              next?.fee_usd ?? 0
            ).toFixed(4)}`}
            color={colors.warning}
          />
        </div>

        {/* --- Fee Estimates --- */}
        <div className="mb-6">
          <h3 className="text-sm uppercase text-gray-400 mb-2">
            Fee Estimates
          </h3>
          <div className="grid sm:grid-cols-1 md:grid-cols-4 lg:grid-cols-4 gap-4">
            <AnimatedStatCard
              title="High Priority"
              value={`${fees.high_priority?.sats_per_vbyte || '--'} sats/vB | ${Number(
                fees.high_priority?.fee_btc
              ).toFixed(
                8
              )} BTC | $${Number(fees.high_priority?.fee_usd).toFixed(4)}`}
            />
            <AnimatedStatCard
              title="Medium Priority"
              value={`${fees.medium_priority?.sats_per_vbyte || '--'} sats/vB | ${Number(
                fees.medium_priority?.fee_btc
              ).toFixed(
                8
              )} BTC | $${Number(fees.medium_priority?.fee_usd).toFixed(4)}`}
            />
            <AnimatedStatCard
              title="Low Priority"
              value={`${fees.standard_priority?.sats_per_vbyte || '--'} sats/vB | ${Number(
                fees.standard_priority?.fee_btc
              ).toFixed(
                8
              )} BTC | $${Number(fees.standard_priority?.fee_usd).toFixed(4)}`}
            />
            <AnimatedStatCard
              title="No Priority"
              value={`${fees.economy?.sats_per_vbyte || '--'} sats/vB | ${Number(
                fees.economy?.fee_btc
              ).toFixed(8)} BTC | $${Number(fees.economy?.fee_usd).toFixed(4)}`}
            />
          </div>
        </div>

        {/* --- Fee Rate Distribution --- */}
        <div className="shadow p-6 relative">
          <div className="absolute right-3 top-3 z-10">
            <button
              onClick={handleDownloadFeeDist}
              className="p-1.5 rounded text-gray-500 hover:text-gray-300 hover:bg-gray-800 transition-colors"
              aria-label="Download fee distribution chart"
            >
              <Download className="w-4 h-4" />
            </button>
          </div>
          <h3 className="text-lg font-semibold text-center mb-4">
            Live Fee Rate Distribution
          </h3>
          <div className="h-64" ref={feeDistChartRef}>
            <ResponsiveContainer width="100%" height="100%">
              <BarChart data={feeDistChartData}>
                <CartesianGrid strokeDasharray="3 3" stroke="#374151" />
                <XAxis dataKey="name" stroke="#9ca3af" />
                <YAxis stroke="#9ca3af" />
                <Tooltip
                  contentStyle={{
                    backgroundColor: '#1f2937',
                    borderRadius: '8px',
                    border: 'none',
                    color: '#ffffff',
                    padding: '10px',
                    fontSize: '14px',
                  }}
                />
                <Bar dataKey="value" fill={colors.primary} />
              </BarChart>
            </ResponsiveContainer>
          </div>
        </div>
      </section>

      {/* --- Block Fee Chart --- */}
      <section className="shadow p-6 relative">
        <div className="absolute right-3 top-0 z-10">
          <button
            onClick={handleDownloadBlockFees}
            className="p-1.5 rounded text-gray-500 hover:text-gray-300 hover:bg-gray-800 transition-colors"
            aria-label="Download block fees chart"
          >
            <Download className="w-4 h-4" />
          </button>
        </div>
        <div className="flex justify-between items-center mb-4 flex-wrap pt-4">
          <h2 className="text-lg font-semibold">Live Block Fees</h2>

          <select
            value={selectedView}
            onChange={(e) =>
              setSelectedView(e.target.value as typeof selectedView)
            }
            className="px-4 py-2 bg-[#1a1a1a] text-gray-300 rounded-md shadow-md border border-white"
          >
            <option value={selectedView} hidden disabled>
              {selectedView.toUpperCase()}
            </option>
            {(['btc', 'usd', 'eur', 'jpy', 'all'] as const)
              .filter((view) => view !== selectedView)
              .map((view) => (
                <option key={view} value={view}>
                  {view.toUpperCase()}
                </option>
              ))}
          </select>
        </div>

        <div ref={blockFeeChartRef}>
          <ResponsiveContainer width="100%" height={400}>
            <LineChart data={blockFeeChartData}>
              <CartesianGrid strokeDasharray="3 3" stroke="#374151" />
              <XAxis dataKey="time" stroke="#9ca3af" />
              <YAxis stroke="#9ca3af" />
              <Tooltip
                contentStyle={{
                  backgroundColor: '#1f2937',
                  borderRadius: '8px',
                  border: 'none',
                  color: '#ffffff',
                  padding: '15px',
                  fontSize: '14px',
                }}
                formatter={(value: number, name: string) => [
                  name === 'btc'
                    ? `${Number(value).toFixed(6)} BTC`
                    : name === 'jpy'
                      ? `¥${Number(value).toFixed(0)}`
                      : name === 'eur'
                        ? `€${Number(value).toFixed(2)}`
                        : name === 'usd'
                          ? `${Number(value).toFixed(2)}`
                          : `${Number(value).toFixed(2)}`,
                  currencyLabels[name] || name,
                ]}
              />
              <Legend />

              {(selectedView === 'btc' || selectedView === 'all') && (
                <Line
                  type="monotone"
                  dataKey="btc"
                  stroke={currencyColors.btc}
                  strokeWidth={2}
                  dot={{ r: 4 }}
                  name="BTC"
                />
              )}
              {(selectedView === 'usd' || selectedView === 'all') && (
                <Line
                  type="monotone"
                  dataKey="usd"
                  stroke={currencyColors.usd}
                  strokeWidth={2}
                  dot={{ r: 4 }}
                  name="USD"
                />
              )}
              {(selectedView === 'eur' || selectedView === 'all') && (
                <Line
                  type="monotone"
                  dataKey="eur"
                  stroke={currencyColors.eur}
                  strokeWidth={2}
                  dot={{ r: 4 }}
                  name="EUR"
                />
              )}
              {(selectedView === 'jpy' || selectedView === 'all') && (
                <Line
                  type="monotone"
                  dataKey="jpy"
                  stroke={currencyColors.jpy}
                  strokeWidth={2}
                  dot={{ r: 4 }}
                  name="JPY"
                />
              )}
            </LineChart>
          </ResponsiveContainer>
        </div>
      </section>
    </div>
  );
};

export default MempoolLatencyStats;
