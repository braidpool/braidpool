import React, { useState, useEffect, useRef } from 'react';
import {
  BarChart,
  Bar,
  XAxis,
  YAxis,
  Tooltip,
  Legend,
  ResponsiveContainer,
  LineChart,
  Line,
  CartesianGrid,
} from 'recharts';
import { GlobalStats, HashpricePoint, PriceData } from './Types';
import {
  formatLargeNumber,
  formatPrice,
  getCurrencySymbol,
  getLatestTransactions,
  latestRBFTransactions,
} from './Utils';
import TransactionTable from './TransactionTable';
import RBFTransactionTable from './RBFTransactionTable';
import { WEBSOCKET_URLS } from '../../URLs';
import { MAX_HISTORY_ITEMS } from './Constants';
import ActionIconButton from '../common/ActionIconButton';
import { downloadSvgFromContainer } from '../../utils/downloadSvg';
import { Download } from 'lucide-react';
import ContextualError from '../common/ContextualError';

const CURRENCIES = ['USD', 'EUR', 'GBP', 'JPY'] as const;

const formatDay = (time: number) =>
  new Date(time * 1000).toLocaleDateString('en-US', {
    month: 'short',
    day: 'numeric',
    timeZone: 'UTC',
  });

const BitcoinPriceTracker: React.FC = () => {
  const [currency, setCurrency] = useState<'USD' | 'EUR' | 'GBP' | 'JPY'>(
    'USD'
  );
  const [transactions, setTransactions] = useState<any[]>([]);
  const [rbftransactions, setrbfTransactions] = useState<any[]>([]);
  const [priceData, setPriceData] = useState<PriceData | null>(null);
  const [globalStats, setGlobalStats] = useState<GlobalStats | null>(null);
  const [loading, setLoading] = useState(true);
  const [error, setError] = useState<string | null>(null);
  const [errorDetails, setErrorDetails] = useState<unknown>(null);
  const [priceDirection, setPriceDirection] = useState<'up' | 'down' | null>(
    null
  );
  const [isConnected, setIsConnected] = useState(false);
  const [priceHistory, setPriceHistory] = useState<
    { price: number; time: string }[]
  >([]);
  const [hashprice, setHashprice] = useState<HashpricePoint[]>([]);
  const latestHashprice = hashprice[hashprice.length - 1]?.hashprice;
  // MAX_HISTORY_ITEMS is imported from BeadsTab/Constants
  const showSkeletons = loading || !isConnected || (!priceData && !globalStats);
  const currencyRef = useRef(currency);
  const priceRangeChartRef = useRef<HTMLDivElement | null>(null);
  const priceHistoryChartRef = useRef<HTMLDivElement | null>(null);
  const hashpriceChartRef = useRef<HTMLDivElement | null>(null);

  const handleDownloadPriceRange = () => {
    if (!priceRangeChartRef.current) return;
    downloadSvgFromContainer(priceRangeChartRef.current, 'bitcoin-price-range');
  };

  const handleDownloadPriceHistory = () => {
    if (!priceHistoryChartRef.current) return;
    downloadSvgFromContainer(
      priceHistoryChartRef.current,
      'bitcoin-price-history'
    );
  };

  const handleDownloadHashprice = () => {
    if (!hashpriceChartRef.current) return;
    downloadSvgFromContainer(hashpriceChartRef.current, 'bitcoin-hashprice');
  };

  useEffect(() => {
    currencyRef.current = currency;
  }, [currency]);

  useEffect(() => {
    const fetchTransactions = async () => {
      const data = await getLatestTransactions();
      setTransactions(data as any[]);
    };
    fetchTransactions();
    const fetchRbfTransactions = async () => {
      const data = await latestRBFTransactions();
      setrbfTransactions(data as any[]);
    };
    fetchRbfTransactions();
    const intervalId = setInterval(() => {
      fetchTransactions();
      fetchRbfTransactions();
    }, 5000);
    return () => clearInterval(intervalId);
  }, []);

  useEffect(() => {
    const websocket = new WebSocket(WEBSOCKET_URLS.MAIN_WEBSOCKET);
    let isMounted = true;

    websocket.onopen = () => {
      if (!isMounted) return;
      console.log('Connected to WebSocket server');
      setIsConnected(true);
      setLoading(false);
    };

    websocket.onmessage = (event) => {
      if (!isMounted) return;
      try {
        const data = JSON.parse(event.data);
        if (data.type === 'bitcoin_update') {
          const selectedCurrency = currencyRef.current;
          const currentPrice = data.data.price?.[selectedCurrency]?.current;
          const high24hPrice = data.data.price?.[selectedCurrency]?.high24h;
          const low24hPrice = data.data.price?.[selectedCurrency]?.low24h;
          const currencySymbol = getCurrencySymbol(selectedCurrency);

          setPriceData((prev) => {
            const previousPrice = prev?.current ?? currentPrice;
            if (previousPrice !== currentPrice) {
              setPriceDirection(currentPrice > previousPrice ? 'up' : 'down');
            }
            return {
              current: currentPrice,
              high24h: Math.max(high24hPrice, currentPrice),
              low24h: Math.min(low24hPrice, currentPrice),
              currencySymbol,
            };
          });

          const now = new Date();
          const timeString = now.toLocaleTimeString();

          if (data.data.global_stats) {
            setGlobalStats({
              marketCap: formatLargeNumber(data.data.global_stats.market_cap),
              marketCapChange: data.data.global_stats.market_cap_change,
              activeCryptocurrencies:
                data.data.global_stats.active_cryptocurrencies,
              activeMarkets: data.data.global_stats.active_markets,
              bitcoinDominance: data.data.global_stats.bitcoin_dominance * 100,
              lastUpdated: now.toLocaleString(),
            });
          }

          setPriceHistory((prev) => {
            if (typeof currentPrice === 'number' && !isNaN(currentPrice)) {
              const newHistory = [
                ...prev.slice(-MAX_HISTORY_ITEMS),
                { price: currentPrice, time: timeString },
              ];
              return newHistory.slice(-MAX_HISTORY_ITEMS);
            }
            return prev;
          });
        } else if (data.type === 'hashprice_update') {
          setHashprice(data.data);
        }
      } catch (err) {
        console.error('Error parsing WebSocket message:', err);
        setError('Invalid data format received');
        setErrorDetails({
          component: 'BitcoinPriceTracker',
          endpoint: WEBSOCKET_URLS.MAIN_WEBSOCKET,
          error: err instanceof Error ? err.message : String(err),
          rawPayload: event.data,
        });
      }
    };

    websocket.onclose = () => {
      if (!isMounted) return;
      console.log('WebSocket disconnected');
      setIsConnected(false);
      setLoading(false);
    };

    return () => {
      isMounted = false;
      if (websocket.readyState === WebSocket.OPEN) {
        websocket.close();
      }
    };
  }, []);

  return (
    <div className="p-4">
      {/* Currency Selector */}
      <div className="flex flex-wrap justify-center items-center gap-4 md:gap-20 p-4 md:p-6 rounded-lg shadow-sm mb-6">
        <label className="block text-lg font-medium text-white mb-1">
          Currency
        </label>
        <select
          value={currency}
          onChange={(e) => {
            const newCurrency = e.target.value as typeof currency;
            setCurrency(newCurrency);
            setPriceData(null);
            setPriceHistory([]);
            setPriceDirection(null);
          }}
          className="block py-2 px-4 ml-5 border border-gray-300 rounded-md shadow-sm focus:outline-none focus:ring-indigo-500 focus:border-indigo-500 sm:text-sm"
        >
          <option value={currency} hidden disabled>
            {currency}
          </option>
          {CURRENCIES.filter((curr) => curr !== currency).map((curr) => (
            <option key={curr} className="bg-gray-500" value={curr}>
              {curr}
            </option>
          ))}
        </select>
      </div>

      {/* Price Display */}
      <div className="flex flex-wrap justify-center items-center gap-4 md:gap-20 p-4 md:p-6 rounded-lg shadow-sm mb-6">
        {error ? (
          <ContextualError message={error} details={errorDetails} />
        ) : showSkeletons ? (
          <div className="flex gap-6" data-testid="animate-pulse">
            {[
              {
                label: `Current Price (${currency})`,
                skeletonClass: 'h-7 w-24',
              },
              {
                label: '24h Low',
                skeletonClass: 'h-6 w-20',
              },
              {
                label: '24h High',
                skeletonClass: 'h-6 w-20',
              },
            ].map(({ label, skeletonClass }) => (
              <div key={label} className="flex flex-col gap-1 items-center">
                <span className="text-sm text-gray-500">{label}</span>
                <div
                  className={`animate-pulse bg-gray-200 rounded ${skeletonClass}`}
                />
              </div>
            ))}
          </div>
        ) : priceData ? (
          <>
            <div className="flex flex-row justify-center items-center gap-4">
              <div className="flex items-center gap-2">
                <h6
                  className={`font-bold text-lg ${priceDirection === 'up' ? 'text-green-500' : priceDirection === 'down' ? 'text-red-500' : ''}`}
                >
                  {priceData.currencySymbol}
                  {formatPrice(priceData.current)}
                </h6>
                {priceDirection === 'up' && (
                  <svg
                    xmlns="http://www.w3.org/2000/svg"
                    className="h-5 w-5 text-green-500"
                    viewBox="0 0 20 20"
                    fill="currentColor"
                  >
                    <path
                      fillRule="evenodd"
                      d="M14.707 12.707a1 1 0 01-1.414 0L10 9.414l-3.293 3.293a1 1 0 01-1.414-1.414l4-4a1 1 0 011.414 0l4 4a1 1 0 010 1.414z"
                      clipRule="evenodd"
                    />
                  </svg>
                )}
                {priceDirection === 'down' && (
                  <svg
                    xmlns="http://www.w3.org/2000/svg"
                    className="h-5 w-5 text-red-500"
                    viewBox="0 0 20 20"
                    fill="currentColor"
                  >
                    <path
                      fillRule="evenodd"
                      d="M5.293 7.293a1 1 0 011.414 0L10 10.586l3.293-3.293a1 1 0 111.414 1.414l-4 4a1 1 0 01-1.414 0l-4-4a1 1 0 010-1.414z"
                      clipRule="evenodd"
                    />
                  </svg>
                )}
              </div>
              <span className="text-sm text-gray-500">
                Current Price in {currency}
              </span>
            </div>
            {/* Display 24h Low */}
            <div className="flex flex-col">
              <p className="text-base">
                {priceData.currencySymbol}
                {formatPrice(priceData.low24h)}
              </p>
              <span className="text-sm text-gray-500">24h Low</span>
            </div>
            {/* Display 24h High */}
            <div className="flex flex-col">
              <p className="text-base">
                {priceData.currencySymbol}
                {formatPrice(priceData.high24h)}
              </p>
              <span className="text-sm text-gray-500">24h High</span>
            </div>
          </>
        ) : null}
      </div>

      {/* Global Stats */}
      {showSkeletons ? (
        <div className="flex flex-wrap shadow-sm justify-center items-center gap-4 md:gap-20 p-4">
          {[
            'Market Cap',
            'Active Cryptocurrencies',
            'Active Markets',
            'BTC Dominance',
            'Last Updated',
          ].map((label) => (
            <div key={label} className="flex flex-col gap-1 items-center">
              <span className="text-sm text-gray-500">{label}</span>
              <div className="animate-pulse bg-gray-200 rounded h-6 w-24"></div>
            </div>
          ))}
        </div>
      ) : globalStats ? (
        <div className="flex flex-wrap shadow-sm justify-center items-center gap-4 md:gap-20 p-4">
          <div className="flex flex-col">
            <p className="text-base">{globalStats.marketCap}</p>
            <span className="text-sm text-gray-500">Market Cap</span>
          </div>

          <div className="flex flex-col">
            <p className="text-base">{globalStats.activeCryptocurrencies}</p>
            <span className="text-sm text-gray-500">
              Active Cryptocurrencies
            </span>
          </div>

          <div className="flex flex-col">
            <p className="text-base">{globalStats.activeMarkets}</p>
            <span className="text-sm text-gray-500">Active Markets</span>
          </div>

          <div className="flex flex-col">
            <p className="text-base">
              {globalStats.bitcoinDominance.toFixed(2)}%
            </p>
            <span className="text-sm text-gray-500">BTC Dominance</span>
          </div>

          <div className="flex flex-col">
            <p className="text-base">{globalStats.lastUpdated}</p>
            <span className="text-sm text-gray-500">Last Updated</span>
          </div>
        </div>
      ) : null}

      {/* Charts Section */}
      <div className="w-full flex flex-wrap justify-center items-center gap-4 md:gap-20 p-4 mt-4 md:p-6 rounded-lg mb-6">
        {/* Price Range Bar Chart */}
        <div className="flex flex-col w-full h-80 -mx-6 sm:mx-0 px-6 sm:px-0 relative">
          <div className="flex items-center gap-2 mb-2">
            <p className="font-semibold text-base">Bitcoin Price Range (24h)</p>
            <ActionIconButton
              ariaLabel="Download price range chart"
              onClick={handleDownloadPriceRange}
              icon={
                <svg
                  xmlns="http://www.w3.org/2000/svg"
                  viewBox="0 0 20 20"
                  fill="currentColor"
                >
                  <path d="M3 14.5A2.5 2.5 0 0 0 5.5 17h9a2.5 2.5 0 0 0 2.5-2.5V11a.75.75 0 0 0-1.5 0v3.5a1 1 0 0 1-1 1h-9a1 1 0 0 1-1-1V11a.75.75 0 0 0-1.5 0v3.5Z" />
                  <path d="M10 2a.75.75 0 0 0-.75.75v8.19L7.53 9.22a.75.75 0 0 0-1.06 1.06l3 3a.75.75 0 0 0 1.06 0l3-3a.75.75 0 1 0-1.06-1.06L10.75 10.94V2.75A.75.75 0 0 0 10 2Z" />
                </svg>
              }
            />
          </div>
          <span className="text-sm text-gray-500 mb-2">
            Displays the 24-hour low, current, and 24-hour high prices in{' '}
            {currency}
          </span>
          <div ref={priceRangeChartRef} className="flex-1">
            <ResponsiveContainer width="100%" height="100%">
              <BarChart
                data={[
                  { label: '24h Low', value: priceData?.low24h ?? 0 },
                  { label: 'Current', value: priceData?.current ?? 0 },
                  { label: '24h High', value: priceData?.high24h ?? 0 },
                ]}
                margin={{
                  left: -5,
                  right: -5,
                  top: 20,
                  bottom: 20,
                }}
              >
                <XAxis dataKey="label" tick={{ fontSize: 12 }} />
                <YAxis
                  width={50}
                  tick={{ fontSize: 10 }}
                  domain={[
                    (dataMin: number) =>
                      Math.floor(
                        dataMin -
                          (priceData
                            ? (priceData.high24h - priceData.low24h) * 0.1
                            : 0)
                      ),
                    (dataMax: number) =>
                      Math.ceil(
                        dataMax +
                          (priceData
                            ? (priceData.high24h - priceData.low24h) * 0.1
                            : 0)
                      ),
                  ]}
                  tickFormatter={(value) =>
                    `${getCurrencySymbol(currency)}${formatPrice(value)}`
                  }
                />
                <Tooltip
                  contentStyle={{
                    backgroundColor: 'black',
                    border: '1px solid #ccc',
                    fontSize: '12px',
                  }}
                  formatter={(value) => [
                    `${getCurrencySymbol(currency)}${formatPrice(Number(value))}`,
                    'Price',
                  ]}
                />
                <Legend wrapperStyle={{ fontSize: '12px' }} />
                <Bar dataKey="value" fill="#8884d8" />
              </BarChart>
            </ResponsiveContainer>
          </div>
        </div>

        {/* Price History Line Chart */}
        <div className="flex flex-col w-full h-80 relative">
          <div className="flex items-center gap-2 mb-2">
            <p className="font-semibold text-base">
              Bitcoin Price History (Live)
            </p>
            <button
              onClick={handleDownloadPriceHistory}
              className="p-1.5 rounded text-gray-500 hover:text-gray-300 hover:bg-gray-800 transition-colors"
              aria-label="Download Price chart"
            >
              <Download className="w-4 h-4" />
            </button>
          </div>
          <span className="text-sm text-gray-500 mb-2">
            Live updates in {currency}
          </span>
          <div ref={priceHistoryChartRef} className="flex-1">
            <ResponsiveContainer width="99%" height="100%">
              <LineChart
                data={priceHistory}
                margin={{ left: 60, right: 40, top: 20, bottom: 20 }}
              >
                <CartesianGrid strokeDasharray="3 3" />
                <XAxis dataKey="time" tick={{ fontSize: 10 }} interval={0} />
                <YAxis
                  domain={['auto', 'auto']}
                  tickFormatter={(value) =>
                    `${getCurrencySymbol(currency)}${formatPrice(value)}`
                  }
                />
                <Tooltip
                  contentStyle={{
                    backgroundColor: 'black',
                    border: '1px solid #ccc',
                  }}
                  formatter={(value) => [
                    `${getCurrencySymbol(currency)}${formatPrice(Number(value))}`,
                    'Price',
                  ]}
                  labelFormatter={(label) => `Time: ${label}`}
                />
                <Line
                  type="monotone"
                  dataKey="price"
                  stroke="#8884d8"
                  dot={false}
                  isAnimationActive={false}
                />
              </LineChart>
            </ResponsiveContainer>
          </div>
        </div>
      </div>

      {/* Additional Charts Section */}
      <div className="w-full grid grid-cols-1 md:grid-cols-2 gap-6 p-4 md:p-6 mb-6">
        {/* Fear-Greed Meter */}
        <div className="flex flex-col">
          <p className="font-semibold text-base">Fear & Greed Index</p>
          <span className="text-sm text-gray-500 mb-3">
            Market sentiment indicator
          </span>

          <div className="w-full aspect-[4/3] max-w-lg mx-auto border border-gray-700 rounded-lg flex items-center justify-center">
            <img
              src="https://alternative.me/crypto/fear-and-greed-index.png"
              alt="Latest Crypto Fear & Greed Index"
              className="w-full h-full object-contain p-4"
            />
          </div>
        </div>

        {/* Market Trends */}
        <div className="flex flex-col">
          <div className="flex items-center gap-2">
            <p className="font-semibold text-base">Hashprice (30d)</p>
            <button
              onClick={handleDownloadHashprice}
              className="p-1.5 rounded text-gray-500 hover:text-gray-300 hover:bg-gray-800 transition-colors"
              aria-label="Download hashprice chart"
            >
              <Download className="w-4 h-4" />
            </button>
          </div>
          <span className="text-sm text-gray-500">
            Expected mining revenue per PH/s per day, in USD
          </span>
          <p className="text-base mb-3">
            {latestHashprice === undefined
              ? '--'
              : `$${latestHashprice.toFixed(2)}/PH/day`}
          </p>

          <div
            ref={hashpriceChartRef}
            className="w-full aspect-[4/3] max-w-lg mx-auto border border-gray-700 rounded-lg"
          >
            <ResponsiveContainer width="99%" height="100%">
              <LineChart
                data={hashprice}
                margin={{ left: 10, right: 30, top: 20, bottom: 20 }}
              >
                <CartesianGrid strokeDasharray="3 3" />
                <XAxis
                  dataKey="time"
                  tick={{ fontSize: 10 }}
                  tickFormatter={formatDay}
                />
                <YAxis
                  domain={['auto', 'auto']}
                  tick={{ fontSize: 10 }}
                  tickFormatter={(value) => `$${Number(value).toFixed(0)}`}
                />
                <Tooltip
                  contentStyle={{
                    backgroundColor: 'black',
                    border: '1px solid #ccc',
                  }}
                  formatter={(value) => [
                    `$${Number(value).toFixed(2)}/PH/day`,
                    'Hashprice',
                  ]}
                  labelFormatter={(label) => formatDay(Number(label))}
                />
                <Line
                  type="monotone"
                  dataKey="hashprice"
                  stroke="#f7931a"
                  dot={false}
                  isAnimationActive={false}
                />
              </LineChart>
            </ResponsiveContainer>
          </div>
        </div>
      </div>

      {/* Transactions Table */}
      <TransactionTable transactions={transactions} />
      {/* RBF Transactions Table */}
      <RBFTransactionTable transactions={rbftransactions} />
    </div>
  );
};

export default BitcoinPriceTracker;
