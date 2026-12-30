import React, { useMemo, useState } from 'react';
import { BandwidthPanelProps, TimeRangeLabel } from './Types';
import { formatBytes } from './Utils';
import { TIME_RANGES } from './Constants';
import MultiLineChart from '../common/charts/MultiLineChart';

const BandwidthPanel: React.FC<BandwidthPanelProps> = ({
  bandwidthHistory,
}) => {
  const [timeRange, setTimeRange] = useState<TimeRangeLabel>('1m');

  const filteredHistory = useMemo(() => {
    if (bandwidthHistory.length === 0) return [];
    const selected = TIME_RANGES.find((r) => r.label === timeRange);
    if (!selected) return bandwidthHistory;
    const cutoff = Date.now() - selected.seconds * 1000;
    const filtered = bandwidthHistory.filter((p) => p.timestamp >= cutoff);
    return filtered.length > 0 ? filtered : bandwidthHistory;
  }, [bandwidthHistory, timeRange]);
  if (bandwidthHistory.length === 0) {
    return (
      <div className="bg-[#1e1e1e] border border-gray-700 rounded-xl shadow-md p-4 text-center text-white">
        <p>No bandwidth data available.</p>
      </div>
    );
  }

  return (
    <MultiLineChart
      data={filteredHistory}
      xAxisKey="timestamp"
      series={[
        {
          dataKey: 'bandwidthRecv',
          label: 'Bytes Received/sec',
          color: '#4ade80',
        },
        {
          dataKey: 'bandwidthSent',
          label: 'Bytes Sent/sec',
          color: '#60a5fa',
        },
      ]}
      title="Real-Time Bandwidth Usage"
      downloadFileName="bandwidth-usage"
      showLegend={false}
      height={300}
      headerRight={
        <div className="flex items-center gap-0.5 rounded-md bg-gray-800 p-0.5">
          {TIME_RANGES.map(({ label }) => (
            <button
              key={label}
              type="button"
              aria-pressed={timeRange === label}
              onClick={() => setTimeRange(label)}
              className={`rounded px-2 py-0.5 text-xs font-medium transition-colors ${
                timeRange === label
                  ? 'border border-gray-600 bg-[#1e1e1e] text-white'
                  : 'text-gray-500 hover:text-gray-300'
              }`}
            >
              {label}
            </button>
          ))}
        </div>
      }
      xAxisTickFormatter={(timestamp) =>
        new Date(Number(timestamp)).toLocaleTimeString()
      }
      yAxisTickFormatter={(value) => formatBytes(value)}
      tooltipLabelFormatter={(timestamp) =>
        new Date(Number(timestamp)).toLocaleTimeString()
      }
      tooltipValueFormatter={(value) => formatBytes(Number(value))}
    />
  );
};

export default BandwidthPanel;
