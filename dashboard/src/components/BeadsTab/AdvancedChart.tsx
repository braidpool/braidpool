import {
  LineChart,
  Line,
  XAxis,
  YAxis,
  Tooltip,
  CartesianGrid,
  ResponsiveContainer,
} from 'recharts';
import { useRef } from 'react';
import { downloadSvgFromContainer } from '../../utils/downloadSvg';
import { Download } from 'lucide-react';

import { AdvancedchartProps } from './lib/Types';

const CHART_HEIGHT = 350;

export default function AdvancedChart({
  data,
  yLabel,
  unit,
  lineColor = '#3b82f6',
  title,
  description,
  headerRight,
  downloadFileName = 'advanced-chart',
  compact = false,
}: AdvancedchartProps) {
  const chartContainerRef = useRef<HTMLDivElement | null>(null);
  const chartHeight = compact ? 270 : CHART_HEIGHT;

  const handleDownload = () => {
    if (!chartContainerRef.current) return;
    downloadSvgFromContainer(chartContainerRef.current, downloadFileName);
  };

  const downloadButton = (
    <button
      onClick={handleDownload}
      className="p-1.5 rounded text-gray-500 hover:text-gray-300 hover:bg-gray-800 transition-colors"
      aria-label="Download chart"
    >
      <Download className="w-4 h-4" />
    </button>
  );

  return (
    <div
      className="relative border border-gray-800/50 rounded-xl p-4 w-full backdrop-blur-md overflow-hidden"
      style={{ minHeight: title ? chartHeight + 48 : chartHeight }}
    >
      {title && (
        <div
          className={
            compact
              ? 'flex flex-wrap items-start justify-between gap-3 mb-3'
              : 'flex items-start justify-between mb-4'
          }
        >
          <div className="flex min-w-0 flex-col">
            <div className="flex items-center gap-2">
              <h3 className="text-xl font-bold text-blue-300">{title}</h3>
              {!compact && downloadButton}
            </div>
            {description && (
              <div className="text-sm text-gray-400 mt-1">{description}</div>
            )}
          </div>
          {(headerRight || compact) && (
            <div className="flex items-center gap-2">
              {headerRight}
              {compact && downloadButton}
            </div>
          )}
        </div>
      )}
      <div
        ref={chartContainerRef}
        style={{ width: '100%', height: chartHeight }}
      >
        <ResponsiveContainer width="100%" height="100%">
          <LineChart data={data}>
            <CartesianGrid stroke="#444" />
            <XAxis
              className="text-sm"
              dataKey="timestamp"
              domain={['auto', 'auto']}
              type="number"
              scale="time"
              {...(compact ? { minTickGap: 36, tickMargin: 8 } : {})}
              tickFormatter={(ts) =>
                new Date(ts).toLocaleTimeString([], {
                  hour: '2-digit',
                  minute: '2-digit',
                  second: '2-digit',
                })
              }
              tick={{ fill: '#aaa' }}
            />
            <YAxis
              className="text-sm"
              tick={{ fill: '#aaa' }}
              unit={` ${unit}`}
              {...(compact ? { width: 78, tickMargin: 8 } : {})}
            />
            <Tooltip
              contentStyle={{
                backgroundColor: '#2d2d2d',
                borderColor: '#555',
              }}
              labelFormatter={(ts) =>
                new Date(ts).toLocaleTimeString([], {
                  hour: '2-digit',
                  minute: '2-digit',
                  second: '2-digit',
                })
              }
              formatter={(value: number) => [
                `${value.toFixed(2)} ${unit}`,
                yLabel,
              ]}
            />
            <Line
              type="monotone"
              dataKey="value"
              stroke={lineColor}
              strokeWidth={2}
              dot={compact && data.length === 1 ? { r: 3 } : false}
            />
          </LineChart>
        </ResponsiveContainer>
      </div>
    </div>
  );
}
