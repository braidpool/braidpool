import React, { useEffect, useRef, useState } from 'react';
import {
  AlertCircle,
  AlertTriangle,
  CheckCircle2,
  ChevronDown,
  Copy,
  Download,
  Trash2,
} from 'lucide-react';
import { NodeDiagnosticLog } from './Types';

interface DiagnosticsPanelProps {
  logs: NodeDiagnosticLog[];
  liveConditions: NodeDiagnosticLog[];
  highlightedErrorId?: string | null;
  onClearLogs?: () => void;
}

const formatRaw = (data: unknown): string => {
  if (typeof data === 'string') return data;
  try {
    return JSON.stringify(data, null, 2);
  } catch {
    return String(data);
  }
};

type SeverityFilter = 'all' | 'error' | 'warning';

interface GroupedDiagnosticLog {
  entry: NodeDiagnosticLog;
  count: number;
  ids: string[];
}

const getGroupKey = (entry: NodeDiagnosticLog): string =>
  [
    entry.severity,
    entry.method,
    entry.code ?? '',
    entry.message,
    entry.errorLine,
  ].join('|');

const getTimeMs = (timestamp: string): number => {
  const ms = new Date(timestamp).getTime();
  return Number.isNaN(ms) ? 0 : ms;
};

const groupAndSortLogs = (
  entries: NodeDiagnosticLog[]
): GroupedDiagnosticLog[] => {
  const groups = new Map<string, GroupedDiagnosticLog>();

  for (const entry of entries) {
    const key = getGroupKey(entry);
    const existing = groups.get(key);
    if (!existing) {
      groups.set(key, { entry, count: 1, ids: [entry.id] });
    } else {
      existing.count += 1;
      existing.ids.push(entry.id);
      if (getTimeMs(entry.timestamp) > getTimeMs(existing.entry.timestamp)) {
        existing.entry = entry;
      }
    }
  }

  return Array.from(groups.values()).sort(
    (a, b) => getTimeMs(b.entry.timestamp) - getTimeMs(a.entry.timestamp)
  );
};

const LogEntryRow: React.FC<{
  entry: NodeDiagnosticLog;
  count: number;
  isHighlighted?: boolean;
}> = ({ entry, count, isHighlighted = false }) => {
  const [expanded, setExpanded] = useState(false);
  const [copied, setCopied] = useState(false);
  const rowRef = useRef<HTMLDivElement | null>(null);

  useEffect(() => {
    if (isHighlighted && rowRef.current?.scrollIntoView) {
      rowRef.current.scrollIntoView({ behavior: 'smooth', block: 'center' });
    }
  }, [isHighlighted]);

  const isWarning = entry.severity === 'warning';
  const Icon = isWarning ? AlertTriangle : AlertCircle;
  const rawText = entry.raw ? formatRaw(entry.raw) : '';

  const handleCopy = async () => {
    try {
      await navigator.clipboard.writeText(rawText);
      setCopied(true);
      setTimeout(() => setCopied(false), 2000);
    } catch {
      // Clipboard unavailable
    }
  };

  const handleDownload = () => {
    const content = [
      `Timestamp: ${entry.timestamp}`,
      `Severity: ${entry.severity}`,
      `Source: ${entry.method}`,
      `Headline: ${entry.message}`,
      `Error: ${entry.errorLine}`,
      entry.hint ? `Possible fix: ${entry.hint}` : '',
      rawText ? `\nTechnical Details:\n${rawText}` : '',
    ]
      .filter(Boolean)
      .join('\n');
    const blob = new Blob([content], { type: 'text/plain' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = `${entry.severity}_log_${entry.timestamp.replace(/[:.]/g, '-')}.txt`;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    URL.revokeObjectURL(url);
  };

  return (
    <div
      ref={rowRef}
      data-error-id={entry.id}
      className={`rounded-lg border px-4 py-3 transition-shadow ${
        isWarning
          ? 'bg-[#d4a017]/10 border-[#d4a017]/60'
          : 'bg-red-900/15 border-red-500/50'
      } ${isHighlighted ? 'ring-2 ring-blue-400/80' : ''}`}
    >
      <div className="flex flex-wrap items-start justify-between gap-2">
        <div className="flex items-start gap-2.5 min-w-0">
          <Icon
            className={`w-4 h-4 mt-0.5 flex-shrink-0 ${
              isWarning ? 'text-[#e0a800]' : 'text-red-400'
            }`}
          />
          <div className="min-w-0">
            <div className="flex flex-wrap items-center gap-2">
              <span
                className={`text-sm font-semibold ${
                  isWarning ? 'text-[#f3d27a]' : 'text-red-200'
                }`}
              >
                {entry.message}
              </span>
              <span className="px-1.5 py-0.5 rounded bg-black/40 text-xs font-mono text-gray-300">
                {entry.method}
              </span>
              {entry.code !== undefined && (
                <span className="px-1.5 py-0.5 rounded bg-black/40 text-xs font-mono text-gray-400">
                  code: {String(entry.code)}
                </span>
              )}
              {count > 1 && (
                <span
                  aria-label={`Repeated ${count} times`}
                  className="px-1.5 py-0.5 rounded bg-white/10 text-xs font-mono text-gray-200"
                >
                  &times;{count}
                </span>
              )}
            </div>
            <p className="text-sm text-gray-300 mt-1">{entry.errorLine}</p>
          </div>
        </div>

        <div className="flex items-center gap-2 flex-shrink-0">
          <span className="text-xs text-gray-500 font-mono">
            {new Date(entry.timestamp).toLocaleTimeString()}
          </span>
          {rawText && (
            <button
              type="button"
              onClick={() => setExpanded((prev) => !prev)}
              aria-expanded={expanded}
              className="inline-flex items-center gap-1 text-xs text-gray-300 hover:text-white bg-white/[0.06] hover:bg-white/[0.12] px-2 py-1 rounded transition-colors cursor-pointer"
            >
              <span>{expanded ? 'Hide details' : 'Details'}</span>
              <ChevronDown
                className={`w-3.5 h-3.5 transition-transform ${
                  expanded ? 'rotate-180' : ''
                }`}
              />
            </button>
          )}
        </div>
      </div>

      {expanded && rawText && (
        <div className="mt-3 pt-3 border-t border-white/10">
          <div className="flex items-center justify-between mb-2">
            <span className="text-xs text-gray-300 uppercase tracking-wider">
              Technical Details
            </span>
            <div className="flex gap-1.5">
              <button
                type="button"
                onClick={handleCopy}
                className="flex items-center gap-1 text-xs bg-white/[0.06] hover:bg-white/[0.12] text-gray-200 px-2 py-0.5 rounded transition-colors cursor-pointer"
              >
                <Copy className="w-3 h-3" />
                {copied ? 'Copied!' : 'Copy'}
              </button>
              <button
                type="button"
                onClick={handleDownload}
                className="flex items-center gap-1 text-xs bg-white/[0.06] hover:bg-white/[0.12] text-gray-200 px-2 py-0.5 rounded transition-colors cursor-pointer"
              >
                <Download className="w-3 h-3" />
                Download
              </button>
            </div>
          </div>
          <pre className="bg-black/40 p-2.5 rounded text-xs text-gray-300 font-mono overflow-x-auto max-h-56 whitespace-pre-wrap text-left">
            {rawText}
          </pre>
        </div>
      )}
    </div>
  );
};

export const DiagnosticsPanel: React.FC<DiagnosticsPanelProps> = ({
  logs,
  liveConditions,
  highlightedErrorId,
  onClearLogs,
}) => {
  const [filter, setFilter] = useState<SeverityFilter>('all');
  const allEntries = [...liveConditions, ...logs];
  const groupedEntries = groupAndSortLogs(allEntries);
  const errorCount = groupedEntries.filter(
    (g) => g.entry.severity === 'error'
  ).length;
  const warningCount = groupedEntries.filter(
    (g) => g.entry.severity === 'warning'
  ).length;
  const visibleEntries =
    filter === 'all'
      ? groupedEntries
      : groupedEntries.filter((g) => g.entry.severity === filter);

  const handleDownloadAll = () => {
    const content = JSON.stringify(allEntries, null, 2);
    const blob = new Blob([content], { type: 'application/json' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = `node_diagnostics_${new Date().toISOString()}.json`;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    URL.revokeObjectURL(url);
  };

  return (
    <div className="w-full rounded-lg border border-gray-700 p-5 space-y-4">
      <div className="flex flex-wrap items-center justify-between gap-2">
        <div>
          <h3 className="text-lg text-white font-semibold">
            Node Diagnostics &amp; Logs
          </h3>
          <p className="text-xs text-gray-400">
            RPC errors, connection issues, and live node warnings
          </p>
        </div>

        {allEntries.length > 0 && (
          <div className="flex items-center gap-2">
            <button
              type="button"
              onClick={handleDownloadAll}
              className="inline-flex items-center gap-1.5 text-xs bg-white/[0.06] hover:bg-white/[0.12] text-gray-200 px-2.5 py-1.5 rounded transition-colors cursor-pointer"
            >
              <Download className="w-3.5 h-3.5" />
              Export Logs
            </button>
            {logs.length > 0 && onClearLogs && (
              <button
                type="button"
                onClick={onClearLogs}
                className="inline-flex items-center gap-1.5 text-xs bg-white/[0.06] hover:bg-white/[0.12] text-gray-300 px-2.5 py-1.5 rounded transition-colors cursor-pointer"
              >
                <Trash2 className="w-3.5 h-3.5" />
                Clear
              </button>
            )}
          </div>
        )}
      </div>

      {groupedEntries.length > 0 && (
        <div
          className="flex flex-wrap items-center gap-2"
          role="tablist"
          aria-label="Filter diagnostic logs"
        >
          {(
            [
              { key: 'all', label: `All (${groupedEntries.length})` },
              { key: 'error', label: `Errors (${errorCount})` },
              { key: 'warning', label: `Warnings (${warningCount})` },
            ] as const
          ).map(({ key, label }) => {
            const active = filter === key;
            return (
              <button
                key={key}
                type="button"
                role="tab"
                aria-selected={active}
                onClick={() => setFilter(key)}
                className={`px-3 py-1 rounded-md text-xs font-medium transition-colors cursor-pointer ${
                  active
                    ? 'bg-white/15 text-white border border-white/25'
                    : 'bg-white/[0.04] text-gray-400 border border-transparent hover:bg-white/[0.08] hover:text-gray-200'
                }`}
              >
                {label}
              </button>
            );
          })}
        </div>
      )}

      {allEntries.length === 0 ? (
        <div className="flex items-center gap-2.5 py-8 justify-center text-sm text-green-400">
          <CheckCircle2 className="w-4 h-4" />
          <span>
            All systems healthy — no node errors or warnings recorded.
          </span>
        </div>
      ) : visibleEntries.length === 0 ? (
        <div className="py-6 text-center text-sm text-gray-400">
          {filter === 'error' ? 'No errors recorded.' : 'No warnings recorded.'}
        </div>
      ) : (
        <div className="space-y-3">
          {visibleEntries.map(({ entry, count, ids }) => (
            <LogEntryRow
              key={entry.id}
              entry={entry}
              count={count}
              isHighlighted={
                Boolean(highlightedErrorId) && ids.includes(highlightedErrorId!)
              }
            />
          ))}
        </div>
      )}
    </div>
  );
};

export default DiagnosticsPanel;
