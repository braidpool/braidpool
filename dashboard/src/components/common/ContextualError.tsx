import React, { useEffect, useRef, useState } from 'react';
import { createPortal } from 'react-dom';
import {
  AlertCircle,
  AlertTriangle,
  ArrowRight,
  ChevronDown,
  Copy,
  Download,
  X,
} from 'lucide-react';

export type ContextualErrorSeverity = 'error' | 'warning';

interface ContextualErrorProps {
  message: string;
  errorLine?: string;
  hint?: string;
  hintLabel?: string;
  severity?: ContextualErrorSeverity;
  compact?: boolean;
  align?: 'center' | 'right';
  showNodeHealthLink?: boolean;
  nodeHealthHref?: string;
  onViewNodeHealth?: () => void;
  details?: unknown;
  timestamp?: Date;
}

const ContextualError: React.FC<ContextualErrorProps> = ({
  message,
  errorLine,
  hint,
  hintLabel = 'Possible fix',
  severity = 'error',
  compact = false,
  align = 'center',
  showNodeHealthLink = false,
  nodeHealthHref = '/node-health',
  onViewNodeHealth,
  details,
  timestamp,
}) => {
  const [showDetails, setShowDetails] = useState(false);
  const [copied, setCopied] = useState(false);
  const [defaultTimestamp] = useState(() => new Date());
  const [popoverPos, setPopoverPos] = useState({ top: 0, right: 16 });
  const buttonRef = useRef<HTMLButtonElement | null>(null);
  const popoverRef = useRef<HTMLDivElement | null>(null);

  const isWarning = severity === 'warning';
  const Icon = isWarning ? AlertTriangle : AlertCircle;
  const hasExpandableContent = Boolean(
    errorLine || hint || details || showNodeHealthLink
  );

  useEffect(() => {
    if (!compact || !showDetails) return;

    const updatePosition = () => {
      if (!buttonRef.current) return;
      const rect = buttonRef.current.getBoundingClientRect();
      setPopoverPos({
        top: rect.bottom + 8,
        right: Math.max(12, window.innerWidth - rect.right),
      });
    };

    const handleKeyDown = (e: KeyboardEvent) => {
      if (e.key === 'Escape') setShowDetails(false);
    };

    const handleClickOutside = (e: MouseEvent) => {
      const target = e.target as Node;
      if (
        popoverRef.current &&
        !popoverRef.current.contains(target) &&
        buttonRef.current &&
        !buttonRef.current.contains(target)
      ) {
        setShowDetails(false);
      }
    };

    updatePosition();
    window.addEventListener('resize', updatePosition);
    window.addEventListener('scroll', updatePosition, true);
    window.addEventListener('keydown', handleKeyDown);
    document.addEventListener('mousedown', handleClickOutside);
    return () => {
      window.removeEventListener('resize', updatePosition);
      window.removeEventListener('scroll', updatePosition, true);
      window.removeEventListener('keydown', handleKeyDown);
      document.removeEventListener('mousedown', handleClickOutside);
    };
  }, [compact, showDetails]);

  const styles = isWarning
    ? {
        border: 'border-2 border-[#d4a017]/80',
        chip: 'bg-[#d4a017]/15 border-2 border-[#d4a017]/80 text-[#f3d27a] hover:bg-[#d4a017]/25',
        panel: 'bg-[#1e1e1e] border border-gray-400 text-gray-400',
        container:
          'bg-[#d4a017]/15 border-2 border-[#d4a017]/80 text-[#f3d27a]',
        icon: 'text-[#e0a800]',
        chevron: 'text-[#d4a017]',
        message: 'text-[#f3d27a]',
        hint: 'text-gray-400',
        toggleBtn: 'text-[#f3d27a] hover:text-white bg-[#d4a017]/20',
        divider: 'border-[#d4a017]/30',
        label: 'text-gray-200',
        timestamp: 'text-gray-500',
        actionBtn: 'bg-white/[0.06] hover:bg-white/[0.12] text-gray-200',
        pre: 'text-gray-300',
      }
    : {
        border: 'border-2 border-red-500/70',
        chip: 'bg-red-900/20 border-2 border-red-500/70 text-red-100 hover:bg-red-900/30',
        panel: 'bg-[#1e1e1e] border border-gray-400 text-gray-400',
        container: 'bg-red-900/20 border-2 border-red-500/70 text-red-200',
        icon: 'text-red-400',
        chevron: 'text-red-300',
        message: 'text-red-100',
        hint: 'text-gray-400',
        toggleBtn: 'text-red-300 hover:text-red-100 bg-red-900/30',
        divider: 'border-red-500/30',
        label: 'text-gray-200',
        timestamp: 'text-gray-500',
        actionBtn: 'bg-white/[0.06] hover:bg-white/[0.12] text-gray-200',
        pre: 'text-gray-300',
      };

  const formatDetails = (data: unknown): string => {
    if (typeof data === 'string') return data;
    try {
      return JSON.stringify(data, null, 2);
    } catch {
      return String(data);
    }
  };

  const detailsText = details ? formatDetails(details) : '';

  const handleCopy = async () => {
    try {
      await navigator.clipboard.writeText(detailsText);
      setCopied(true);
      setTimeout(() => setCopied(false), 2000);
    } catch {
      // Fallback: clipboard API may not be available in all contexts
    }
  };

  const handleDownload = () => {
    const blob = new Blob([detailsText], { type: 'text/plain' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = `${severity}_log_${new Date().toISOString()}.txt`;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    URL.revokeObjectURL(url);
  };

  const displayTimestamp = timestamp ?? defaultTimestamp;

  const nodeHealthButton = showNodeHealthLink ? (
    onViewNodeHealth ? (
      <button
        type="button"
        onClick={onViewNodeHealth}
        className="inline-flex items-center gap-1 text-sm font-normal text-blue-400 hover:text-blue-300 hover:underline transition-colors cursor-pointer"
      >
        <span>View details in Node Health</span>
        <ArrowRight className="w-3.5 h-3.5" />
      </button>
    ) : (
      <a
        href={nodeHealthHref}
        className="inline-flex items-center gap-1 text-sm font-normal text-blue-400 hover:text-blue-300 hover:underline transition-colors"
      >
        <span>View details in Node Health</span>
        <ArrowRight className="w-3.5 h-3.5" />
      </a>
    )
  ) : null;

  if (compact) {
    return (
      <div
        role={isWarning ? 'status' : 'alert'}
        className={`flex flex-col ${align === 'right' ? 'items-end' : 'items-center'}`}
      >
        {hasExpandableContent ? (
          <button
            ref={buttonRef}
            type="button"
            onClick={() => setShowDetails((prev) => !prev)}
            aria-expanded={showDetails}
            aria-label={message}
            title={message}
            className={`inline-flex items-center gap-1.5 px-2.5 py-1.5 rounded-lg transition-colors cursor-pointer ${styles.chip}`}
          >
            <Icon className={`w-4 h-4 ${styles.icon} flex-shrink-0`} />
            <span className="text-sm font-medium">{message}</span>
            <ChevronDown
              className={`w-3.5 h-3.5 ${styles.chevron} transition-transform ${showDetails ? 'rotate-180' : ''}`}
            />
          </button>
        ) : (
          <span
            aria-label={message}
            title={message}
            className={`inline-flex items-center gap-1.5 px-2.5 py-1.5 rounded-lg ${styles.chip}`}
          >
            <Icon className={`w-4 h-4 ${styles.icon} flex-shrink-0`} />
          </span>
        )}

        {hasExpandableContent &&
          showDetails &&
          createPortal(
            <div
              ref={popoverRef}
              role="dialog"
              aria-label={message}
              style={{ top: popoverPos.top, right: popoverPos.right }}
              className="fixed z-50 w-80 rounded-xl bg-[#252525] px-5 py-4 shadow-2xl text-left"
            >
              <div className="flex justify-end">
                <button
                  type="button"
                  onClick={() => setShowDetails(false)}
                  aria-label="Close details"
                  className="text-gray-400 hover:text-white transition-colors cursor-pointer -mt-1 -mr-1"
                >
                  <X className="w-4 h-4" />
                </button>
              </div>

              {errorLine && (
                <div className="mb-3">
                  <p className="text-sm font-medium text-gray-200 mb-1">
                    Error:
                  </p>
                  <p className="text-sm font-normal leading-relaxed text-gray-400">
                    {errorLine}
                  </p>
                </div>
              )}

              {hint && (
                <div className="mb-3">
                  <p className="text-sm font-medium text-gray-200 mb-1">
                    {hintLabel}:
                  </p>
                  <p className="text-sm font-normal leading-relaxed text-gray-400">
                    {hint}
                  </p>
                </div>
              )}

              {nodeHealthButton && (
                <div className="mt-2">{nodeHealthButton}</div>
              )}

              {!showNodeHealthLink && !!details && (
                <div
                  className={
                    errorLine || hint
                      ? 'mt-3 pt-3 border-t border-white/10'
                      : ''
                  }
                >
                  <div className="flex justify-between items-center mb-2">
                    <div className="flex items-center gap-2">
                      <span className="text-xs text-gray-300 uppercase tracking-wider">
                        Technical Details
                      </span>
                      <span className="text-xs text-gray-500">
                        {displayTimestamp.toLocaleTimeString()}
                      </span>
                    </div>
                    <div className="flex gap-1.5">
                      <button
                        type="button"
                        onClick={handleCopy}
                        className={`flex items-center gap-1 text-xs ${styles.actionBtn} px-2 py-0.5 rounded transition-colors cursor-pointer`}
                      >
                        <Copy className="w-3 h-3" />
                        {copied ? 'Copied!' : 'Copy'}
                      </button>
                      <button
                        type="button"
                        onClick={handleDownload}
                        className={`flex items-center gap-1 text-xs ${styles.actionBtn} px-2 py-0.5 rounded transition-colors cursor-pointer`}
                      >
                        <Download className="w-3 h-3" />
                        Download
                      </button>
                    </div>
                  </div>
                  <pre className="bg-black/40 p-2.5 rounded text-xs text-gray-300 font-mono overflow-x-auto max-h-52 whitespace-pre-wrap text-left">
                    {detailsText}
                  </pre>
                </div>
              )}
            </div>,
            document.body
          )}
      </div>
    );
  }

  return (
    <div
      role={isWarning ? 'status' : 'alert'}
      className={`${styles.container} rounded-lg px-4 py-3 mb-4 w-full max-w-4xl mx-auto`}
    >
      <div className="flex items-center justify-between gap-3">
        <div className="flex items-center gap-2 text-left">
          <Icon className={`w-5 h-5 ${styles.icon} flex-shrink-0`} />
          <span className={`text-base font-semibold ${styles.message}`}>
            {message}
          </span>
        </div>

        {hasExpandableContent && (
          <button
            type="button"
            onClick={() => setShowDetails(!showDetails)}
            aria-expanded={showDetails}
            className={`flex items-center gap-1 text-xs font-normal ${styles.toggleBtn} transition-colors px-2 py-1 rounded cursor-pointer flex-shrink-0`}
          >
            {showDetails ? 'Less info' : 'More info'}
            <ChevronDown
              className={`w-3.5 h-3.5 transition-transform ${showDetails ? 'rotate-180' : ''}`}
            />
          </button>
        )}
      </div>

      {hasExpandableContent && showDetails && (
        <div className={`mt-3 pt-3 border-t ${styles.divider}`}>
          {errorLine && (
            <div className="mb-3">
              <p className={`text-sm font-semibold mb-1 ${styles.label}`}>
                Error:
              </p>
              <p className={`text-sm font-normal ${styles.hint}`}>
                {errorLine}
              </p>
            </div>
          )}
          {hint && (
            <div className="mb-3">
              <p className={`text-sm font-semibold mb-1 ${styles.label}`}>
                {hintLabel}:
              </p>
              <p className={`text-sm font-normal ${styles.hint}`}>{hint}</p>
            </div>
          )}
          {!!details && (
            <>
              <div className="flex justify-between items-center mb-2">
                <div className="flex items-center gap-3">
                  <span
                    className={`text-xs ${styles.label} uppercase tracking-wider`}
                  >
                    Technical Details
                  </span>
                  <span className={`text-xs ${styles.timestamp}`}>
                    {displayTimestamp.toLocaleString()}
                  </span>
                </div>
                <div className="flex gap-2">
                  <button
                    type="button"
                    onClick={handleCopy}
                    className={`flex items-center gap-1 text-xs ${styles.actionBtn} px-2 py-1 rounded transition-colors cursor-pointer`}
                  >
                    <Copy className="w-3 h-3" />
                    {copied ? 'Copied!' : 'Copy'}
                  </button>
                  <button
                    type="button"
                    onClick={handleDownload}
                    className={`flex items-center gap-1 text-xs ${styles.actionBtn} px-2 py-1 rounded transition-colors cursor-pointer`}
                  >
                    <Download className="w-3 h-3" />
                    Download
                  </button>
                </div>
              </div>
              <pre
                className={`bg-black/40 p-3 rounded text-xs ${styles.pre} font-mono overflow-x-auto whitespace-pre-wrap text-left`}
              >
                {detailsText}
              </pre>
            </>
          )}
          {nodeHealthButton && (
            <div className="mt-3 flex justify-end">{nodeHealthButton}</div>
          )}
        </div>
      )}
    </div>
  );
};

export default ContextualError;
