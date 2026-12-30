//annimatedstats
export interface AnimatedStatCardProps {
  title: string;
  value: string;
  color?: string;
  unit?: string;
}

//Dashboard
export interface DashboardHeaderProps {
  activeTab: string;
  setActiveTab: (tab: string) => void;
}
//Latency
export interface LatencyData {
  chartData: {
    value: number;
    label: string;
    date: string;
    timestamp: number;
  }[];
  averageLatency: string;
  peakLatency: string;
  peerCount: number;
  validPings: number;
  timestamp: number;
}
export interface LatencyWebSocketMessage {
  type: 'latency_data';
  data: {
    pings: number[];
    averageLatency: number;
    peakLatency: number;
    peerCount: number;
    validPings: number;
    timestamp: string | number;
  };
}

export interface LatencyHistoryEntry {
  value: number;
  timestamp: number;
  date: string;
  label: string;
}

//Transactions
export type TransactionDataItem = {
  value: number;
  label: string;
  date: Date;
  timestamp: number;
};

export type TransactionStats = {
  txRate: number;
  mempoolSize: number;
  avgFeeRate: number;
  avgTxSize: number;
  averagingWindow?: number;
};

export type TransactionTabProps = {
  chartHovered: boolean;
  setChartHovered: (val: boolean) => void;
  timeRange: string;
};

export interface AdvancedchartProps {
  data: { value: number; timestamp: number }[];
  yLabel: string;
  unit: string;
  lineColor?: string;
  title?: string;
  description?: React.ReactNode;
  headerRight?: React.ReactNode;
  downloadFileName?: string;
  compact?: boolean;
}
//Reward section

export interface RewardPoint {
  height: number;
  timestamp: string;
  rewardBTC: number;
  rewardUSD: number;
}
export type BeadId = string;

export interface PoolData {
  rank: number;
  pool: string;
  hashrate: number;
  blocks: number;
  avgHealth: string | number;
  avgBlockFees: string | number;
  emptyBlocks: number;
  latestBlockHeight: number;
  poolLink: string;
}
