import { Miner, MinerAlert as Alert } from './Types';
import { THRESHOLDS } from './Constant';

const isHashrateAbnormal = (
  current: number | undefined,
  expected: number | undefined
): boolean => {
  if (!expected || expected <= 0) return false;
  const actual = current ?? 0;
  return (
    Math.abs(actual - expected) / expected > THRESHOLDS.HASHRATE_DEVIATION_RATIO
  );
};

const isFrequencyLow = (
  frequency: number | undefined,
  expectedFrequency: number | undefined
): boolean => {
  if (!frequency || frequency <= 0) return false;
  if (expectedFrequency && expectedFrequency > 0) {
    return frequency < expectedFrequency * THRESHOLDS.FREQUENCY_LOW_RATIO;
  }
  return frequency < THRESHOLDS.FREQUENCY_MIN_MHZ;
};

const determineStatus = (data: any): 'online' | 'warning' | 'offline' => {
  // Truly offline device not responding on the network
  if (!data.is_online) return 'offline';
  // Online but not mining = thermal protection(overheat mode), error stop, or initialising
  if (data.is_mining === false || data.is_mining == null) return 'warning';

  if (
    (data.temperature || 0) > THRESHOLDS.ASIC_TEMP_CRITICAL ||
    (data.vr_temperature || 0) > THRESHOLDS.VR_TEMP_CRITICAL ||
    isHashrateAbnormal(data.hashrate_current, data.expected_hashrate) ||
    isFrequencyLow(data.frequency, data.expected_frequency) ||
    (data.errors?.length || 0) > 0
  )
    return 'warning';
  return 'online';
};

export const mapApiToMiner = (m: any, lastSeenFallback = 'Never'): Miner => ({
  id: m.id,
  ip: m.ip,
  hostname: m.hostname || 'Unknown',
  mac: m.mac || 'Unknown',
  make: m.make || 'Unknown',
  model: m.model || 'Unknown',
  firmware: m.firmware || 'Unknown',
  status: determineStatus(m),
  is_mining: m.is_mining || false,
  uptime: m.uptime || 0,
  errors: m.errors || [],
  alerts: 0,
  lastSeen: m.last_seen
    ? new Date(m.last_seen).toLocaleTimeString()
    : lastSeenFallback,
  hashrate_current: m.hashrate_current || 0,
  hashrate_avg: m.hashrate_avg || 0,
  expected_hashrate: m.expected_hashrate || 0,
  temperature: m.temperature || 0,
  temperature_max: m.temperature_max || 0,
  vr_temperature: m.vr_temperature || 0,
  power_usage: m.power_usage || 0,
  power_limit: m.power_limit || 0,
  efficiency: m.efficiency || 0,
  voltage: m.voltage || 0,
  fan_speeds: m.fan_speeds || [],
  chip_count: m.chip_count || 0,
  frequency: m.frequency,
  expected_frequency: m.expected_frequency,
  primary_pool: m.primary_pool || 'No Pool',
  pools: m.pools || [],
});

// alerts from the device (reporting actual values vs expected operating ranges)
export const getAlerts = (miner: Miner): Alert[] => {
  if (miner.status === 'offline') return [];
  const alerts: Alert[] = [];
  if (!miner.is_mining) {
    const temp = miner.temperature || 0;
    if (temp > 0 && temp >= THRESHOLDS.ASIC_TEMP_CRITICAL - 10) {
      alerts.push({
        message: `Overheat Mode (${temp}\u00B0C, max ${THRESHOLDS.ASIC_TEMP_CRITICAL}\u00B0C)`,
      });
    } else if (miner.errors && miner.errors.length > 0) {
      alerts.push({ message: 'Stopped — device error' });
    } else {
      alerts.push({ message: 'Not Mining' });
    }
  }
  if (miner.temperature > THRESHOLDS.ASIC_TEMP_CRITICAL) {
    alerts.push({
      message: `ASIC Temp High (${miner.temperature}\u00B0C > ${THRESHOLDS.ASIC_TEMP_CRITICAL}\u00B0C max)`,
    });
  }
  if (miner.vr_temperature > THRESHOLDS.VR_TEMP_CRITICAL) {
    alerts.push({
      message: `VR Temp High (${miner.vr_temperature}\u00B0C > ${THRESHOLDS.VR_TEMP_CRITICAL}\u00B0C max)`,
    });
  }
  if (
    miner.is_mining &&
    isHashrateAbnormal(miner.hashrate_current, miner.expected_hashrate)
  ) {
    alerts.push({
      message: `Abnormal Hashrate (${miner.hashrate_current.toFixed(2)} TH/s vs ${miner.expected_hashrate.toFixed(2)} TH/s expected)`,
    });
  }
  if (isFrequencyLow(miner.frequency, miner.expected_frequency)) {
    const expectedLabel =
      miner.expected_frequency && miner.expected_frequency > 0
        ? `${miner.expected_frequency} MHz expected`
        : `${THRESHOLDS.FREQUENCY_MIN_MHZ} MHz min`;
    alerts.push({
      message: `Low Frequency (${miner.frequency} MHz < ${expectedLabel})`,
    });
  }
  if (miner.voltage && miner.voltage < THRESHOLDS.VOLTAGE_LOW) {
    alerts.push({
      message: `Voltage Low (${miner.voltage}V < ${THRESHOLDS.VOLTAGE_LOW}V min)`,
    });
  }
  if (
    miner.fan_speeds !== undefined &&
    miner.fan_speeds.some((s) => s < THRESHOLDS.FAN_SPEED_LOW)
  ) {
    const minFan = Math.min(...miner.fan_speeds);
    alerts.push({
      message: `Fan Speed Low (${minFan} RPM < ${THRESHOLDS.FAN_SPEED_LOW} RPM min)`,
    });
  }
  return alerts;
};
