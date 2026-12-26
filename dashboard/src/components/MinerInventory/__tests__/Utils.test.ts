import { getAlerts, mapApiToMiner } from '../Utils';
import { Miner } from '../Types';

const buildMiner = (overrides: Partial<Miner> = {}): Miner => ({
  id: 'miner-1',
  ip: '192.168.1.50',
  hostname: 'bitaxe-01',
  mac: 'AA:BB:CC:DD:EE:FF',
  make: 'Bitaxe',
  model: 'Ultra',
  firmware: '2.1.0',
  status: 'online',
  is_mining: true,
  uptime: 3600,
  errors: [],
  alerts: 0,
  lastSeen: '12:00:00',
  hashrate_current: 100,
  hashrate_avg: 100,
  expected_hashrate: 100,
  temperature: 65,
  temperature_max: 70,
  vr_temperature: 70,
  power_usage: 15,
  power_limit: 20,
  efficiency: 15,
  voltage: 5,
  fan_speeds: [3000],
  chip_count: 1,
  frequency: 500,
  expected_frequency: 500,
  primary_pool: 'braidpool',
  pools: [],
  ...overrides,
});

describe('MinerInventory Utils - device-level issue detection', () => {
  it('returns no alerts for a healthy miner within expected ranges', () => {
    const miner = buildMiner();
    expect(getAlerts(miner)).toEqual([]);
  });

  it('detects overheating ASIC and VR temperatures with actual vs max values', () => {
    const miner = buildMiner({ temperature: 92, vr_temperature: 101 });
    const messages = getAlerts(miner).map((a) => a.message);
    expect(messages).toContain('ASIC Temp High (92°C > 85°C max)');
    expect(messages).toContain('VR Temp High (101°C > 95°C max)');
  });

  it('detects abnormal low hashrate with actual vs expected values', () => {
    const miner = buildMiner({
      hashrate_current: 45,
      expected_hashrate: 100,
    });
    const messages = getAlerts(miner).map((a) => a.message);
    expect(messages).toContain(
      'Abnormal Hashrate (45.00 TH/s vs 100.00 TH/s expected)'
    );
  });

  it('detects low frequency against expected operating frequency', () => {
    const miner = buildMiner({
      frequency: 350,
      expected_frequency: 500,
    });
    const messages = getAlerts(miner).map((a) => a.message);
    expect(messages).toContain('Low Frequency (350 MHz < 500 MHz expected)');
  });

  it('detects low voltage and low fan speed with actual vs min thresholds', () => {
    const miner = buildMiner({
      voltage: 3.5,
      fan_speeds: [800, 2500],
    });
    const messages = getAlerts(miner).map((a) => a.message);
    expect(messages).toContain('Voltage Low (3.5V < 4V min)');
    expect(messages).toContain('Fan Speed Low (800 RPM < 1000 RPM min)');
  });

  it('marks miner status as warning in mapApiToMiner on abnormal hashrate or low frequency', () => {
    const lowHashrateMiner = mapApiToMiner({
      id: 'm2',
      ip: '192.168.1.51',
      is_online: true,
      is_mining: true,
      hashrate_current: 40,
      expected_hashrate: 100,
      temperature: 60,
      vr_temperature: 65,
    });
    expect(lowHashrateMiner.status).toBe('warning');

    const lowFreqMiner = mapApiToMiner({
      id: 'm3',
      ip: '192.168.1.52',
      is_online: true,
      is_mining: true,
      hashrate_current: 100,
      expected_hashrate: 100,
      frequency: 300,
      expected_frequency: 500,
      temperature: 60,
      vr_temperature: 65,
    });
    expect(lowFreqMiner.status).toBe('warning');
  });

  it('returns no alerts for an offline miner', () => {
    const miner = buildMiner({ status: 'offline', temperature: 95 });
    expect(getAlerts(miner)).toEqual([]);
  });
});
