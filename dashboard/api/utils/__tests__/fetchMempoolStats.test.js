import axios from 'axios';
import { fetchMempoolStats } from '../fetchMempoolStats';

jest.mock('axios');

const originalEnv = process.env;

beforeEach(() => {
  jest.resetAllMocks();

  process.env = {
    ...originalEnv,
    MEMPOOL_URL: 'https://mempool.space',
  };
});

afterEach(() => {
  process.env = originalEnv;
});

describe('fetchMempoolStats', () => {
  const mockStatsData = {
    count: 5000,
    vsize: 2500000,
    total_fee: 50000000, // 0.5 BTC in satoshis
  };

  const mockFeesData = {
    fastestFee: 20,
    halfHourFee: 15,
    hourFee: 10,
    economyFee: 5,
    minimumFee: 1,
  };

  const mockOneMinuteBlockData = [
    {
      avgFee_0: 1,
      avgFee_10: 5,
      avgFee_25: 8,
      avgFee_50: 12,
      avgFee_75: 18,
      avgFee_90: 25,
      avgFee_100: 50,
    },
  ];

  const mockBlockFeesData = [
    {
      avgHeight: 800000,
      timestamp: 1640995200, // Jan 1, 2022 00:00:00 UTC
      avgFees: 25000000, // 0.25 BTC in satoshis
      USD: 45000, // BTC price in USD at this block
    },
  ];

  const mockPrices = {
    time: 1640995200,
    USD: 45000.5,
    EUR: 41000,
    GBP: 35000,
    JPY: 6500000,
  };

  it('should handle empty one minute block data array', async () => {
    axios.get
      .mockResolvedValueOnce({ data: mockStatsData })
      .mockResolvedValueOnce({ data: mockFeesData })
      .mockResolvedValueOnce({ data: [] }) // Empty array
      .mockResolvedValueOnce({ data: mockBlockFeesData })
      .mockResolvedValueOnce({ data: mockPrices });

    const result = await fetchMempoolStats();

    expect(result?.fee_distribution).toEqual({
      min: undefined,
      '10th': undefined,
      '25th': undefined,
      median: undefined,
      '75th': undefined,
      '90th': undefined,
      max: undefined,
    });
  });

  it('should return BTC fees with mempool.space rates to convert them', async () => {
    axios.get
      .mockResolvedValueOnce({ data: mockStatsData })
      .mockResolvedValueOnce({ data: mockFeesData })
      .mockResolvedValueOnce({ data: mockOneMinuteBlockData })
      .mockResolvedValueOnce({ data: mockBlockFeesData })
      .mockResolvedValueOnce({ data: mockPrices });

    const result = await fetchMempoolStats();

    expect(axios.get).toHaveBeenLastCalledWith(
      'https://mempool.space/api/v1/prices'
    );

    expect(result?.currency_rates).toEqual({
      USD: 45000.5,
      EUR: 41000,
      JPY: 6500000,
    });
    expect(result?.mempool).toEqual({
      count: 5000,
      vsize: 2500000,
      total_fee_btc: 0.5,
    });
    expect(result?.fees.high_priority).toEqual({
      sats_per_vbyte: 20,
      fee_btc: 0.0000002,
    });
  });

  it('should price the latest block fees with the block USD price', async () => {
    axios.get
      .mockResolvedValueOnce({ data: mockStatsData })
      .mockResolvedValueOnce({ data: mockFeesData })
      .mockResolvedValueOnce({ data: mockOneMinuteBlockData })
      .mockResolvedValueOnce({ data: mockBlockFeesData })
      .mockResolvedValueOnce({ data: mockPrices });

    const result = await fetchMempoolStats();

    expect(result?.block_fee_history[0]).toMatchObject({
      height: 800000,
      btc: 0.25,
      usd: 11250,
    });
  });
  it('should handle network error and return null', async () => {
    const consoleErrorSpy = jest.spyOn(console, 'error').mockImplementation();

    axios.get.mockRejectedValueOnce(new Error('Network Error'));

    const result = await fetchMempoolStats();

    expect(result).toBeNull();
    expect(consoleErrorSpy).toHaveBeenCalledWith(
      '[fetchMempoolStats] Failed to fetch:',
      'Network Error'
    );

    consoleErrorSpy.mockRestore();
  });

  it('should handle currency rate API failure', async () => {
    const consoleErrorSpy = jest.spyOn(console, 'error').mockImplementation();

    axios.get
      .mockResolvedValueOnce({ data: mockStatsData })
      .mockResolvedValueOnce({ data: mockFeesData })
      .mockResolvedValueOnce({ data: mockOneMinuteBlockData })
      .mockResolvedValueOnce({ data: mockBlockFeesData })
      .mockRejectedValueOnce(new Error('Currency API Error'));

    const result = await fetchMempoolStats();

    expect(result).toBeNull();
    expect(consoleErrorSpy).toHaveBeenCalledWith(
      '[fetchMempoolStats] Failed to fetch:',
      'Currency API Error'
    );

    consoleErrorSpy.mockRestore();
  });
});
