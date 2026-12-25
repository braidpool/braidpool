import axios from 'axios';
import { fetchHashprice } from '../fetchHashprice';

jest.mock('axios');

const DAY_1 = 1795392000;
const DAY_2 = DAY_1 + 86400;
// At this difficulty one PH/s finds 1e-4 blocks per day
const DIFFICULTY = 8.64e23 / 2 ** 32;

const mockApi = (rewards, adjustments) =>
  axios.get.mockImplementation((url) =>
    Promise.resolve({
      data: url.includes('difficulty-adjustments') ? adjustments : rewards,
    })
  );

beforeEach(() => {
  jest.resetAllMocks();
  process.env.MEMPOOL_URL = 'https://mempool.space';
});

describe('fetchHashprice', () => {
  it('returns daily USD per PH/s using the difficulty at each block', async () => {
    mockApi(
      [
        // 3.125 BTC * $40,000 * 1e-4 = $12.50
        {
          avgHeight: 100,
          timestamp: DAY_1 + 600,
          avgRewards: 312500000,
          USD: 40000,
        },
        // after the difficulty doubles: 3.125 BTC * $48,000 * 1e-4 / 2 = $7.50
        {
          avgHeight: 300,
          timestamp: DAY_1 + 7200,
          avgRewards: 312500000,
          USD: 48000,
        },
        // no USD when price indexing is off, skipped
        {
          avgHeight: 350,
          timestamp: DAY_2 + 300,
          avgRewards: 312500000,
        },
        // 3.125 BTC * $40,000 * 1e-4 / 2 = $6.25
        {
          avgHeight: 400,
          timestamp: DAY_2 + 600,
          avgRewards: 312500000,
          USD: 40000,
        },
      ],
      // newest first, as mempool.space returns them
      [
        [DAY_1 + 3600, 200, DIFFICULTY * 2, 2],
        [DAY_1 - 86400, 0, DIFFICULTY, 1],
      ]
    );

    const result = await fetchHashprice();

    expect(axios.get).toHaveBeenCalledWith(
      'https://mempool.space/api/v1/mining/blocks/rewards/1m'
    );
    expect(result.map((p) => p.time)).toEqual([DAY_1, DAY_2]);
    expect(result[0].hashprice).toBeCloseTo(10);
    expect(result[1].hashprice).toBeCloseTo(6.25);
  });

  it('returns null when mempool.space fails', async () => {
    const consoleErrorSpy = jest.spyOn(console, 'error').mockImplementation();
    axios.get.mockRejectedValue(new Error('Network Error'));

    expect(await fetchHashprice()).toBeNull();
    expect(consoleErrorSpy).toHaveBeenCalledWith(
      '[fetchHashprice] Failed to fetch:',
      'Network Error'
    );
    consoleErrorSpy.mockRestore();
  });
});
