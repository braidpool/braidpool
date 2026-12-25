import axios from 'axios';

const DAY = 86400;
const HASHES_PER_DIFFICULTY = 2 ** 32;

// Hashprice: expected USD earned per PH/s per day, averaged per UTC day.
// Expected blocks per hash is 1 / (difficulty * 2^32), so
// hashprice = block reward (subsidy + fees) * BTC price * 1e15 * 86400 / (difficulty * 2^32)
export async function fetchHashprice() {
  try {
    const [rewardsRes, adjustmentsRes] = await Promise.all([
      axios.get(`${process.env.MEMPOOL_URL}/api/v1/mining/blocks/rewards/1m`),
      axios.get(
        `${process.env.MEMPOOL_URL}/api/v1/mining/difficulty-adjustments/3m`
      ),
    ]);

    // Each adjustment is [time, height, difficulty, change]
    const adjustments = [...adjustmentsRes.data].sort((a, b) => a[1] - b[1]);

    const byDay = new Map();
    for (const { avgHeight, timestamp, avgRewards, USD } of rewardsRes.data) {
      const adjustment = adjustments.findLast(
        ([, height]) => height <= avgHeight
      );
      // USD is missing when the mempool instance has price indexing disabled
      if (!adjustment || !USD) continue;
      const difficulty = adjustment[2];
      const hashprice =
        ((avgRewards / 1e8) * USD * 1e15 * DAY) /
        (difficulty * HASHES_PER_DIFFICULTY);
      const day = timestamp - (timestamp % DAY);
      const total = byDay.get(day) ?? { sum: 0, count: 0 };
      total.sum += hashprice;
      total.count += 1;
      byDay.set(day, total);
    }

    return [...byDay].map(([time, { sum, count }]) => ({
      time,
      hashprice: sum / count,
    }));
  } catch (err) {
    console.error('[fetchHashprice] Failed to fetch:', err.message);
    return null;
  }
}
