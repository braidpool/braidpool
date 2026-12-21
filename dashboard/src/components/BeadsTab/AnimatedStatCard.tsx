import { useRef } from 'react';
import { AnimatedStatCardProps } from './lib/Types';

export default function AnimatedStatCard({
  title,
  value,
  unit,
}: AnimatedStatCardProps) {
  const cardRef = useRef(null);
  const hasUnit = unit && value?.endsWith(unit);
  return (
    <div
      ref={cardRef}
      className={`rounded-xl p-5 overflow-hidden  border border-gray-700  backdrop-blur-sm shadow-lg hover:shadow-2xl transition-shadow`}
    >
      <div className="flex justify-between items-start">
        <div>
          <p className="text-gray-400 text-sm">{title}</p>
          <h3 className="text-white text-sm font-bold mt-1">
            {hasUnit ? value.slice(0, -unit.length) : value}
            {hasUnit && (
              <span className="text-gray-400 text-sm font-medium">{unit}</span>
            )}
          </h3>
        </div>
      </div>
    </div>
  );
}
