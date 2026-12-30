import { render, screen } from '@testing-library/react';
import AnimatedStatCard from '../AnimatedStatCard';
import '@testing-library/jest-dom';

describe('<AnimatedStatCard />', () => {
  it('renders without crashing', () => {
    render(<AnimatedStatCard title="Blocks Found" value="10" />);
    const title = screen.getByText(/Blocks Found/i);
    const value = screen.getByText(/10/);
    expect(title).toBeInTheDocument();
    expect(value).toBeInTheDocument();
  });

  it('renders correct title and value', () => {
    render(<AnimatedStatCard title="Hashrate" value="215.32 TH/s" />);
    expect(screen.getByText('Hashrate')).toBeInTheDocument();
    expect(screen.getByText('215.32 TH/s')).toBeInTheDocument();
  });

  it('displays zero and its unit without changing the value', () => {
    render(<AnimatedStatCard title="Hashrate" value="0.00 EH/s" unit="EH/s" />);

    expect(
      screen.getByRole('heading', { name: '0.00 EH/s' })
    ).toHaveTextContent('0.00 EH/s');
    expect(screen.getByText('EH/s')).toHaveClass('text-gray-400');
  });

  it('renders with empty title and value safely', () => {
    const { container } = render(<AnimatedStatCard title="" value="" />);
    expect(container.querySelector('.rounded-xl')).toBeInTheDocument();
    expect(container.querySelector('p')?.textContent).toBe('');
    expect(container.querySelector('h3')?.textContent).toBe('');
  });

  it('handles null or undefined props gracefully in case data is still loading', () => {
    const { container } = render(
      <AnimatedStatCard title={null as any} value={undefined as any} />
    );
    expect(container.querySelector('.rounded-xl')).toBeInTheDocument();
  });

  it('renders long strings correctly', () => {
    const longTitle = 'Total Transaction Volume in the Last 24 Hours';
    const longValue = '1,234,567,890.123456789 BTC';
    render(<AnimatedStatCard title={longTitle} value={longValue} />);
    expect(screen.getByText(longTitle)).toBeInTheDocument();
    expect(screen.getByText(longValue)).toBeInTheDocument();
  });

  it('has correct Tailwind classes applied', () => {
    const { container } = render(
      <AnimatedStatCard title="Ping" value="42ms" />
    );
    const rootDiv = container.firstChild as HTMLElement;
    expect(rootDiv.className).toMatch(/rounded-xl/);
    expect(rootDiv.className).toMatch(/p-5/);
    expect(rootDiv.className).toMatch(/overflow-hidden/);
    expect(rootDiv.className).toMatch(/border/);
    expect(rootDiv.className).toMatch(/border-gray-700/);
    expect(rootDiv.className).toMatch(/backdrop-blur-sm/);
    expect(rootDiv.className).toMatch(/shadow-lg/);
    expect(rootDiv.className).toMatch(/hover:shadow-2xl/);
    expect(rootDiv.className).toMatch(/transition-shadow/);
  });
});
