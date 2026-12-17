import { createServer } from 'node:http'

const outcomes = {
  completed: 0,
  warnings: 0,
  incomplete: 0,
  superseded: 0,
  timeout: 0,
  error: 0,
}
const bounds = [0.1, 0.5, 1, 2, 5, 10, 30, 60, 120]
const buckets = bounds.map(() => 0)
let active = 0
let count = 0
let seconds = 0

// Includes time waiting for Lean. No request data is retained or used as labels.
export function beginCheck() {
  active++
  const start = performance.now()
  return (outcome: keyof typeof outcomes) => {
    active--
    outcomes[outcome]++
    const elapsed = (performance.now() - start) / 1000
    seconds += elapsed
    count++
    bounds.forEach((limit, i) => {
      if (elapsed <= limit) buckets[i]++
    })
  }
}

export function listenForMetrics() {
  const duration = 'lean4game_check_duration_seconds'
  createServer((req, res) => {
    if (req.method !== 'GET' || req.url !== '/metrics') {
      res.writeHead(404).end()
      return
    }
    res.writeHead(200, {
      'Content-Type': 'text/plain; version=0.0.4; charset=utf-8',
    })
    res.end(
      [
        '# TYPE lean4game_checks_active gauge',
        `lean4game_checks_active ${active}`,
        '# TYPE lean4game_checks_total counter',
        ...Object.entries(outcomes).map(
          ([result, value]) =>
            `lean4game_checks_total{result="${result}"} ${value}`,
        ),
        `# TYPE ${duration} histogram`,
        ...bounds.map(
          (limit, i) => `${duration}_bucket{le="${limit}"} ${buckets[i]}`,
        ),
        `${duration}_bucket{le="+Inf"} ${count}`,
        `${duration}_sum ${seconds}`,
        `${duration}_count ${count}`,
        '',
      ].join('\n'),
    )
  }).listen(9091, '0.0.0.0')
}
