import type { navigation } from '@lean4game/shared/navigation'
import stringWidth from 'string-width'
import wrap from 'wrap-ansi'

import { plain } from './play.ts'

type World = ReturnType<typeof navigation>['worlds'][number]
type Point = { i: number; x: number; parents: Point[] }
type Hit = { i: number; left: number; right: number; y: number }

// Wire cells store up, right, down, left. A fork and a join must not share a
// horizontal bus: that would invent dependencies between unrelated worlds.
const wires = ' ╵╶└╷│┌├╴┘─┴┐┤┬┼'
function connect(upper: Point[], lower: Point[], width: number) {
  const edges = lower.flatMap(q => q.parents.map(p => ({ from: p.x, to: q.x })))
  const splits = upper.some(p => edges.filter(e => e.from === p.x).length > 1)
  const merges = lower.some(q => q.parents.length > 1)
  // Each edge has its own intermediate column between a fork and a join.
  // Never render an accidental crossing as a junction.
  const ports = edges.map(e => ({
    ...e,
    via: edges.some(other => other !== e && other.to === e.to)
      ? Math.round((e.from + e.to) / 2)
      : e.to,
  }))
  function track(links: { from: number; to: number }[], reverse = false) {
    const cells = Array<number>(width).fill(0)
    const groups = Map.groupBy(links, e => (reverse ? e.to : e.from))
    for (const [x, group] of groups) {
      const targets = group.map(e => (reverse ? e.from : e.to))
      const lo = Math.min(x, ...targets),
        hi = Math.max(x, ...targets)
      if (cells.slice(lo, hi + 1).some(Boolean)) return
      cells[x] |= reverse ? 4 : 1
      for (const dest of targets) cells[dest] |= reverse ? 1 : 4
      for (let j = lo; j < hi; j++) {
        cells[j] |= 2
        cells[j + 1] |= 8
      }
    }
    return cells
      .map(c => wires[c])
      .join('')
      .trimEnd()
  }
  if (!splits || !merges) {
    const row = track(edges, merges)
    if (row !== undefined) return [row]
  }
  const out = track(ports.map(e => ({ from: e.from, to: e.via })))
  const into = track(
    ports.map(e => ({ from: e.via, to: e.to })),
    true,
  )
  if (out !== undefined && into !== undefined) return [out, into]
}

/** Long edges get their own pass-through columns. Keep topological IDs for
 * hit testing, even when a layer is reordered to reduce crossings. */
function layout(worlds: World[], width: number, compact: boolean) {
  const ranks: number[] = []
  const ids = new Map(worlds.map((w, i) => [w.id, i]))
  const layers: Point[][] = []
  const nodes: Point[] = []
  let tracks = 0
  for (const [i, w] of worlds.entries()) {
    const from = w.from.map(id => ids.get(id) ?? -1)
    if (from.some(j => j < 0 || j >= i)) return
    const rank = from.length ? 1 + Math.max(...from.map(j => ranks[j])) : 0
    ranks.push(rank)
    const parents = from.map(j => {
      let source = nodes[j]
      if (ranks[j] + 1 < rank) {
        const x = 1 + tracks++ * 2
        for (let r = ranks[j] + 1; r < rank; r++) {
          source = { i: -1, x, parents: [source] }
          layers[r].push(source)
        }
      }
      return source
    })
    const node = { i, x: 0, parents }
    nodes.push(node)
    ;(layers[rank] ??= []).push(node)
  }
  const margin = tracks * 2
  for (const layer of layers) {
    const real = layer.filter(p => p.i >= 0)
    const center = (p: Point) =>
      p.parents.reduce((n, a) => n + a.x, 0) / (p.parents.length || 1)
    real.sort((a, b) => center(a) - center(b))
    const free = width - margin * 2
    const sizes = real.map(({ i }) =>
      Math.max(
        stringWidth(worlds[i].id) + (compact ? 0 : 4),
        `${worlds[i].solved}/${worlds[i].levels.length}`.length +
          (compact ? 4 : 0),
      ),
    )
    const gap = (free - sizes.reduce((a, b) => a + b, 0)) / real.length
    if (gap < 1) return
    const stride = free / real.length
    const even = Math.max(...sizes) + 1 <= stride
    let left = margin
    for (const [j, p] of real.entries()) {
      const slot = even ? stride : sizes[j] + gap
      p.x = Math.floor(left + slot / 2)
      left += slot
    }
    layer.sort((a, b) => a.x - b.x)
  }
  return layers
}

export function worldMap(
  worlds: World[],
  active: string,
  selection: number,
  width: number,
  paint: (s: string, code: string) => string,
) {
  const lines: string[] = [],
    hits: Hit[] = []
  const marker = (i: number) => {
    const w = worlds[i]
    const icon = w.complete ? '✓' : w.locked ? '○' : w.id === active ? '◉' : '◇'
    return `${selection === i ? '›' : ' '} ${icon}`
  }
  const name = (i: number) => `${marker(i)} ${plain(worlds[i].id)}`
  const style = (i: number) =>
    i === selection
      ? '1;94;48;5;236'
      : worlds[i].complete
        ? '32'
        : worlds[i].locked
          ? '2'
          : '94'
  const score = (i: number) => `${worlds[i].solved}/${worlds[i].levels.length}`
  function diagram(subset: World[], indices: number[]) {
    if (subset.length > 100) return false
    const wide = layout(subset, width, false)
    const layers = wide ?? layout(subset, width, true)
    const labels = wide
      ? [name, score]
      : [
          (i: number) => plain(worlds[i].id),
          (i: number) => `${marker(i)} ${score(i)}`,
        ]
    if (!layers) return false
    for (const [r, layer] of layers.entries()) {
      if (r) {
        const rows = connect(layers[r - 1], layer, width)
        if (!rows) return false
        lines.push(...rows.map(s => paint(s, '2')))
      }
      for (const label of labels) {
        let line = '',
          cursor = 0
        for (const point of layer) {
          const x = point.x,
            i = indices[point.i] ?? -1
          const text = i < 0 ? '│' : label(i)
          const size = stringWidth(text)
          const left = x - Math.floor(size / 2)
          if (left < cursor || left + size > width) return false
          line +=
            ' '.repeat(left - cursor) + paint(text, i < 0 ? '2' : style(i))
          cursor = left + size
          if (i >= 0) hits.push({ i, left, right: cursor, y: lines.length })
        }
        lines.push(line)
      }
    }
    return true
  }
  const all = worlds.map((_, i) => i)
  const full = diagram(worlds, all)
  if (!full) {
    // A dense or very narrow graph is safer to explore one hop at a time
    // than to draw ambiguous crossings. Keep every world reachable below.
    lines.length = hits.length = 0
    const focus = worlds[selection]
    const group = (title: string, indices: number[]) => {
      if (!indices.length) return
      lines.push(...wrap(paint(title, '36'), width, { hard: true }).split('\n'))
      for (const i of indices) {
        for (const text of wrap(`${name(i)}  ${score(i)}`, width, {
          hard: true,
          trim: false,
        }).split('\n')) {
          hits.push({ i, left: 0, right: width, y: lines.length })
          lines.push(paint(text, style(i)))
        }
      }
      lines.push('')
    }
    const parents = all.filter(i => focus.from.includes(worlds[i].id))
    const children = all.filter(i => worlds[i].from.includes(focus.id))
    const local = [...parents, selection, ...children]
    const neighborhood = local.map(i => ({
      ...worlds[i],
      from:
        i === selection ? focus.from : children.includes(i) ? [focus.id] : [],
    }))
    if (local.length > 1 && diagram(neighborhood, local)) lines.push('')
    else {
      lines.length = hits.length = 0
      group('↑ Requires', parents)
      group('Selected', [selection])
      group('↓ Leads to', children)
    }
    const shown = new Set(hits.map(h => h.i))
    group(
      'Other worlds',
      all.filter(i => !shown.has(i)),
    )
  }
  const current = hits.find(h => h.i === selection)!
  const names = full
    ? Array.from(Map.groupBy(hits, h => h.i).values(), group => group[0])
    : []
  function move(key: string) {
    const delta = key === 'up' || key === 'left' ? -1 : 1
    if (!full)
      return Math.max(0, Math.min(worlds.length - 1, selection + delta))
    const center = (h: Hit) => Math.floor((h.left + h.right) / 2)
    const horizontal = key === 'left' || key === 'right'
    const candidates = names.filter(h => {
      return horizontal
        ? h.y === current.y && (center(h) - center(current)) * delta > 0
        : (h.y - current.y) * delta > 0
    })
    const distance = (h: Hit) =>
      Math.abs(h.y - current.y) * width + Math.abs(center(h) - center(current))
    return (
      candidates.sort((a, b) => distance(a) - distance(b))[0]?.i ?? selection
    )
  }
  return {
    lines,
    full,
    move,
    selectedLine: current.y,
    hit: (x: number, y: number) =>
      hits.find(h => h.y === y && x >= h.left && x < h.right)?.i,
  }
}
