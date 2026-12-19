import type { GameProgress } from './progress.ts'

export type Edge = [string, string]
export type Level = { world: string; level: number }
export function parents(world: string, edges: string[][]) {
  return [
    ...new Set(
      edges.filter(([, target]) => target === world).map(([source]) => source),
    ),
  ]
}

export function levelAvailable(
  difficulty: number,
  completed: boolean,
  previous: boolean,
  dependencies: boolean,
) {
  return difficulty < 2 || completed || (previous && dependencies)
}

/** Build a stable topological view, keeping a join as one world with multiple parents. */
export function navigation<T extends Level>(
  files: T[],
  edges: Edge[],
  progress: GameProgress,
) {
  const groups = Map.groupBy(files, f => f.world)
  const done = (file: Level) =>
    !!progress.data[file.world]?.[file.level]?.completed
  const complete = (id: string) => groups.get(id)?.every(done) ?? false
  const dependencies = new Map(
    [...groups.keys()].map(id => [id, parents(id, edges)]),
  )
  const children = Map.groupBy(edges, ([source]) => source)
  const degree = new Map(
    [...dependencies].map(([id, from]) => [id, from.length]),
  )
  const order = [...groups.keys()].filter(id => !degree.get(id))
  for (const id of order) {
    for (const child of new Set(children.get(id)?.map(([, to]) => to))) {
      if (!degree.has(child)) continue
      const n = degree.get(child)! - 1
      degree.set(child, n)
      if (!n) order.push(child)
    }
  }
  // Invalid or incomplete graphs stay visible; never silently bypass missing prerequisites.
  for (const [id, n] of degree) if (n > 0) order.push(id)
  const available = (file: Level) =>
    levelAvailable(
      progress.difficulty,
      done(file),
      file.level === 1 || done({ ...file, level: file.level - 1 }),
      file.level !== 1 || !!dependencies.get(file.world)?.every(complete),
    )
  const worlds = order.map(id => {
    const levels = groups.get(id)!
    const from = dependencies.get(id)!
    const missing = from.filter(source => !complete(source))
    const solved = levels.filter(done).length
    const next = levels.find(f => !done(f) && available(f))
    return {
      id,
      levels,
      from,
      missing,
      solved,
      next,
      complete: solved === levels.length,
      locked: !levels.some(available),
    }
  })
  function successors(file: Level) {
    const world = worlds.find(w => w.id === file.world)
    if (!world) return []
    const following = world.levels.find(f => f.level === file.level + 1)
    if (following && available(following)) return [following]
    if (!world.complete)
      return world.next && world.next.level !== file.level ? [world.next] : []
    const remaining = worlds.filter(w => w.next && !w.missing.length)
    const branches = remaining.filter(w => w.from.includes(file.world))
    return (branches.length ? branches : remaining).map(w => w.next!)
  }
  return { worlds, done, available, successors }
}
