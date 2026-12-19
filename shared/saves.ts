import { parseProof } from '@lean4game/shared/proof'
import { z } from 'zod'

import {
  DEFAULT_DIFFICULTY,
  type GameProgress,
  type WorldProgress,
  type LevelProgress,
  type Progress,
} from './progress.ts'

/*
The schema of the progress of a game, to validate uploaded files. It is lenient where
older versions of the game wrote less: missing lists and flags get their defaults.
*/

const selectionSchema = z.object({
  selectionStartLineNumber: z.number(),
  selectionStartColumn: z.number(),
  positionLineNumber: z.number(),
  positionColumn: z.number(),
})

/** The progress of a level, older versions stored `code` instead of `proof` */
const levelProgressSchema = z
  .object({
    proof: z.array(z.string()).optional(),
    code: z.string().optional(),
    selections: z.array(selectionSchema).default([]),
    completed: z.boolean().default(false),
    help: z.array(z.number()).default([]),
  })
  .refine(level => level.proof !== undefined || level.code !== undefined, {
    message: 'Invalid input: expected array, received undefined',
    path: ['proof'],
  })
  .transform(({ proof, code, ...level }) => ({
    ...level,
    proof: proof ?? parseProof(code ?? '').steps,
  }))

/** `readIntro`, and the progress of the levels by their number */
const worldProgressSchema = z
  .object({ readIntro: z.boolean().default(false) })
  .catchall(levelProgressSchema)
  .superRefine((world, ctx) => {
    for (const key of Object.keys(world)) {
      if (key !== 'readIntro' && !/^\d+$/.test(key)) {
        ctx.addIssue({
          code: 'custom',
          path: [key],
          message: 'Expected a level number',
        })
      }
    }
  })
  .transform(world => world as WorldProgress)

export const gameProgressSchema = z.object({
  inventory: z.array(z.string()).default([]),
  difficulty: z.int().min(0).max(2).default(DEFAULT_DIFFICULTY),
  readIntro: z.boolean().default(false),
  data: z.record(z.string(), worldProgressSchema),
  typewriterMode: z.boolean().optional(),
}) satisfies z.ZodType<GameProgress>

/**
 * The progress in the JSON `text`, or a description of what is wrong with it, e.g.
 * `data.Addition.1.proof: Invalid input: expected array, received undefined`
 */
export function parseGameProgress(
  text: string,
): { progress: GameProgress } | { error: string } {
  let json: unknown
  try {
    json = JSON.parse(text)
  } catch (error) {
    return { error: (error as Error).message }
  }
  const result = gameProgressSchema.safeParse(json)
  if (result.success) return { progress: result.data }
  const issue = result.error.issues[0]
  const path = issue.path.join('.')
  return { error: path ? `${path}: ${issue.message}` : issue.message }
}

/*
The old client used the same storage key and format, apart from these things:

- It stored the progress under the game as written in the URL, e.g.
  `g/leanprover-community/NNG4`. Now game IDs are lowercase, so the progress is moved to
  the lowercase key. Entries of the same game in different spellings are merged.
- It stored the proof of a level as `code`, one step per line. Now it is the list of
  steps `proof`, see `parseProof`.
- Its older versions wrote less, e.g. levels without `help`, which it tolerated when
  reading. These fields get their defaults, the same as in an uploaded file.

A game which does not match the format stays as it is under its key, so that it is
not lost and does not stop the other games from being migrated.
*/

/** `a` with what `b` has in addition, e.g. levels only completed in `b` */
function mergeGameProgress(a: GameProgress, b: GameProgress): GameProgress {
  const data: GameProgress['data'] = { ...a.data }
  for (const [world, worldB] of Object.entries(b.data)) {
    const worldA = data[world] as WorldProgress | undefined
    if (!worldA) {
      data[world] = worldB
      continue
    }
    const merged: WorldProgress = {
      ...worldA,
      readIntro: worldA.readIntro || worldB.readIntro,
    }
    for (const [key, levelB] of Object.entries(worldB)) {
      if (key === 'readIntro') continue
      const level = Number(key)
      const levelA = merged[level] as LevelProgress | undefined
      if (!levelA || (!levelA.completed && (levelB as LevelProgress).completed))
        merged[level] = levelB as LevelProgress
    }
    data[world] = merged
  }
  return {
    ...b,
    ...a,
    inventory: [...new Set([...a.inventory, ...b.inventory])],
    readIntro: a.readIntro || b.readIntro,
    data,
  }
}

/** `progress` in the current format, see above, `undefined` if nothing changed */
export function migrateProgress(progress: Progress): Progress | undefined {
  const keys = Object.keys(progress.games)
  // the lowercase keys first, so that their settings, e.g. the difficulty, are kept
  keys.sort(
    (k1, k2) =>
      Number(k2 === k2.toLowerCase()) - Number(k1 === k1.toLowerCase()),
  )
  const games: Progress['games'] = {}
  const malformed = new Set<string>()
  for (const key of keys) {
    const id = key.toLowerCase()
    const game = gameProgressSchema.safeParse(progress.games[key])
    if (!game.success || malformed.has(id)) {
      if (!game.success) {
        malformed.add(key)
        console.warn(`Could not migrate the progress of ${key}`, game.error)
      }
      games[key] = progress.games[key]
      continue
    }
    games[id] =
      id in games ? mergeGameProgress(games[id], game.data) : game.data
  }
  const migrated = { ...progress, games }
  return JSON.stringify(migrated) === JSON.stringify(progress)
    ? undefined
    : migrated
}
