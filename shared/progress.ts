import type { ApiLevelData, ApiProofCheckResult } from './api.ts'

export interface Selection {
  selectionStartLineNumber: number
  selectionStartColumn: number
  positionLineNumber: number
  positionColumn: number
}
export interface LevelProgress {
  /**
   * The steps of the proof. A step may span several lines, e.g. `have h : P := by\n  simp`.
   * Older versions stored the proof as `code`, one step per line, see `parseProof`.
   */
  proof: string[]
  selections: Selection[]
  completed: boolean
  help: number[] // The proof step of each revealed hidden hint, see `helpAtom`
}

export interface WorldProgress {
  [level: number]: LevelProgress
  readIntro: boolean
}

export interface GameProgress {
  inventory: string[]
  difficulty: number
  readIntro: boolean
  data: { [world: string]: WorldProgress }
  typewriterMode?: boolean
}

/**
 * Currently we have three difficulties:
 *
 *   | lock tactics | lock levels |
 * --|--------------|-------------|
 * 0 |      no      |      no     |
 * 1 |     yes      |      no     |
 * 2 |     yes      |     yes     |
 */
export const DEFAULT_DIFFICULTY = 2

/** The progress made on all lean4-games */
export interface Progress {
  games: { [game: string]: GameProgress }
}

export function mergeInventory(inventory: string[], additions: string[]) {
  return [...new Set([...inventory, ...additions])]
}

/** Only these unlocked items can change how Lean checks this level. */
export function inventoryForCheck(level: ApiLevelData, inventory: string[]) {
  return [...level.tactics, ...level.theorems, ...level.definitions]
    .filter(
      tile =>
        tile.locked &&
        tile.name !== level.statementName &&
        inventory.includes(tile.name),
    )
    .map(tile => tile.name)
}

/** Reopening a solved level also grants any missing rewards from older saves. */
export function levelRewards(level: ApiLevelData) {
  return [
    ...[...level.tactics, ...level.theorems, ...level.definitions]
      .filter(tile => tile.new)
      .map(tile => tile.name),
    ...level.theorems
      .filter(tile => tile.name === level.statementName)
      .map(tile => tile.name),
  ]
}

export function earnsCompletion(
  result: ApiProofCheckResult | undefined,
  current: boolean,
) {
  return current && result?.completed === true
}
