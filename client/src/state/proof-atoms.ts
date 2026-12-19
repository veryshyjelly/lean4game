import type { ApiProofCheckResult, ApiProofStep } from '@lean4game/shared/api'
import type { GameSession } from '@lean4game/shared/client'
import { atom } from 'jotai'
import { atomEffect } from 'jotai-effect'
import { atomWithQuery } from 'jotai-tanstack-query'

import { inventoryAtom } from '../Inventory/inventory-atoms'
import { games, retryUnlessClientError } from '../utils/fetch'
import { gameIdAtom, levelIdAtom, worldIdAtom } from './location-atoms'
import {
  completedAtom,
  difficultyAtom,
  levelProgressAtom,
} from './progress-atoms'
import { levelInfoAtom } from './query-atoms'

/**
 * The steps of the proof of the current level as stored in local storage, which are sent
 * to the server. A step may span several lines, e.g. `have h : P := by\n  simp`.
 */
export const proofAtom = atom(
  get => get(levelProgressAtom)?.proof ?? [],
  (get, set, proof: string[]) => {
    const levelProgress = get(levelProgressAtom)
    if (levelProgress == null) return
    set(levelProgressAtom, { ...levelProgress, proof })
  },
)

/** Keep track of all opened Lean instances to close them when
 * the page is closed
 */
const startedInstances = new Set<GameSession>()

// stop Lean instance when the page is closed
window.addEventListener('pagehide', () => {
  for (const { id } of startedInstances) {
    navigator.sendBeacon(`/api/lean/instances/${id}/stop`)
  }
  startedInstances.clear()
})

/**
 * The Lean instance of the current game on the server. It is started once per game and
 * kept alive by `useLeanKeepalive`. The session handles expired instances.
 */
export const leanInstanceAtom = atomWithQuery<GameSession>(get => {
  const gameId = get(gameIdAtom)
  return {
    queryKey: ['leanInstance', gameId],
    queryFn: async () => {
      const instance = await games.openSession(gameId!)
      startedInstances.add(instance)
      return instance
    },
    enabled: gameId !== undefined,
    staleTime: Infinity,
    gcTime: Infinity,
    retry: retryUnlessClientError,
  }
})

/**
 * The part of the inventory which can change the result of a check in this level. Other
 * items, like the ones unlocked by completing this level, must not cause a new check.
 */
const inventoryForCheckAtom = atom(get => {
  const inventory = get(inventoryAtom) ?? []
  const level = get(levelInfoAtom).data
  if (!level) return []
  return [...level.tactics, ...level.theorems, ...level.definitions]
    .filter(
      tile =>
        tile.locked &&
        tile.name !== level.statementName &&
        inventory.includes(tile.name),
    )
    .map(tile => tile.name)
})

/** The result of checking the current proof on the server */
export const proofCheckAtom = atomWithQuery<ApiProofCheckResult>(get => {
  const session = get(leanInstanceAtom).data
  const instanceId = session?.key
  const world = get(worldIdAtom)
  const level = get(levelIdAtom)
  const tactics = get(proofAtom)
  const inventory = get(inventoryAtom) ?? []
  const inventoryForCheck = get(inventoryForCheckAtom)
  const difficulty = get(difficultyAtom)
  return {
    queryKey: [
      'proofCheck',
      instanceId,
      world,
      level,
      tactics,
      inventoryForCheck,
      difficulty,
    ],
    queryFn: ({ signal }) =>
      session!.check(
        {
          world: world!,
          level: level!,
          difficulty,
          inventory,
          tactics,
          hovers: true,
        },
        signal,
      ),
    enabled:
      instanceId !== undefined && world !== undefined && level !== undefined,
    // keep showing the previous proof of this level while the new one is checked,
    // but not the proof of another level
    placeholderData: (previousData, previousQuery) => {
      const [, prevInstance, prevWorld, prevLevel] =
        previousQuery?.queryKey ?? []
      return prevInstance === instanceId &&
        prevWorld === world &&
        prevLevel === level
        ? previousData
        : undefined
    },
    staleTime: Infinity,
    retry: false,
  }
})

/**
 * The step has an error. The server leaves out the "unsolved goals" of the whole proof,
 * but keeps others, e.g. of an empty `have : 0 = 1 := by`.
 */
export function hasError(step: ApiProofStep | undefined) {
  return step?.diagnostics.some(d => d.severity === 1) ?? false
}

/** The proof of the steps after the initial state, from the server's tactic texts */
export function proofOfSteps(steps: ApiProofStep[]) {
  return steps.slice(1).map(step => step.tactic)
}

/** Sets the proof, returns whether it changed, i.e. whether it is checked again */
export const setProofAtom = atom(null, (get, set, proof: string[]) => {
  const changed = JSON.stringify(proof) !== JSON.stringify(get(proofAtom))
  set(proofAtom, proof)
  return changed
})

/** The result of the proof check, only changes when a new result arrives */
export const proofResultAtom = atom(get => get(proofCheckAtom).data)

/** Marks the level as completed when a result says so */
export const levelCompletedEffect = atomEffect((get, set) => {
  const { data, isPlaceholderData } = get(proofCheckAtom)
  if (!isPlaceholderData && data?.completed && !get.peek(completedAtom))
    set(completedAtom, true)
})
