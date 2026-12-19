import type { ApiProofCheckInput } from './api.ts'

function strings(value: unknown): value is string[] {
  return Array.isArray(value) && value.every(item => typeof item === 'string')
}

/** Validate the wire format, not the proof. Lean enforces the game rules. */
export function isProofCheckInput(value: unknown): value is ApiProofCheckInput {
  if (!value || typeof value !== 'object') return false
  const { world, level, difficulty, inventory, tactics, hovers } =
    value as Partial<ApiProofCheckInput>
  return (
    typeof world === 'string' &&
    world.trim().length > 0 &&
    !/[\p{Cc}\\/"]/u.test(world) &&
    typeof level === 'number' &&
    Number.isSafeInteger(level) &&
    level > 0 &&
    (difficulty === 0 || difficulty === 1 || difficulty === 2) &&
    strings(inventory) &&
    inventory.every(name => !/\p{Cc}/u.test(name)) &&
    strings(tactics) &&
    (hovers === undefined || typeof hovers === 'boolean')
  )
}
