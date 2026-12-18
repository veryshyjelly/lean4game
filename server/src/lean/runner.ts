import type { ApiProofCheckInput } from '@lean4game/shared/api'
import { runnerIndent } from '@lean4game/shared/proof'

/** Keep the generated Lean document and the RPC line offsets in sync. */
export function buildRunner(
  originalContent: string,
  gameName: string,
  { world, level, difficulty, inventory, tactics }: ApiProofCheckInput,
) {
  // each tactic is a step of the proof, it may span several lines, e.g.
  // `have h : P := by\n  simp`
  const steps = tactics
    .map(tactic => tactic.trimEnd().split(/\r?\n/))
    .filter(lines => lines.some(line => line.trim().length > 0))
  const tacticBlock = steps
    .flat()
    .map(line => runnerIndent + line)
    .join('\n')
  const inventoryFormatted =
    '[' + inventory.map(name => JSON.stringify(name)).join(', ') + ']'
  const header =
    'import GameServer\n' +
    `${originalContent}\n\n` +
    `Runner ${JSON.stringify(gameName)} ${JSON.stringify(world)} ${level} ` +
    `(difficulty := ${difficulty}) ` +
    `(inventory := ${inventoryFormatted}) ` +
    `:= by\n`
  const content = `${header}${tacticBlock}\n`
  // 0-based line of the first tactic
  const proofStartLine = header.split('\n').length - 1
  return { content, proofStartLine, stepLines: steps.map(lines => lines.length) }
}
