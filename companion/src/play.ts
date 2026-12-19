import { constants } from 'node:fs'
import { mkdir, open, readFile, rmdir } from 'node:fs/promises'
import { join } from 'node:path'

import type { ApiProofCheckResult } from '@lean4game/shared/api'
import {
  earnsCompletion,
  levelRewards,
  mergeInventory,
  type GameProgress,
} from '@lean4game/shared/progress'
import { parseProof } from '@lean4game/shared/proof'
import { parseGameProgress } from '@lean4game/shared/saves'

import {
  atomicWrite,
  gameClient,
  progressPath,
  resolveLevel,
  type Workspace,
} from './workspace.ts'

export async function readProgress(
  workspace: Workspace,
): Promise<GameProgress> {
  const { path, present } = await progressPath(workspace)
  const result = parseGameProgress(
    present ? await readFile(path, 'utf8') : '{"data":{}}',
  )
  if ('error' in result)
    throw new Error(`Invalid progress; not overwriting: ${result.error}`)
  return result.progress
}

async function readProof(workspace: Workspace, filename: string) {
  const file = await resolveLevel(workspace, filename)
  if (!file)
    throw new Error(
      'Unregistered proof. Use a generated .leangame file or run open to restore missing paths.',
    )
  const handle = await open(
    join(workspace.root, file.path),
    constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK,
  )
  try {
    const stat = await handle.stat()
    if (!stat.isFile() || stat.nlink !== 1 || stat.size > 102400)
      throw new Error('Unsafe or oversized proof file')
    return { file, text: await handle.readFile('utf8') }
  } finally {
    await handle.close()
  }
}

/** A one-shot invocation owns its Lean session. Never submit unrelated files. */
export async function checkFile(workspace: Workspace, filename: string) {
  const { file, text } = await readProof(workspace, filename)
  const { world, level } = file
  const proof = parseProof(text)
  const { inventory, difficulty } = await readProgress(workspace)
  const client = gameClient(workspace.server)
  const data = await client.getLevel(workspace.game, world, level)
  const session = await client.openSession(workspace.game)
  let result: ApiProofCheckResult
  try {
    result = await session.check({
      world,
      level,
      difficulty,
      inventory,
      tactics: proof.steps,
    })
  } finally {
    await session.close()
  }

  const { path } = await progressPath(workspace)
  // Serialize the read/merge/rename so simultaneous checks cannot lose another level.
  const lock = `${path}.lock`
  await mkdir(lock, { mode: 0o700 })
  try {
    const progress = await readProgress(workspace)
    if (
      (await readProof(workspace, filename)).text !== text ||
      progress.difficulty !== difficulty
    )
      throw new Error('Proof or difficulty changed during check; check again')
    const prior = Object.hasOwn(progress.data, world)
      ? progress.data[world]
      : { readIntro: false }
    const old = prior[level]
    const completed = old?.completed || earnsCompletion(result, true)
    const next = {
      ...prior,
      [level]: {
        proof: proof.steps,
        completed,
        help: old?.help ?? [],
        selections: old?.selections ?? [],
      },
    }
    progress.data = { ...progress.data, [world]: next }
    if (completed)
      progress.inventory = mergeInventory(
        progress.inventory,
        levelRewards(data),
      )
    await atomicWrite(path, JSON.stringify(progress, null, 2) + '\n')
  } finally {
    await rmdir(lock)
  }
  return { file, proof, result }
}

export function transcript({
  file,
  proof,
  result,
}: Awaited<ReturnType<typeof checkFile>>) {
  const lines = [`${file.world} · Level ${file.level}`]
  for (const step of result.steps)
    for (const diagnostic of step.diagnostics) {
      const pos = proof.sourcePosition(diagnostic.line, diagnostic.character)
      const location = pos ? `:${pos.line + 1}:${pos.character + 1}` : ''
      lines.push(`${file.path}${location}: ${diagnostic.message}`)
    }
  for (const goal of result.steps.at(-1)?.goals ?? []) {
    for (const hyp of goal.hyps)
      lines.push(`${hyp.names.join(' ')} : ${hyp.type}`)
    lines.push(`⊢ ${goal.type}`)
    for (const hint of goal.hints)
      if (!hint.hidden) lines.push(`Hint: ${hint.text}`)
  }
  lines.push(
    result.completed
      ? 'Completed'
      : result.completedWithWarnings
        ? 'Warnings: not completed'
        : 'Incomplete',
  )
  // Game-authored strings are data, never terminal control sequences.
  return lines.join('\n').replace(/[^\P{Cc}\n\t]/gu, '')
}
