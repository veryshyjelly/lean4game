import { constants } from 'node:fs'
import { mkdir, open, readFile, rmdir } from 'node:fs/promises'
import { join } from 'node:path'

import type { GameSession } from '@lean4game/shared/client'
import {
  earnsCompletion,
  levelRewards,
  mergeInventory,
  type GameProgress,
} from '@lean4game/shared/progress'
import { parseGameProgress } from '@lean4game/shared/saves'

import { parseDocument } from './question.ts'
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

async function updateProgress(
  workspace: Workspace,
  change: (progress: GameProgress) => Promise<void>,
) {
  const { path } = await progressPath(workspace)
  // Serialize the read/merge/rename so simultaneous checks cannot lose another level.
  const lock = `${path}.lock`
  await mkdir(lock, { mode: 0o700 })
  try {
    const progress = await readProgress(workspace)
    await change(progress)
    await atomicWrite(path, JSON.stringify(progress, null, 2) + '\n')
    return progress
  } finally {
    await rmdir(lock)
  }
}

/** A player owns one server instance. A new focus or save invalidates older work. */
export function createPlayer(workspace: Workspace) {
  const client = gameClient(workspace.server)
  let session: GameSession | undefined
  let active: AbortController | undefined
  let pending: Promise<unknown> = Promise.resolve()
  let closed = false

  // An editor preview may become a save without another trip to Lean.
  let preview:
    | { key: string; result: Awaited<ReturnType<GameSession['check']>> }
    | undefined
  async function check(filename: string, signal: AbortSignal, buffer?: string) {
    signal.throwIfAborted()
    const { file, text: disk } = await readProof(workspace, filename)
    const text = buffer ?? disk
    if (Buffer.byteLength(text) > 102400)
      throw new Error('Oversized proof buffer')
    const { world, level } = file
    const proof = parseDocument(text)
    const snapshot = await readProgress(workspace)
    const { inventory, difficulty } = snapshot
    const data = await client.getLevel(workspace.game, world, level)
    signal.throwIfAborted()
    session ??= await client.openSession(workspace.game)
    signal.throwIfAborted()
    const key = JSON.stringify([filename, text, difficulty, inventory])
    const result =
      preview?.key === key
        ? preview.result
        : await session.check(
            { world, level, difficulty, inventory, tactics: proof.steps },
            signal,
          )
    signal.throwIfAborted()
    if (
      buffer !== undefined &&
      (await readProof(workspace, filename)).text !== text
    ) {
      preview = { key, result }
      return {
        file,
        proof,
        result,
        data,
        progress: snapshot,
        text,
        unsaved: true,
      }
    }
    preview = undefined
    const progress = await updateProgress(workspace, async progress => {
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
      signal.throwIfAborted()
    })
    return { file, proof, result, data, progress, text, unsaved: false }
  }

  function cancel() {
    active?.abort()
  }
  return {
    cancel,
    check(filename: string, buffer?: string) {
      if (closed) throw new Error('Player closed')
      cancel()
      active = new AbortController()
      const { signal } = active
      const task = pending.then(() => check(filename, signal, buffer))
      pending = task.catch(() => {})
      return task
    },
    async keepAlive() {
      await session?.keepAlive()
    },
    async close() {
      closed = true
      cancel()
      await pending
      await session?.close()
    },
  }
}

export async function checkFile(workspace: Workspace, filename: string) {
  const player = createPlayer(workspace)
  try {
    return await player.check(filename)
  } finally {
    await player.close()
  }
}

export type Checked = Awaited<ReturnType<typeof checkFile>>

function hintStep({ result }: Checked) {
  const { steps } = result
  const failed =
    steps.length > 1 && steps.at(-1)?.diagnostics.some(d => d.severity === 1)
  return steps.length - (failed ? 2 : 1)
}

export async function revealHint(workspace: Workspace, checked: Checked) {
  const { file, result, text } = checked
  const index = hintStep(checked)
  const hidden =
    result.steps[index]?.goals[0]?.hints.filter(hint => hint.hidden) ?? []
  checked.progress = await updateProgress(workspace, async progress => {
    const saved = progress.data[file.world]?.[file.level]
    if (
      !saved ||
      (await readProof(workspace, file.path)).text !== text ||
      JSON.stringify(saved.proof) !== JSON.stringify(checked.proof.steps)
    )
      throw new Error('Proof changed; retry before revealing hints')
    if (saved.help.filter(i => i === index).length >= hidden.length)
      throw new Error('No further hints for this step')
    saved.help.push(index)
  })
}

export function plain(text: string) {
  return text.replace(/[^\P{Cc}\n\t]/gu, '')
}

/** A failed tactic leaves the preceding goals and their hints in scope. */
export function proofView(checked: Checked) {
  const { file, proof, result, progress } = checked
  const diagnostics = result.steps.flatMap(step =>
    step.diagnostics.map(diagnostic => ({
      ...diagnostic,
      position: proof.sourcePosition(diagnostic.line, diagnostic.character),
    })),
  )
  const index = hintStep(checked)
  const help = progress.data[file.world]?.[file.level]?.help ?? []
  const revealed = help.filter(i => i === index).length
  const goals = (result.steps[index]?.goals ?? []).map((goal, i) => {
    let hidden = 0
    const hints = goal.hints.filter(
      hint => !hint.hidden || (i === 0 && ++hidden <= revealed),
    )
    return { ...goal, hints, remaining: Math.max(0, hidden - revealed) }
  })
  return { diagnostics, goals }
}

export function transcript(checked: Checked) {
  const { file, result } = checked
  const { diagnostics, goals } = proofView(checked)
  const lines = [`${file.world} · Level ${file.level}`]
  for (const { position: pos, message } of diagnostics) {
    const location = pos ? `:${pos.line + 1}:${pos.character + 1}` : ''
    lines.push(`${file.path}${location}: ${message}`)
  }
  for (const goal of goals) {
    for (const hyp of goal.hyps)
      lines.push(`${hyp.names.join(' ')} : ${hyp.type}`)
    lines.push(`⊢ ${goal.type}`)
    for (const hint of goal.hints) lines.push(`Hint: ${hint.text}`)
  }
  lines.push(
    result.completed
      ? 'Completed'
      : result.completedWithWarnings
        ? 'Warnings: not completed'
        : 'Incomplete',
  )
  // Game-authored strings are data, never terminal control sequences.
  return plain(lines.join('\n'))
}
