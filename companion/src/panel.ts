import type { ApiGoal } from '@lean4game/shared/api'

import type { View } from './coordinator.ts'
import { available } from './language.ts'
import { plain, proofView, type Checked } from './play.ts'

export function inventory(checked: Checked, query: string) {
  const { data } = checked
  const lines = []
  for (const [kind, tiles] of [
    ['Tactics', data.tactics],
    ['Theorems', data.theorems],
    ['Definitions', data.definitions],
  ] as const) {
    const names = tiles
      .filter(
        tile =>
          available(tile, checked) &&
          tile.name.toLowerCase().includes(query.toLowerCase()),
      )
      .map(tile => tile.name)
    if (names.length) lines.push(`${kind}: ${names.join(', ')}`)
  }
  return lines.join('\n') || 'No available items match.'
}

/** A starting question for levels with no visible authored guidance. */
function fallbackGuide(goal: ApiGoal) {
  const equality = goal.hyps.find(h => h.names.length && h.type.includes(' = '))
  if (equality)
    return `Look at ${equality.names.join(' ')} : ${equality.type}. Where in the goal could you replace one side of this equality with the other?`
  if (goal.type.includes(' = '))
    return 'Compare both sides of the equality. Which parts are already the same, and which still need work?'
  if (goal.hyps.length)
    return 'Compare the goal with the hypotheses above it. Which one could help you prove the goal?'
  return 'Read the goal after ⊢. Open Inventory to see which tactics you can use for your first step.'
}

type Display = {
  columns?: number
  color?: boolean
  checking?: boolean
  next?: string
  compact?: boolean
}

export function render(game: string, view: View, display: Display = {}) {
  const { heading, context, body } = panels(game, view, display)
  return [heading, context, body].filter(Boolean).join('\n')
}

export function panels(game: string, view: View, display: Display = {}) {
  const { path, checked, error } = view
  const width = Math.min(64, Math.max(12, (display.columns ?? 44) - 1))
  // Color only trusted labels. Strip control sequences before styling any game text.
  const label = (text: string, code = '1;36') =>
    display.color ? `\x1b[${code}m${plain(text)}\x1b[0m` : plain(text)
  const heading: string[] = display.compact ? [] : [label(game), plain(path)]
  const context: string[] = []
  const body: string[] = []
  let lines = heading
  let target = ''
  const add = (...text: string[]) => lines.push(...text.map(plain))
  if (error) {
    lines.push(label('Check failed:', '1;31'))
    add(
      error,
      display.compact ? 'Save again or press r.' : 'Save again or type retry.',
    )
  } else if (!checked) lines.push(label('Checking…', '33'))
  else {
    const { data, result } = checked
    const { diagnostics, goals } = proofView(checked)
    const { world, level } = checked.file
    const name = data.title ? ` · ${data.title}` : ''
    lines.push(
      label(
        `${world.toUpperCase()} / ${String(level).padStart(2, '0')}${name}`,
        '36',
      ),
    )
    if (display.checking) lines.push(label('Checking… · previous result', '33'))
    else if (checked.unsaved)
      lines.push(
        label(
          result.completed ? 'Solved · save to finish' : 'Unsaved preview',
          '33',
        ),
      )
    else if (result.completed) lines.push(label('✓ Completed', '1;32'))
    else if (result.completedWithWarnings)
      lines.push(label('Warnings · not completed', '33'))
    lines = body
    const guide: string[] = []
    if (!result.completed && data.introduction?.trim())
      guide.push(data.introduction.trim())
    for (const { severity, message, position } of diagnostics) {
      const kind =
        severity === 1 ? 'Error' : severity === 2 ? 'Warning' : 'Note'
      const where = position
        ? ` · ${position.line + 1}:${position.character + 1}`
        : ''
      lines.push('', label(kind + where, severity === 1 ? '1;31' : '33'))
      add(message)
    }
    lines = context
    for (const [i, goal] of goals.entries()) {
      const number = goals.length > 1 ? ` ${i + 1}/${goals.length}` : ''
      lines.push('')
      if (!display.compact || number || goal.userName)
        lines.push(
          label(`Goal${number}${goal.userName ? ' · ' + goal.userName : ''}`),
        )
      for (const hyp of goal.hyps)
        add(
          `  ${hyp.names.join(' ')} : ${hyp.type}${hyp.value ? ' := ' + hyp.value : ''}`,
        )
      const goalLine = label(`⊢ ${goal.type}`, '1;33')
      if (i === 0) target = goalLine
      lines.push(goalLine)
      if (display.compact) {
        for (const hint of goal.hints)
          if (hint.text.trim())
            guide.push(number ? `Goal${number}: ${hint.text}` : hint.text)
        continue
      }
      if (goal.hints.length || goal.remaining) lines.push('')
      for (const hint of goal.hints)
        lines.push(`${label('Hint:', '1;35')} ${plain(hint.text)}`)
      if (goal.remaining)
        lines.push(
          label(
            checked.unsaved
              ? 'Save to reveal more hints'
              : `hint · ${goal.remaining} more available`,
            '2',
          ),
        )
    }
    lines = body
    if (
      !result.completed &&
      !guide.length &&
      goals[0] &&
      (display.compact || !goals.some(g => g.hints.length))
    )
      guide.push(fallbackGuide(goals[0]))
    if (guide.length) {
      lines.push(
        '',
        ...(display.compact ? [] : [label('┄'.repeat(width), '2')]),
        '',
        label('LEVEL GUIDE', '36'),
        '',
      )
      add(guide.join('\n\n'))
    }
    if (result.completed && !checked.unsaved && !display.checking) {
      if (data.conclusion) add('', data.conclusion)
      if (display.next && !display.compact)
        lines.push('', label(`next → ${display.next}`, '32'))
    }
  }
  return {
    heading: heading.join('\n'),
    context: context.join('\n'),
    target,
    body: display.compact ? body.join('\n').trimStart() : body.join('\n'),
  }
}
