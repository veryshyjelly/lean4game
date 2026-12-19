import { parseArgs } from 'node:util'

import { requestFocus } from './coordinator.ts'
import { lsp } from './lsp.ts'
import { checkFile, transcript } from './play.ts'
import { terminal } from './terminal.ts'
import { firstLevel, loadWorkspace, openWorkspace } from './workspace.ts'

const usage =
  'Usage: lean4game open OWNER/GAME [DIRECTORY] --server URL\n       lean4game check FILE.leangame\n       lean4game tui [FILE.leangame]\n       lean4game focus FILE.leangame\n       lean4game lsp [CLIENT_ROOT]'

async function main() {
  const { positionals, values } = parseArgs({
    allowPositionals: true,
    options: {
      server: { type: 'string' },
      help: { type: 'boolean', short: 'h' },
    },
  })
  if (
    positionals[0] === 'lsp' &&
    positionals.length <= 2 &&
    !values.server &&
    !values.help
  )
    return lsp(await loadWorkspace('.'), positionals[1])
  if (values.help) return console.log(usage)
  if (positionals[0] === 'tui' && positionals.length <= 2 && !values.server)
    return terminal(await loadWorkspace('.'), positionals[1])
  if (
    positionals[0] === 'focus' &&
    positionals.length === 2 &&
    !values.server
  ) {
    console.log(await requestFocus(await loadWorkspace('.'), positionals[1]))
    return
  }
  if (
    positionals[0] === 'check' &&
    positionals.length === 2 &&
    !values.server
  ) {
    const checked = await checkFile(await loadWorkspace('.'), positionals[1])
    console.log(transcript(checked))
    if (!checked.result.completed) process.exitCode = 1
    return
  }
  const [command, game, dir = '.'] = positionals
  if (command !== 'open' || !game || !values.server || positionals.length > 3)
    throw new Error(usage)
  const workspace = await openWorkspace(dir, values.server, game)
  console.log(`${workspace.game} at ${workspace.server}`)
  console.log(
    `Start: ${firstLevel(workspace).path} · ${workspace.files.length} levels`,
  )
}

main().catch(error => {
  console.error(error.message)
  process.exitCode = 2
})
