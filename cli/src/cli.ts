import { basename } from 'node:path'
import { parseArgs } from 'node:util'

import { gameId } from '@lean4game/shared/api'

import { requestCommand, requestFocus, resumeLevel } from './coordinator.ts'
import { lsp } from './lsp.ts'
import { checkFile, transcript } from './play.ts'
import { terminal } from './terminal.ts'
import {
  gameClient,
  materialize,
  serverUrl,
  socketPath,
  firstLevel,
  loadWorkspace,
  openWorkspace,
  libraryFolder,
} from './workspace.ts'

const usage =
  'Usage: lean4game ls --server URL\n       lean4game open SHORTNAME [DIRECTORY] --server URL\n       lean4game check FILE.leangame\n       lean4game tui [FILE.leangame]\n       lean4game send COMMAND\n       lean4game focus FILE.leangame\n       lean4game lsp [CLIENT_ROOT]'

async function main() {
  const { positionals, values } = parseArgs({
    allowPositionals: true,
    options: {
      server: { type: 'string' },
      library: { type: 'boolean' },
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
  if (positionals[0] === 'send' && positionals.length === 2 && !values.server) {
    await requestCommand(await loadWorkspace('.'), positionals[1])
    return
  }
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
  const [command, name, dir = '.'] = positionals
  if (command === 'ls' && positionals.length === 1 && values.server) {
    const games = await gameClient(serverUrl(values.server)).listGames()
    console.log(games.join('\n') || 'No games listed on this server.')
    return
  }
  if (command !== 'open' || !name || !values.server || positionals.length > 3)
    throw new Error(usage)
  const server = serverUrl(values.server)
  const game = gameId(name)
  const folder = values.library ? await libraryFolder(dir, game) : dir
  const workspace = await openWorkspace(folder, server, game)
  if (values.library) {
    const file = await resumeLevel(
      workspace,
      (await socketPath(workspace)) + '.last',
    )
    await materialize(workspace, file.path)
    console.log(`${basename(folder)}/${file.path}`)
    return
  }
  console.log(`${workspace.game} at ${workspace.server}`)
  console.log(
    `Start: ${firstLevel(workspace).path} · ${workspace.files.length} levels`,
  )
}

main().catch(error => {
  console.error(error.message)
  process.exitCode = 2
})
