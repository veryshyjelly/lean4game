import { parseArgs } from 'node:util'

import { checkFile, transcript } from './play.ts'
import { loadWorkspace, openWorkspace } from './workspace.ts'

const usage =
  'Usage: lean4game open OWNER/GAME [DIRECTORY] --server URL\n       lean4game check FILE.leangame'

async function main() {
  const { positionals, values } = parseArgs({
    allowPositionals: true,
    options: {
      server: { type: 'string' },
      help: { type: 'boolean', short: 'h' },
    },
  })
  if (values.help) return console.log(usage)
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
  for (const file of workspace.files) console.log(`  ${file.path}`)
}

main().catch(error => {
  console.error(error.message)
  process.exitCode = 2
})
