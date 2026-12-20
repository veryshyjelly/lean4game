import { relative, resolve, isAbsolute } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

import { createMessageConnection } from 'vscode-jsonrpc/node'

import { dockCommand, dockKeys } from './commands.ts'
import { coordinator, type View } from './coordinator.ts'
import { completions, hover } from './language.ts'
import type { Checked } from './play.ts'
import { hasQuestion, question } from './question.ts'
import { symbolCompletions } from './symbols.ts'
import { resolveLevel, type Workspace } from './workspace.ts'

type Document = {
  uri: string
  path: string
  text: string
  version: number
  checked?: Checked
  previous?: Checked
}
type Identifier = { uri: string; version: number }

export function diagnostics({ proof, result }: Checked) {
  return result.steps.flatMap(step =>
    step.diagnostics.map(d => {
      const start = proof.sourcePosition(d.line, d.character) ?? {
        line: 0,
        character: 0,
      }
      return {
        source: 'Lean4Game',
        message: d.message,
        severity: d.severity,
        range: { start, end: start },
      }
    }),
  )
}

/** The editor and Docker may see the same workspace at different absolute paths. */
export async function lsp(workspace: Workspace, clientRoot = workspace.root) {
  const rpc = createMessageConnection(process.stdin, process.stdout)
  let canShow = false
  const docs = new Map<string, Document>()
  function report(doc: Document) {
    void rpc.sendNotification('textDocument/publishDiagnostics', {
      uri: doc.uri,
      version: doc.version,
      diagnostics: doc.checked ? diagnostics(doc.checked) : [],
    })
  }
  const service = coordinator(
    workspace,
    (view: View) => {
      for (const doc of docs.values()) {
        if (view.path !== doc.path || view.version !== doc.version) continue
        if (view.error)
          void rpc.sendNotification('window/logMessage', {
            type: 1,
            message: view.error,
          })
        if (view.checked?.text !== doc.text) continue
        doc.checked = view.checked
        report(doc)
      }
    },
    'editor',
    async path => {
      if (!canShow || !workspace.files.some(file => file.path === path))
        return false
      const uri = pathToFileURL(resolve(clientRoot, path)).href
      const response = await rpc
        .sendRequest<{ success: boolean }>('window/showDocument', {
          uri,
          takeFocus: true,
        })
        .catch(() => null)
      return !!response?.success
    },
  )
  try {
    await service.start()
  } catch (error) {
    await service.close()
    rpc.dispose()
    throw error
  }
  let closing: Promise<void> | undefined
  let pending = Promise.resolve()
  function enqueue(task: () => Promise<void>) {
    if (!closing)
      pending = pending.then(task).catch(error => console.error(error.message))
  }
  function shutdown() {
    return (closing ??= pending.then(() => service.close()))
  }
  async function exit() {
    if (!closing) process.exitCode = 1
    await shutdown()
    rpc.dispose()
    process.stdin.pause()
  }
  let snippets = false
  type Init = {
    capabilities?: {
      window?: { showDocument?: { support?: boolean } }
      textDocument?: {
        completion?: { completionItem?: { snippetSupport?: boolean } }
      }
    }
  }
  rpc.onRequest('initialize', ({ capabilities }: Init) => {
    canShow = !!capabilities?.window?.showDocument?.support
    snippets =
      !!capabilities?.textDocument?.completion?.completionItem?.snippetSupport
    return {
      capabilities: {
        codeActionProvider: { codeActionKinds: ['refactor.rewrite'] },
        executeCommandProvider: {
          commands: Object.keys(dockKeys).map(name => `lean4game.${name}`),
        },
        completionProvider: { triggerCharacters: ['\\'] },
        hoverProvider: true,
        textDocumentSync: { openClose: true, change: 1, save: true },
      },
    }
  })
  rpc.onRequest('workspace/executeCommand', async ({ command }: { command: string }) => {
    if (!command.startsWith('lean4game.')) throw new Error('Unknown command')
    await pending
    return service.command(dockCommand(command.slice('lean4game.'.length)))
  })
  rpc.onRequest(
    'textDocument/codeAction',
    async ({
      textDocument,
      context,
    }: {
      textDocument: { uri: string }
      context: { only?: string[] }
    }) => {
      const kind = 'refactor.rewrite'
      if (
        context.only &&
        !context.only.some(
          filter => kind === filter || kind.startsWith(filter + '.'),
        )
      )
        return []
      await pending
      const doc = docs.get(textDocument.uri)
      const checked = doc?.checked ?? doc?.previous
      if (!doc || !checked || hasQuestion(doc.text)) return []
      const start = { line: 0, character: 0 }
      const newText = question(checked.file, checked.data)
      return [
        {
          title: 'Insert level question',
          kind,
          edit: {
            documentChanges: [
              {
                textDocument: { uri: doc.uri, version: doc.version },
                edits: [{ range: { start, end: start }, newText }],
              },
            ],
          },
        },
      ]
    },
  )
  type At = {
    textDocument: { uri: string }
    position: { line: number; character: number }
  }
  type CompletionResult =
    | ReturnType<typeof completions>
    | NonNullable<ReturnType<typeof symbolCompletions>>
  rpc.onRequest<CompletionResult, unknown>(
    'textDocument/completion',
    async ({ textDocument, position }: At) => {
      await pending
      const doc = docs.get(textDocument.uri)
      if (!doc) return []
      const symbols = symbolCompletions(doc.text, position, snippets)
      if (symbols) return symbols
      const checked = doc.checked ?? doc.previous
      return checked
        ? completions(checked, doc.text, position.line, snippets, position.character)
        : []
    },
  )
  rpc.onRequest(
    'textDocument/hover',
    async ({ textDocument, position }: At) => {
      await pending
      const doc = docs.get(textDocument.uri)
      const checked = doc?.checked ?? doc?.previous
      if (!doc || !checked) return null
      const result = await hover(
        workspace,
        checked,
        doc.text,
        position.line,
        position.character,
      ).catch(() => null)
      return docs.get(doc.uri) === doc ? result : null
    },
  )
  rpc.onRequest('shutdown', async () => {
    await shutdown()
    return null
  })
  rpc.onNotification('exit', () => void exit())
  rpc.onClose(() => void exit())
  process.stdin.once('end', () => void exit())
  function update(doc: Document) {
    docs.set(doc.uri, doc)
    return service.edit({
      path: doc.path,
      buffer: { version: doc.version, text: doc.text },
    })
  }
  rpc.onNotification(
    'textDocument/didOpen',
    ({ textDocument: d }: { textDocument: Identifier & { text: string } }) =>
      enqueue(async () => {
        if (!d.uri.startsWith('file:')) return
        const path = relative(clientRoot, fileURLToPath(d.uri))
        if (isAbsolute(path) || path.startsWith('../')) return
        const file = await resolveLevel(
          workspace,
          resolve(workspace.root, path),
        )
        if (file)
          await update({
            uri: d.uri,
            path: file.path,
            version: d.version,
            text: d.text,
          })
      }),
  )
  rpc.onNotification(
    'textDocument/didChange',
    ({
      textDocument: d,
      contentChanges,
    }: {
      textDocument: Identifier
      contentChanges: { text: string }[]
    }) =>
      enqueue(async () => {
        const doc = docs.get(d.uri)
        const change = contentChanges.at(-1)
        if (!doc || d.version <= doc.version || !change) return
        const next = { ...doc, text: change.text, version: d.version }
        if (doc.checked) {
          next.previous = doc.checked
          next.checked = undefined
          report(next)
        }
        await update(next)
      }),
  )
  rpc.onNotification(
    'textDocument/didSave',
    ({ textDocument }: { textDocument: Identifier }) =>
      enqueue(async () => {
        const doc = docs.get(textDocument.uri)
        if (doc) await service.edit({ path: doc.path, save: true })
      }),
  )
  rpc.onNotification(
    'textDocument/didClose',
    ({ textDocument }: { textDocument: Identifier }) =>
      enqueue(async () => {
        const doc = docs.get(textDocument.uri)
        if (!doc) return
        docs.delete(doc.uri)
        report({ ...doc, checked: undefined })
        await service.edit({ path: doc.path })
      }),
  )
  rpc.listen()
}
