import type {
  ApiDoc,
  ApiGameData,
  ApiGameInfo,
  ApiInventoryOverview,
  ApiLevelData,
  ApiProofCheckInput,
  ApiProofCheckResult,
} from './api.ts'

export class HttpError extends Error {
  readonly status: number
  constructor(url: string, response: Pick<Response, 'status' | 'statusText'>) {
    super(`${url}: ${response.status} ${response.statusText}`)
    this.status = response.status
  }
}

function segment(value: string) {
  if (!value || value === '.' || value === '..')
    throw new Error('Invalid path segment')
  return encodeURIComponent(value)
}

/** Accept both the browser's progress key and an owner/repository pair. */
function gamePath(game: string) {
  const parts = game.split('/')
  if (parts.length === 3 && parts[0] === 'g') parts.shift()
  if (parts.length !== 2) throw new Error('Expected owner/repository')
  return parts.map(segment).join('/')
}

export function createGameClient(
  baseUrl = '',
  transport: typeof fetch = fetch,
) {
  const api = `${baseUrl.replace(/\/+$/, '')}/api`
  async function request<T>(path: string, init?: RequestInit): Promise<T> {
    const url = `${api}/${path}`
    const response = await transport(url, init)
    if (!response.ok) throw new HttpError(url, response)
    if (response.status === 204) return undefined as T
    return response.json() as Promise<T>
  }

  return {
    openSession: (game: string) => openSession(gamePath(game), request),
    listGames: () => request<ApiGameInfo[]>('games'),
    getGame: (game: string) =>
      request<ApiGameData>(`data/${gamePath(game)}/game`),
    getLevel: (game: string, world: string, level: number) =>
      request<ApiLevelData>(
        `data/${gamePath(game)}/level/${segment(world)}/${level}`,
      ),
    getInventory: (game: string) =>
      request<ApiInventoryOverview>(`data/${gamePath(game)}/inventory`),
    getDoc: (
      game: string,
      kind: 'tactic' | 'theorem' | 'definition',
      name: string,
    ) => request<ApiDoc>(`data/${gamePath(game)}/doc/${kind}/${segment(name)}`),
    getTranslations: (game: string, language: string) =>
      request<Record<string, string>>(
        `i18n/${gamePath(game)}/${segment(language)}`,
      ),
  }
}

type RequestJson = <T>(path: string, init?: RequestInit) => Promise<T>

export type GameSession = Awaited<ReturnType<typeof openSession>>

async function openSession(game: string, request: RequestJson) {
  const start = async () =>
    (await request<{ id: string }>(`lean/start/${game}`, { method: 'POST' })).id
  const path = (id: string) => `lean/instances/${segment(id)}`
  const initialId = await start()
  let id = initialId
  let revision = 0
  let restarting: Promise<void> | undefined
  let closing: Promise<void> | undefined

  // A check and a keepalive can both discover the same expired instance.
  async function replace(expired: string) {
    if (expired !== id) return
    restarting ??= start()
      .then(next => {
        id = next
      })
      .finally(() => {
        restarting = undefined
      })
    await restarting
  }

  async function run<T>(
    send: (id: string) => Promise<T>,
    current: () => boolean,
  ) {
    function ensureCurrent() {
      if (closing || !current())
        throw new HttpError('Lean session', {
          status: 409,
          statusText: 'Superseded',
        })
    }
    ensureCurrent()
    if (restarting) await restarting
    for (let attempt = 0; ; attempt++) {
      ensureCurrent()
      const active = id
      try {
        const result = await send(active)
        ensureCurrent()
        return result
      } catch (error) {
        ensureCurrent()
        if (attempt || !(error instanceof HttpError) || error.status !== 404)
          throw error
        await replace(active)
      }
    }
  }

  async function stop() {
    await restarting
    try {
      await request(`${path(id)}/stop`, { method: 'POST' })
    } catch (error) {
      if (!(error instanceof HttpError) || error.status !== 404) throw error
    }
  }

  return {
    /** Stable cache key even if the backing instance expires. */
    key: initialId,
    get id() {
      return id
    },
    check(input: ApiProofCheckInput, signal?: AbortSignal) {
      const current = ++revision
      const body = JSON.stringify(input)
      return run(
        active =>
          request<ApiProofCheckResult>(`${path(active)}/check`, {
            method: 'POST',
            headers: { 'Content-Type': 'application/json' },
            body,
            signal,
          }),
        () => current === revision && !signal?.aborted,
      )
    },
    keepAlive: () =>
      run(
        active =>
          request<void>(`${path(active)}/keepalive`, { method: 'POST' }),
        () => true,
      ),
    close: () => (closing ??= stop()),
  }
}
