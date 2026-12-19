import type {
  ApiDoc,
  ApiGameData,
  ApiGameInfo,
  ApiInventoryOverview,
  ApiLevelData,
} from './api.ts'

export class HttpError extends Error {
  readonly status: number
  constructor(url: string, response: Response) {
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
    return response.json() as Promise<T>
  }

  return {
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
