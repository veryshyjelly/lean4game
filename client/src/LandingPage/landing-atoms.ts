import { atomWithQuery } from 'jotai-tanstack-query'

import type { ApiGameInfo } from '@lean4game/shared/api'
import { fetchJson } from '../utils/fetch'

/** The featured games, and the local games in development */
export const featuredGamesAtom = atomWithQuery(() => ({
  queryKey: ['games'],
  queryFn: () => fetchJson<ApiGameInfo[]>('/api/games'),
}))
