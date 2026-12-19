import { atomWithQuery } from 'jotai-tanstack-query'

import { games } from '../utils/fetch'

/** The featured games, and the local games in development */
export const featuredGamesAtom = atomWithQuery(() => ({
  queryKey: ['games'],
  queryFn: games.listGames,
}))
