import type { ApiGameInfo } from '@lean4game/shared/api'

const id = (game: ApiGameInfo) => `${game.owner}/${game.repo}`

export function catalog(games: ApiGameInfo[]) {
  if (!games.length) return 'No games listed on this server.'
  const width = Math.max(...games.map(game => id(game).length))
  return games
    .map(game => {
      const tile = game.tile
      const title = tile?.title?.replace(/\p{Cc}/gu, ' ').trim()
      return [
        id(game).padEnd(width),
        tile ? `${String(tile.levels).padStart(3)} levels` : '          ',
        title && title !== '[Game] Title' ? title : '',
      ]
        .join('  ')
        .trimEnd()
    })
    .join('\n')
}

export function resolveGame(games: ApiGameInfo[], name: string) {
  const matches = games.filter(game => game.repo === name).map(id)
  if (!matches.length)
    throw new Error(
      `Unknown game: ${name}. Run lean4game ls or use owner/game.`,
    )
  if (matches.length > 1)
    throw new Error(`Choose a full game ID: ${matches.join(', ')}`)
  return matches[0]
}
