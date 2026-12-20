import fs from 'node:fs/promises'
import path from 'node:path'

/*
The server's configuration file, by default `server/config.json`. It is read on every use,
so changes apply without a restart.
*/

const CONFIG_PATH = path.resolve(
  import.meta.dirname,
  '..',
  process.env.CONFIG_PATH ?? 'config.json',
)

export interface ServerConfig {
  /** Additional short names to include in the catalog */
  featuredGames: string[]
  /** Legacy setting name: also list non-featured games installed in GAMES_DIR. */
  listImportedGames: boolean
}

const DEFAULT_CONFIG: ServerConfig = {
  featuredGames: [],
  listImportedGames: false,
}

/** The configuration, with defaults for a missing file or missing fields */
export async function readConfig(): Promise<ServerConfig> {
  let content: string
  try {
    content = await fs.readFile(CONFIG_PATH, 'utf-8')
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT')
      return DEFAULT_CONFIG
    throw error
  }
  return {
    ...DEFAULT_CONFIG,
    ...(JSON.parse(content) as Partial<ServerConfig>),
  }
}
