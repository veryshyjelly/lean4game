import type { Progress } from '@lean4game/shared/progress'
import { migrateProgress } from '@lean4game/shared/saves'

/** Migrates the progress in local storage under `key`, see `migrateProgress` */
export function migrateStoredProgress(key: string) {
  try {
    const stored = localStorage.getItem(key)
    if (!stored) return
    const migrated = migrateProgress(JSON.parse(stored) as Progress)
    if (migrated) localStorage.setItem(key, JSON.stringify(migrated))
  } catch (error) {
    // e.g. local storage is not available, or holds something else
    console.warn('Could not migrate the progress', error)
  }
}
