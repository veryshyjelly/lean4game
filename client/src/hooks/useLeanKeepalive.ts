import { useAtomValue } from 'jotai'
import { useEffect } from 'react'

import { leanInstanceAtom } from '../state/proof-atoms'

/** Time between keepalives of the Lean instance, the server stops it after 5 idle minutes */
const KEEPALIVE_MS = 60_000

/** Keeps the Lean instance of the game running, and restarts it if it is gone */
export function useLeanKeepalive() {
  const session = useAtomValue(leanInstanceAtom).data
  useEffect(() => {
    if (!session) return
    const interval = setInterval(() => {
      // A temporary network outage should not interrupt editing. The next
      // proof check also recovers an expired instance.
      void session.keepAlive().catch(() => {})
    }, KEEPALIVE_MS)
    return () => clearInterval(interval)
  }, [session])
}
