/** HTTP contracts shared by the game server and gameplay clients. */

/** API input to validate a proof */
export interface ApiProofCheckInput {
  world: string
  level: number
  difficulty: number
  inventory: string[]
  /** the steps of the proof, a step may span several lines, e.g. `have h : P := by\n  simp` */
  tactics: string[]
  /** include hover information for goals and hypotheses */
  hovers?: boolean
}

/** API result of a proof validation */
export interface ApiProofCheckResult {
  /** the initial state followed by one step per tactic */
  steps: ApiProofStep[]
  /** completed without error or warning */
  completed: boolean
  /** no errors, but warnings present */
  completedWithWarnings: boolean
  hovers: ApiHover[]
  /** Lean docstrings referenced by `hovers` */
  hoverDocs: string[]
}

export type ApiCode =
  | { text: string }
  | { append: ApiCode[] }
  | { tag: [number, ApiCode] }

export interface ApiHover {
  /** type of the subexpression */
  type?: string
  /** the subexpression with implicit arguments */
  expr?: string
  /** index in `hoverDocs` */
  doc?: number
}

export interface ApiProofStep {
  /** the tactic of this step, empty for the initial state */
  tactic: string
  /** the goals after this step */
  goals: ApiGoal[]
  diagnostics: ApiDiagnostic[]
}

export interface ApiGoal {
  userName?: string
  hyps: ApiHypothesis[]
  type: string
  hints: ApiHint[]
  /** `type` with hover information */
  typeWithHover?: ApiCode
}

export interface ApiHypothesis {
  names: string[]
  type: string
  /** value of a `let` variable */
  value?: string
  /** the hypothesis is of type `Prop` */
  isAssumption: boolean
  /** `type` with hover information */
  typeWithHover?: ApiCode
  /** `value` with hover information */
  valueWithHover?: ApiCode
}

export interface ApiHint {
  text: string
  hidden: boolean
  rawText: string
  varNames: [string, string][]
}

export interface ApiDiagnostic {
  /** 1: error, 2: warning, 3: information, 4: hint */
  severity: number
  message: string
  /** 0-based line relative to the first tactic */
  line: number
  character: number
}

// Old archive entries and trusted workspaces predate the short game IDs.
const renamedGames = new Map([
  ['realanalysisgame', 'analysis'],
  ['knightsandknaves-lean4game', 'knights'],
  ['linearalgebragame', 'linalg'],
  ['lean4game-logic', 'logic'],
  ['numbertheorygame', 'number-theory'],
  ['reintroductiontoproofs', 'proofs'],
  ['verbosereintroductiontoproofs', 'proofs-verbose'],
  ['programverificationgame', 'verify'],
])

export function gameId(name: string) {
  return renamedGames.get(name) ?? name
}

export function previousGameId(name: string) {
  for (const [previous, current] of renamedGames)
    if (current === name) return previous
}

/** A short name is a single lowercase path segment, never a title or a path. */
export function isGameId(value: unknown): value is string {
  return typeof value === 'string' && /^[a-z0-9_][a-z0-9_.-]*$/.test(value)
}

/** A game's `game.json`, see `/api/data/:game/game` */
export interface ApiGameData {
  title: null | string
  introduction: null | string
  info: null | string
  worlds: null | {
    nodes: {
      [id: string]: {
        id: string
        title: string
        introduction: string
        conclusion?: string
        image: string
        levels?: { title: string; statement: string }[]
      }
    }
    edges: string[][]
  }
  worldSize: null | { [key: string]: number }
  authors: null | string[]
  conclusion: null | string
  image: null | string
}

export interface ApiInventoryTile {
  name: string
  displayName: string
  category: string
  disabled: boolean
  locked: boolean
  new: boolean
  hidden: boolean
  altTitle: string
  world: string | null
  level: number | null
  proven: boolean
  /**
   * What clicking the item in the inventory inserts. For tactics a template with slots
   * `$_`, `$,`, `$+` and `$;`, see `TacticDoc`; missing for games built before it existed.
   * For theorems and definitions plain text, missing for the default, see `TheoremDoc`.
   */
  insert?: string | null
}

/** A level, see `/api/data/:game/level/:world/:level` */
export interface ApiLevelData {
  title: null | string
  introduction: null | string
  conclusion: null | string
  index: number
  tactics: ApiInventoryTile[]
  theorems: ApiInventoryTile[]
  definitions: ApiInventoryTile[]
  descrText: null | string
  descrFormat: null | string
  isProp?: null | boolean
  theoremTab: null | string
  statementName: null | string
  displayName: null | string
  template: null | string
  image: null | string
}

/** Documentation of a tactic, theorem or definition, see `/api/data/:game/doc/:kind/:name` */
export interface ApiDoc {
  name: string
  displayName: string
  content: string
  statement: string
  type: string
  category: string
  /** the levels introducing the item, missing in games built before this was added */
  introducedIn?: { world: string; level: number }[]
  /** the link to the mathlib documentation, if the declaration is documented there */
  mathlibDoc?: string | null
}
