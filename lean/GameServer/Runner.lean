import Lean
import GameServer.RpcHandlers
import GameApi.SaveData
import GameApi.Tactic.LetIntros
import GameApi.Helpers.DeclSig

namespace GameServer

open Lean Meta Elab Command

/-- These tokens also occur in ordinary proof terms, e.g. `exact show P from h`.
Do not whitelist their spelling globally: `show P` in tactic position is a
separate operation. Only the immediate atom is exempt, not its subproofs. -/
private def proofTermKeyword (parent : SyntaxNodeKind) (word : String) : Bool :=
  match word with
  | "show" => parent == ``Lean.Parser.Term.show
  | "from" => parent == ``Lean.Parser.Term.fromTerm
  | "let" => parent == ``Lean.Parser.Term.let
  | "have" => parent == ``Lean.Parser.Term.have
  | "suffices" => parent == ``Lean.Parser.Term.suffices
  | "match" => parent == ``Lean.Parser.Term.match
  | "calc" => parent == ``Lean.calc
  | _ => false

/-- Check tactic and theorem use against the current level and player inventory. -/
partial def findForbiddenTactics
    (levelInfo : LevelInfo) (inventory : List String) (difficulty : Nat) (stx : Syntax)
    (parent : SyntaxNodeKind := .anonymous) : CommandElabM Unit := do
  -- Parse the syntax object and look for tactics and declarations.
  match stx with
  | .missing => return ()
  | .node _info kind args =>
    -- Go inside a node.
    for arg in args do
      findForbiddenTactics levelInfo inventory difficulty arg kind
  | .atom _ val =>
    let allowed := GameServer.ALLOWED_KEYWORDS
    -- Ignore syntax elements that do not start with a letter or are listed above.
    if 0 < val.length ∧ val.toList[0]!.isAlpha ∧ not (allowed.contains val) then
      match levelInfo.tactics.find? (·.name.toString == val) with
      | none =>
        -- Respect explicit level restrictions in the `some` branch below.
        if proofTermKeyword parent val then return
        match inventory.find? (· == val) with
        | some _ =>
          -- Tactic is in the inventory, allow it.
          -- Note: This case shouldn't be possible...
          pure ()
        | none =>
          -- Tactic is not in the inventory.
          addMessageByDifficulty s!"The tactic '{val}' is not available in this game!"
      | some tac =>
        -- Tactic is introduced at some point in the game.
        if tac.disabled then
          -- Tactic is disabled in this level.
          addMessageByDifficulty s!"The tactic '{val}' is disabled in this level!"
        else if tac.locked then
          match inventory.find? (· == val) with
          | none =>
            -- Tactic is marked as locked and not in the inventory.
            addMessageByDifficulty s!"You have not unlocked the tactic '{val}' yet!"
          | some _ =>
            -- Tactic is in the inventory, allow it.
            pure ()
  | .ident _ _rawVal val _preresolved =>
    -- Try to resolve the name
    let ns ←
      try resolveGlobalConst (mkIdent val)
      -- Catch "unknown constant" error
      catch | _ => pure []
    for n in ns do
      let some (.thmInfo ..) := (← getEnv).find? n
        -- Not a theorem, no checks needed.
        | return ()
      if some n = levelInfo.statementName then
        -- Forbid the theorem we are proving currently
        logErrorAt stx m!"Structural recursion: you can't use '{n}' to proof itself!"
      let theoremsAndDefs := levelInfo.theorems ++ levelInfo.definitions
      match theoremsAndDefs.find? (·.name == n) with
      | none =>
        -- Theorem will never be introduced in this game
        addMessageByDifficulty s!"The theorem/definition '{n}' is not available in this game!"
      | some thm =>
        -- Theorem is introduced at some point in the game.
        if thm.disabled then
          -- Theorem is disabled in this level.
          addMessageByDifficulty s!"The theorem/definition '{n}' is disabled in this level!"
        else if thm.locked then
          match inventory.find? (· == n.toString) with
          | none =>
            -- Theorem is still locked.
            addMessageByDifficulty s!"You have not unlocked the theorem/definition '{n}' yet!"
          | some _ =>
            -- Theorem is in the inventory, allow it.
            pure ()

where addMessageByDifficulty (s : MessageData) :=
  -- Send nothing/warnings/errors depending on difficulty.
  if difficulty > 0 then
    logAt stx s (if difficulty > 1 then .error else .warning)
  else pure ()

-- TODO(Alex): Use config parser?
-- TODO(Alex): Ensure Runner is the last command in the file
/-- Run a game level -/
syntax "Runner" str str num
 "(" &"difficulty" ":=" num ")"
 "(" &"inventory" ":=" "[" str,* "]" ")" ":=" &"by" tacticSeq ? : command

@[incremental] elab_rules : command
| `(Runner $gameId:str $worldId:str $levelId:num (difficulty := $difficulty:num)
      (inventory := [$inventory:str,*]) := by%$byStx $[$tacticStx:tacticSeq]?) => do
  let levelId := {game := gameId.getString, world := worldId.getString, level := levelId.getNat}
  let difficulty := difficulty.getNat
  let inventory := inventory.getElems.map (·.getString) |>.toList

  let some level ← getLevel? levelId
    | logError m!"Level not found: {levelId}"

  -- use open namespaces and options as in the level file
  let scope := { level.scope with
    varDecls := level.scope.varDecls.map (⟨·.raw.rewriteBottomUp fun stx => stx.setInfo .none⟩)
    attrs :=  level.scope.attrs.map (⟨·.raw.rewriteBottomUp fun stx => stx.setInfo .none⟩)
  }
  Elab.Command.withScope (fun _ => scope) do
    for od in scope.openDecls do
      let .simple ns _ := od
        | pure ()
      activateScoped ns
    activateScoped scope.currNamespace

    -- Position before first tactic and any prepended whitespace
    let startPos := byStx.getTailInfo.getRange?.getD (Lean.Syntax.Range.mk 0 0) |>.stop

    -- Position behind the last tactic
    let endPos := (tacticStx.map TSyntax.raw).getD byStx
      |>.getTailInfo |>.getRangeWithTrailing? |>.getD (Lean.Syntax.Range.mk 0 0) |>.stop
    -- Adjust endPos to be one character earlier (probably the end of file character?)
    let endPos := ⟨endPos.byteIdx-1⟩

    let tacticStx : Array (TSyntax `tactic) ← (do
      match tacticStx with
      | some ⟨tacticStx⟩ =>
        -- All nodes in this proof share one snapshot of the level policy.
        let levelInfo ← loadLevelData "." levelId.world levelId.level
        findForbiddenTactics levelInfo inventory difficulty tacticStx
        return tacticStx.getArgs.map (⟨.⟩)
      | none => -- empty tactic sequence
        -- Insert invisible `skip` command to make sure we always display the initial goal
        let skip := Syntax.node (.original default startPos default endPos)
          ``Lean.Parser.Tactic.skip #[]
        return #[⟨skip⟩]
    )

    -- Insert final `done` command to display unsolved goal error in the end
    let done := Syntax.node (.synthetic endPos endPos) ``Lean.Parser.Tactic.done #[]
    let tacticStx := tacticStx ++ #[⟨done⟩]

    -- Quote the generated declaration and separators against the Runner header,
    -- not the changing end of the proof. Leave original tactic ranges intact.
    let runner ← getRef
    let header := mkNullNode runner.getArgs.pop
    -- The default hygiene context hashes the *whole* command, which would
    -- also rename `the_theorem` on every keystroke.
    withInitQuotContext (some (hash `GameServer.Runner)) <| withRef header do
    let tacticStx ← `(Lean.Parser.Tactic.tacticSeq| $[$(tacticStx)]*)

    let goal := ⟨level.goal.raw.rewriteBottomUp fun stx => stx.setInfo .none⟩

    let optDeclSig := declSig.toOptDeclSig goal

    -- Lean 4.36 recognizes unbraced `by` sequences for tactic snapshots.
    let thmStatement ← match level.isProp with
    | true => `(command| theorem the_theorem $(goal) := by let_intros; $(⟨level.preamble⟩); $(⟨tacticStx⟩) )
    | false => `(command| def the_theorem $(optDeclSig) := by let_intros; $(⟨level.preamble⟩); $(⟨tacticStx⟩) )

    -- Only the final (optional) tactic sequence may vary. In particular, never
    -- pass an old declaration snapshot across a level, difficulty or inventory
    -- change. Lean checks the generated declaration and each tactic for reuse.
    if let some old := (← read).snap?.bind (·.old?) then
      if old.stx.getKind != runner.getKind || !header.eqWithInfo (mkNullNode old.stx.getArgs.pop) then
        old.val.cancelRec
        -- Keep the new snapshot so the very next edit can reuse it.
        return ← withReader (fun ctx => { ctx with
          snap? := ctx.snap?.map fun snap => { snap with old? := none } }) do
          elabCommand thmStatement
    elabCommand thmStatement
