import GameServer.CheckProof.Trace
import GameServer.CheckProof.GoalPositions
import GameApi.EnvExtensions
import GameServer.CheckProof.CheckResult
import GameServer.CheckProof.FilterUnsolvedGoal
import GameServer.CheckProof.FindHints
import GameServer.Lean.InteractiveGoal

open Lean Server Widget RequestM

namespace GameServer

structure CheckProofParams where
  gameId : String
  worldId : String
  levelId : Nat
  /-- 0-based line in the document of the first tactic. -/
  proofStartLine : Nat
  /-- The number of lines of each step, which follow each other from `proofStartLine` on.
  A step can span several lines, e.g. `have h : P := by` and the proof of `P`. -/
  stepLines : Array Nat
  /-- Whether to include hover information for goals and hypotheses. -/
  hovers : Bool := false
  trace : Bool := false
  /-- Qualified declarations from the level, not a scan of all imported modules. -/
  methodCandidates : Array Name := #[]
  deriving FromJson, ToJson

def checkProof (p : CheckProofParams) : RequestM (RequestTask CheckResult) := do
  let doc ← readDoc
  let text := doc.meta.text
  let levelId : LevelId := { game := p.gameId, world := p.worldId, level := p.levelId }

  bindTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) => do
    mapTaskCostly doc.reporter fun () => do
      let diags : Array InteractiveDiagnostic ← doc.diagnosticsMutex.atomically do
        let ds ← get
        return (← ds.stickyDiagsRef.get) ++ ds.diags |>.toArray

      -- Ignore diagnostics from the level file in front of the `Runner` command.
      let runnerLine := p.proofStartLine - 1
      let diags := diags.filter (·.range.start.line ≥ runnerLine)

      let completedWithWarnings := ¬ diags.any (·.severity? == some .error)
      let completed := completedWithWarnings ∧ ¬ diags.any (·.severity? == some .warning)

      let diags := filterUnsolvedGoal diags
      -- Diagnostics on the `Runner` line concern the entire proof,
      -- e.g. "declaration uses `sorry`", and are reported in the last step.
      let (proofDiags, diags) := diags.partition (·.range.start.line == runnerLine)

      -- The initial state is evaluated at the beginning of the first tactic.
      let startPos : String.Pos.Raw := Id.run do
        for i in [p.proofStartLine : text.positions.size - 1] do
          let lineStart := text.positions[i]!
          let line := Substring.Raw.toString ⟨text.source, lineStart, text.positions[i + 1]!⟩
          let tactic := line.trimAsciiStart.toString
          if !tactic.trimAscii.isEmpty then
            -- the indentation consists of ASCII whitespace, i.e. one byte per character
            return ⟨lineStart.byteIdx + line.utf8ByteSize - tactic.utf8ByteSize⟩
        return text.positions[p.proofStartLine]!

      let runner? := snaps.find? (·.endPos >= startPos)
      -- Only a final Runner command can have a trailing draft. If parsing
      -- stopped early, preserve the normal per-position diagnostics and goals.
      let finalRunner? := runner?.filter (·.endPos == text.source.rawEndPos)
      let tail? := finalRunner?.bind (·.stx.getTailPos?)
      let pending? := finalRunner?.bind fun snap => pendingBlock? snap text diags
      let diags := pending?.map Prod.fst |>.getD diags

      -- The position after each step together with its tactic, without the indentation
      -- of its first line, which is also removed from the other lines.
      let stepPositions : Array (String.Pos.Raw × String) := Id.run do
        let mut res := #[(startPos, "")]
        let mut line := p.proofStartLine
        for n in p.stepLines do
          let last := min (line + n) (text.positions.size - 1)
          let source := Substring.Raw.toString ⟨text.source, text.positions[line]!, text.positions[last]!⟩
          line := last
          let lines := (source.trimAsciiEnd.toString.splitOn "\n").dropWhile (·.trimAscii.isEmpty)
          let some first := lines.head? | continue
          let indent := first.length - first.trimAsciiStart.toString.length
          let dedent (l : String) : String :=
            let ws := l.length - l.trimAsciiStart.toString.length
            (l.drop (min ws indent)).toString
          let tactic := "\n".intercalate (lines.map dedent)
          res := res.push (text.positions[last]!, tactic)
        return res

      -- A complete Runner has one tree for every step. Stop after the first
      -- trailing boundary: later comments share its rendered goals below.
      checkCancelled
      let batch := if let some snap := finalRunner? then
          let ps := stepPositions.map Prod.fst
          let ps := if let some stop := tail? then ps.take (ps.findIdx (· ≥ stop) + 1) else ps
          goalsAtPositions snap.infoTree text ps
        else #[]

      let mut steps : Array CheckStep := #[]
      let mut finalGoals? : Option (Array CheckGoal) := none
      let mut hoverTable : HoverTable := {}
      let mut traceCache : TraceCache := {}
      let scope? : Option RenderScope := do
        guard (!p.hovers && finalRunner?.isSome)
        let prior ← (snaps.takeWhile (·.endPos < startPos)).getLast?
        let header := String.Pos.Raw.extract text.source
          text.positions[runnerLine]! text.positions[p.proofStartLine]!
        return ⟨doc.meta.uri, header, prior.env⟩
      let compileHint ← mkHintCompiler
      let (renderPlain, publish) ← prepareRenderer scope? (← mkPlainGoalRenderer)
      let mut prevLspPos : Lsp.Position := ⟨p.proofStartLine, 0⟩
      for ((pos, tactic), i) in stepPositions.zipIdx do
        checkCancelled
        let lspPos := text.utf8PosToLspPos pos
        let isLast := i + 1 == stepPositions.size
        -- the last step also gets everything after the last tactic, e.g. unsolved goals
        let mut stepDiags := diags.filter fun (d : InteractiveDiagnostic) =>
          prevLspPos ≤ d.range.start ∧ (isLast ∨ d.range.start < lspPos)
        if isLast then
          stepDiags := stepDiags ++ proofDiags.map fun (d : InteractiveDiagnostic) =>
            { d with range := ⟨lspPos, lspPos⟩ }
        prevLspPos := lspPos

        let mut goals : Array CheckGoal := #[]
        -- Comment-only steps after the last token share one state. Keep the
        -- steps and their diagnostic ranges, not repeated rendering/hint work.
        let atEnd := i > 0 && tail?.any (· ≤ pos)
        if let some cached := finalGoals? then
          goals := cached
        else
          let states := Id.run do
            if atEnd then
              if let some (_, g) := pending? then return [g]
            if let some gs := batch[i]? then return gs
            -- A parse error may split the proof across several snapshots.
            let some snap := snaps.find? (·.endPos >= pos) | return []
            return snap.infoTree.goalsAt? text pos
          for { ctxInfo := ci, tacticInfo := ti, useAfter, .. } in states do
            let ci := { ci with mctx := if useAfter then ti.mctxAfter else ti.mctxBefore }
            let goalMVars := if useAfter then ti.goalsAfter else ti.goalsBefore
            if goalMVars.isEmpty then continue
            let rendered ← ci.runMetaM {} do
              let some level ← getLevel? levelId
                | throwError "Level not found: {levelId.world} {levelId.level}"
              goalMVars.toArray.mapM fun id => do
                if p.hovers then
                  return Sum.inl (← goalToInteractive id, ← findHints id level compileHint)
                let goal ← renderPlain ci id
                return Sum.inr { goal with hints := ← findHints id level compileHint }
            for id in goalMVars, result in rendered do
              match result with
              | .inl (goal, hints) =>
                let (checkGoal, table) ← (CheckGoal.ofInteractiveWithHovers goal hints).run hoverTable
                hoverTable := table
                goals := goals.push checkGoal
              | .inr checked =>
                goals := goals.push checked
                if p.trace then traceCache := traceCache.addStep ci id checked
          if atEnd then finalGoals? := some goals

        steps := steps.push {
          tactic
          goals
          diagnostics := stepDiags.map (CheckDiagnostic.ofInteractive p.proofStartLine) }

      -- Inspection is optional. A rendering failure or an oversized trace must never
      -- change the proof verdict, diagnostics or hint accounting.
      let mut trace := none
      if p.trace then
        if let some snap := runner? then
          try
            trace := some (← proofTrace snap.infoTree text p.proofStartLine traceCache
              renderPlain p.methodCandidates)
          catch _ => checkCancelled
      checkCancelled
      publish
      return {
        trace, steps,
        completed,
        completedWithWarnings
        hovers := hoverTable.hovers
        hoverDocs := hoverTable.docs }
