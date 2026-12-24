import GameServer.CheckProof.RenderCache

open Lean Elab Meta GameServer

-- Observe actual calls to the printer, rather than asserting wall-clock times.
run_meta do
  let prop ← mkFreshExprMVar (mkSort .zero)
  let id := (← mkFreshExprMVar prop).mvarId!
  let ci : ContextInfo := { ← CommandContextInfo.save with }
  let scope : RenderScope := ⟨"file:///proof", "Runner", ci.env⟩
  let calls ← IO.mkRef 0
  let printer := fun id => do
    calls.modify (· + 1)
    goalToInteractive id false
  let (first, publish) ← prepareRenderer (some scope) printer
  let original ← first ci id
  let check := fun (key : Option RenderScope) (ctx : ContextInfo) (hit : Bool) => do
    let (draw, _) ← prepareRenderer key printer
    let before ← calls.get
    let g ← draw ctx id
    unless ((← calls.get) == before) == hit do throwError "expected hit: {hit}"
    return g
  -- An abandoned check must not publish partial results.
  discard <| check (some scope) ci false
  publish
  let same ← check (some scope) ci true
  unless same.type == original.type do throwError "wrong cached target"
  discard <| check none ci false
  discard <| check (some { scope with uri := "file:///other" }) ci false
  discard <| check (some { scope with header := "Runner changed" }) ci false
  discard <| check (some scope) { ci with options := ci.options.setBool `pp.all true } false
  discard <| check (some scope) { ci with currNamespace := `Other } false
  discard <| check (some scope) { ci with env := ci.env.registerConstAdded `Other } false
  discard <| check (some scope) { ci with ngen := { ci.ngen with idx := ci.ngen.idx + 1 } } false
  -- The goal ID didn't change, but the target now has an assignment.
  prop.mvarId!.assign (mkConst ``True)
  let changed ← check (some scope) { ci with mctx := ← getMCtx } false
  unless changed.type == "True" do throwError "stale metavariable assignment"
  -- Committing an empty revision must evict the old one, not accumulate history.
  let (_, replace) ← prepareRenderer (some scope) printer
  replace
  discard <| check (some scope) ci false
