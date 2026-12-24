import GameServer.CheckProof.FindHints

open Lean Elab Meta GameServer

-- Each step starts a separate MetaM run. Count compilations, and make sure a
-- cache hit leaves subsequent fresh variable IDs just as a real compile would.
run_meta do
  let calls ← IO.mkRef 0
  let compile : HintCompiler := fun _ => do
    calls.modify (· + 1)
    discard <| mkFreshId
    return fun _ => ""
  let cached ← mkHintCompiler compile
  let ci : ContextInfo := { ← CommandContextInfo.save with }
  let template := mkConst ``True
  let check := fun (ctx : ContextInfo) (expr : Expr) (expected : Nat) => do
    let next ← ctx.runMetaM {} do
      discard <| cached expr
      mkFreshId
    unless next == ctx.ngen.next.curr do throwError "hint compilation shifted fresh names"
    unless (← calls.get) == expected do throwError "expected {expected} compilations"
  check ci template 1
  check ci template 1
  check { ci with options := ci.options.setBool `pp.all true } template 2
  check { ci with env := ci.env.registerConstAdded `Other } template 3
  check { ci with ngen := ci.ngen.next } template 4
  check ci (mkConst ``False) 5
  let openExpr ← mkFreshExprMVar (mkSort .zero)
  check ci openExpr 6
  check ci openExpr 7
  let fresh ← mkHintCompiler compile
  discard <| fresh template
  unless (← calls.get) == 8 do throwError "shared hint across requests"
