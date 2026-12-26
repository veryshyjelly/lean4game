import GameServer.CheckProof.CheckResult
import Lean.Server.Completion.CompletionUtils

open Lean Elab Meta

namespace GameServer

-- Dot notation needs a parameter of the namespace's type. A matching name
-- alone would also offer e.g. `And.intro` on a proof of a conjunction.
private def acceptsReceiver (typeName : Name) (type : Expr) : Bool :=
  match type with
  | .forallE _ domain body bi =>
    (bi.isExplicit && domain.consumeMData.isAppOf typeName) || acceptsReceiver typeName body
  | _ => false

-- Common proof operations that are not structure projections. Games can
-- still lock or disable these just like any other declaration.
private def proofMethods := #[``Eq.symm, ``Eq.trans, ``Eq.subst, ``Iff.symm, ``Iff.trans,
  ``Or.elim, ``Exists.elim, ``False.elim, ``Ne.symm]

/-- Lean attaches `.dot` to the whole `term.` for a trailing dot but only
    to the field token for `term.fi`. Both edits begin after the same dot. -/
def dotStart? (text : FileMap) (ti : TermInfo) : Option String.Pos.Raw := do
  let rg ← ti.stx.getRange?
  for pos in [rg.stop, rg.start] do
    if pos.byteIdx > 0 && (pos.prev text.source).get? text.source == some '.' then return pos
  none

/-- Use the receiver Lean already elaborated, including applications,
    chains, aliases and inherited projections. Never enumerate Mathlib. -/
def dotCompletion? (expr : Expr) (start : Nat × Nat) (candidates : Array Name) :
    MetaM (Option DotCompletion) := do
  let e := expr.consumeMData
  let type ← instantiateMVars (← inferType e)
  let types ← Server.Completion.getDotCompletionTypeNames type
  if types.isEmpty then return none
  let env ← getEnv
  let mut members := #[]
  for n in types do
    if isStructure env n then
      for field in getStructureFields env n do
        members := members.push (n ++ field).toString
  for name in proofMethods ++ candidates do
    if !types.contains name.getPrefix then continue
    let some info := env.find? name | continue
    if acceptsReceiver name.getPrefix info.type && !members.contains name.toString then
      members := members.push name.toString
  if members.isEmpty then return none
  return some { start, receiver := e.getAppFn.constName?.map toString, members }
