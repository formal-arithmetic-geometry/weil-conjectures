import Lean
import Round1

open Lean Elab Command

private def pA : Expr := mkConst ``Repro.proofA
private def pB : Expr := mkConst ``Repro.proofB
private def n : Expr := mkConst ``Repro.natSH
private def ep (p : Expr) : Expr := mkApp2 (mkConst ``Repro.endpoint) p n
private def altA : Expr := mkApp2 (mkConst ``Repro.endpointAltA) pA n
private def altB : Expr := mkApp2 (mkConst ``Repro.endpointAltB) pB n
private def pa (p : Expr) : Expr := mkApp (mkConst ``Repro.paBuild) p
private def group (receiver x y : Expr) : Expr :=
  mkApp3 (mkConst ``Repro.PA.homGroup) receiver x y
private def hom (x y : Expr) : Expr := mkApp2 (mkConst ``Repro.Hom) x y

private def probe (label : String) (a b : Expr) : CommandElabM Unit := do
  let env ← getEnv
  let start ← liftIO IO.getNumHeartbeats
  let startNs ← liftIO IO.monoNanosNow
  let result := Kernel.isDefEq env .empty a b
  let answer := match result with
    | .ok true => "true"
    | .ok false => "false"
    | .error _ => "error"
  let doneNs ← liftIO IO.monoNanosNow
  let done ← liftIO IO.getNumHeartbeats
  logInfo m!"{label}: structural={a == b}, result={answer}, IO-HB={done - start}, stock-ns={doneNs - startNs}"

run_cmd do
  let ga := group (mkConst ``Repro.paEval) (ep pA) n
  let gb := group (mkConst ``Repro.paEval) (ep pB) n
  probe "endpoint" (ep pA) (ep pB)
  probe "Hom" (hom (ep pA) n) (hom (ep pB) n)
  probe "A same receiver and endpoints" ga ga
  probe "B different receiver, same endpoints" (group (pa pA) n n) (group (pa pB) n n)
  probe "C different source, fixed receiver" ga gb
  probe "C different target, fixed receiver"
    (group (mkConst ``Repro.paEval) n (ep pA))
    (group (mkConst ``Repro.paEval) n (ep pB))
  probe "D different receiver and endpoints" (group (pa pA) (ep pA) n)
    (group (pa pB) (ep pB) n)
  probe "left/left" ga ga
  probe "right/right" gb gb
  probe "warm C repeat" ga gb
  probe "alternate endpoint" altA altB
  probe "alternate Hom" (hom altA n) (hom altB n)
  probe "alternate group" (group (mkConst ``Repro.paEval) altA n)
    (group (mkConst ``Repro.paEval) altB n)
  probe "alternate A" (group (mkConst ``Repro.paEval) altA n)
    (group (mkConst ``Repro.paEval) altA n)
  probe "alternate B" (group (pa pA) altA n) (group (pa pB) altA n)
  probe "alternate C target" (group (mkConst ``Repro.paEval) n altA)
    (group (mkConst ``Repro.paEval) n altB)
  probe "alternate D" (group (pa pA) altA n) (group (pa pB) altB n)
  probe "alternate left/left" (group (mkConst ``Repro.paEval) altA n)
    (group (mkConst ``Repro.paEval) altA n)
  probe "alternate right/right" (group (mkConst ``Repro.paEval) altB n)
    (group (mkConst ``Repro.paEval) altB n)
  probe "alternate repeat" (group (mkConst ``Repro.paEval) altA n)
    (group (mkConst ``Repro.paEval) altB n)
  let env ← getEnv
  let wa := Kernel.whnf env .empty ga
  let wb := Kernel.whnf env .empty gb
  match wa, wb with
  | .ok a, .ok b =>
    probe "exposed constructors" a b
    let aa := a.getAppArgs
    let bb := b.getAppArgs
    for i in [:min aa.size bb.size] do
      probe s!"constructor field {i}" aa[i]! bb[i]!
  | _, _ => logError "WHNF failed"
