import Lean
import Round2

open Lean Elab Command

private def pA : Expr := mkConst ``Repro2.proofA
private def pB : Expr := mkConst ``Repro2.proofB
private def mc (p : Expr) : Expr := mkApp (mkConst ``Repro2.mc) p
private def left (name : Name) (p : Expr) : Expr :=
  mkApp2 (mkConst name) (mc p) (mkNatLit 7)

private def probe (label : String) (a b : Expr) : CommandElabM Unit := do
  let env ← getEnv
  let start ← liftIO IO.getNumHeartbeats
  let startNs ← liftIO IO.monoNanosNow
  let answer := match Kernel.isDefEq env .empty a b with
    | .ok true => "true"
    | .ok false => "false"
    | .error _ => "error"
  let doneNs ← liftIO IO.monoNanosNow
  let done ← liftIO IO.getNumHeartbeats
  logInfo m!"{label}: structural={a == b}, result={answer}, HB={done - start}, ns={doneNs - startNs}"

run_cmd do
  probe "provider" (mc pA) (mc pB)
  for (label, name) in #[
      ("AP", ``Repro2.leftAP), ("DP", ``Repro2.leftDP),
      ("AI", ``Repro2.leftAI), ("DI", ``Repro2.leftDI)] do
    probe label (left name pA) (left name pB)
  probe "aligned AP" (left ``Repro2.leftAP pA) (left ``Repro2.leftAP pA)
  probe "AP repeat, fresh checker" (left ``Repro2.leftAP pA) (left ``Repro2.leftAP pB)
  for name in #[``Repro2.demoAP, ``Repro2.demoDP,
      ``Repro2.demoAI, ``Repro2.demoDI, ``Repro2.demoAligned] do
    let some (.defnInfo info) := (← getEnv).find? name |
      logError s!"Missing {name}"; continue
    match Kernel.check (← getEnv) .empty info.value with
    | .ok inferred => probe s!"final conversion {name}" inferred info.type
    | .error _ => logError s!"Kernel.check failed for {name}"
