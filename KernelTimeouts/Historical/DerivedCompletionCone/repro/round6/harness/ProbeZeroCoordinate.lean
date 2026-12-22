import Lean
import ZeroCoordinate
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for name in #[``Minimal.slow, ``Minimal.fast] do
    let some (.defnInfo info) := env.find? name | continue
    let .ok inferred := Kernel.check env .empty info.value | logError "check"
    let auxs := inferred.getUsedConstants.filter fun n =>
      (n.toString.splitOn "_proof_").length > 1
    let aligned := inferred.replace fun t =>
      match t with
      | .const n _ => if auxs.contains n then (env.find? n).get!.value? (allowOpaque := true)
                       else none
      | _ => none
    let run := fun (lbl : String) (e : Expr) => do
      let _ := Kernel.check env .empty e
      let t0 ← liftIO IO.getNumHeartbeats
      let r : Bool := match Kernel.isDefEq env .empty e info.type with
        | .ok b => b
        | .error _ => false
      let t1 ← liftIO IO.getNumHeartbeats
      logInfo m!"{name} {lbl} structural={e == info.type} result={r} HB={t1-t0}"
    logInfo m!"{name} aux={auxs.map fun n => (n, (env.find? n).get!.type)}"
    run "throwaway" inferred
    run "original" inferred
    run "aligned" aligned
