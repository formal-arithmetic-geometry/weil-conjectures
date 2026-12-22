import Lean
import FunctionFour

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for name in #[``Minimal.slow, ``Minimal.fast] do
    let some (.defnInfo info) := env.find? name | continue
    let .ok inferred := Kernel.check env .empty info.value | logError "check"; continue
    let auxs := inferred.getUsedConstants.filter fun n =>
      (`_proof).isSuffixOf n || (n.toString.splitOn "_proof_").length > 1
    let ty := fun (n : Name) => ((env.find? n).get!.type)
    let unfoldPf := fun (e : Expr) => e.replace fun t =>
      match t with
      | .const n _ =>
        if auxs.contains n && ((toString (ty n)).splitOn "Good ").length > 1 then
          (env.find? n).get!.value? (allowOpaque := true)
        else none
      | _ => none
    let run := fun (lbl : String) (e : Expr) => do
      let _ := Kernel.check env .empty e
      let t0 ← liftIO IO.getNumHeartbeats
      let n0 ← liftIO IO.monoNanosNow
      let r : Bool := match Kernel.isDefEq env .empty e info.type with
        | .ok b => b
        | .error _ => false
      let n1 ← liftIO IO.monoNanosNow
      let t1 ← liftIO IO.getNumHeartbeats
      unless r do logError "not defeq"
      logInfo m!"{name} {lbl}: structural={e == info.type} result={r} HB={t1-t0} ns={n1-n0}"
    logInfo m!"aux {auxs.map fun n => (n, ty n)}"
    run "throwaway" inferred
    run "unaligned" inferred
    run "aligned" (unfoldPf inferred)
