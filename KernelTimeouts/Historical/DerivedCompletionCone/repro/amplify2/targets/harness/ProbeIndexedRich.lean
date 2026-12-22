import Lean
import IndexedRich
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for name in #[``ZeroDiagram.zeroSlow1, ``ZeroDiagram.zeroFast1, ``ZeroDiagram.zeroSlow2, ``ZeroDiagram.zeroFast2, ``ZeroDiagram.zeroSlow4, ``ZeroDiagram.zeroFast4, ``ZeroDiagram.zeroSlow8, ``ZeroDiagram.zeroFast8] do
    let some (.defnInfo info) := env.find? name | continue
    let .ok inferred := Kernel.check env .empty info.value | logError "check"
    let auxs := inferred.getUsedConstants.filter fun n =>
      (n.toString.splitOn "_proof_").length > 1
    let aligned := inferred.replace fun t =>
      match t with
      | .const n _ => if auxs.contains n then
          (env.find? n).get!.value? (allowOpaque := true) else none
      | _ => none
    for label in #["throwaway", "H", "aligned"] do
      let e := if label == "aligned" then aligned else inferred
      let t0 ← liftIO IO.getNumHeartbeats
      let n0 ← liftIO IO.monoNanosNow
      let r : Bool := match Kernel.isDefEq env .empty e info.type with
        | .ok b => b
        | .error _ => false
      let n1 ← liftIO IO.monoNanosNow
      let t1 ← liftIO IO.getNumHeartbeats
      unless r do logError "not defeq"
      logInfo m!"{name} {label} structural={e == info.type} HB={t1-t0} ns={n1-n0} aux={auxs.size}"
