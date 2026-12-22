import Lean
import Round4

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for name in #[``Repro4.naturalGroup, ``Repro4.naturalZero, ``Repro4.naturalLaw,
      ``Repro4.naturalLawEval, ``Repro4.naturalFrag, ``Repro4.naturalMap] do
    let some (.defnInfo info) := env.find? name | logError s!"Missing {name}"; continue
    match Kernel.check env .empty info.value with
    | .error _ => logError s!"Kernel.check failed: {name}"
    | .ok inferred =>
      let start ← liftIO IO.getNumHeartbeats
      let startNs ← liftIO IO.monoNanosNow
      let answer := match Kernel.isDefEq env .empty inferred info.type with
        | .ok true => "true"
        | .ok false => "false"
        | .error _ => "error"
      let doneNs ← liftIO IO.monoNanosNow
      let done ← liftIO IO.getNumHeartbeats
      logInfo m!"{name}: structural={inferred == info.type}, result={answer}, HB={done - start}, ns={doneNs - startNs}"
