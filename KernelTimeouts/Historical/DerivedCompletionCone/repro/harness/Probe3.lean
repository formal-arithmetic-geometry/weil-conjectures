import Lean
import Round3

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for name in #[``Repro3.naturalAP, ``Repro3.naturalDP, ``Repro3.projected,
      ``Repro3.projectedTensor, ``Repro3.projectedTensorP1,
      ``Repro3.projectedTensorP3, ``Repro3.projectedTensorAligned] do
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
