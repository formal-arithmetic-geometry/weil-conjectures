import Lean
import Round5

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for name in #[``Repro5.naturalGroup, ``Repro5.naturalZero, ``Repro5.naturalLaw,
      ``Repro5.naturalLawEval, ``Repro5.naturalFrag, ``Repro5.naturalMap,
      ``Repro5.demoAP, ``Repro5.demoDP, ``Repro5.demoAI, ``Repro5.demoDI,
      ``Repro5.demoAligned, ``Repro5.demoAPS, ``Repro5.demoDPS,
      ``Repro5.demoAPDirect, ``Repro5.demoAPObj, ``Repro5.demoDPObj,
      ``Repro5.demoAPCheap] do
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
