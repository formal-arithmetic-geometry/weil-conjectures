import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `AlgebraicGeometry.Etale.isLeftDerivedFunctor₂_derivedTensor
    | throwError "missing consumer"
  let value := info.value! true
  let startCheck ← IO.monoMsNow
  let .ok inferred := Kernel.check env default value
    | throwError "Kernel.check failed"
  let stopCheck ← IO.monoMsNow
  logInfo m!"check_ms={stopCheck-startCheck} structural={inferred == info.type}"
  let startEq ← IO.monoMsNow
  let .ok result := Kernel.isDefEq env default inferred info.type
    | throwError "Kernel.isDefEq failed"
  let stopEq ← IO.monoMsNow
  logInfo m!"defeq={result} defeq_ms={stopEq-startEq}"
