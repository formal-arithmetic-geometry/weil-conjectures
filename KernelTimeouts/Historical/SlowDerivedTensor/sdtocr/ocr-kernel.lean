import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `AlgebraicGeometry.Etale.isLeftDerivedFunctor₂_derivedTensor
    | throwError "missing consumer"
  let checkStart ← IO.monoMsNow
  let .ok inferred := Kernel.check env default (info.value! true)
    | throwError "Kernel.check failed"
  let checkStop ← IO.monoMsNow
  logInfo m!"[OCR-KERNEL] checkMs={checkStop-checkStart}"
  let start ← IO.monoMsNow
  let .ok result := Kernel.isDefEq env default inferred info.type
    | throwError "Kernel.isDefEq failed"
  let stop ← IO.monoMsNow
  logInfo m!"[OCR-KERNEL] defeq={result} ms={stop-start} structural={inferred == info.type}"
