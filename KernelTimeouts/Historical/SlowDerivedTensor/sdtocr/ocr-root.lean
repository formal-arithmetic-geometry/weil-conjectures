import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

set_option maxHeartbeats 0 in
set_option trace.Meta.isDefEq.delta true in
run_cmd do
  let env ← getEnv
  let some info := env.find? `AlgebraicGeometry.Etale.isLeftDerivedFunctor₂_derivedTensor
    | throwError "missing consumer"
  let value := info.value! true
  let .ok checked := Kernel.check env default value | throwError "Kernel.check failed"
  liftTermElabM do
    let start ← IO.monoMsNow
    logInfo m!"[OCR-ROOT] start structural={checked == info.type}"
    let result ← isDefEq checked info.type
    let stop ← IO.monoMsNow
    logInfo m!"[OCR-ROOT] result={result} ms={stop-start}"
