import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta Term

set_option maxHeartbeats 0 in
set_option trace.Meta.isDefEq.delta true in
run_cmd do
  let env ← getEnv
  let some info := env.find? `AlgebraicGeometry.Etale.isLeftDerivedFunctor₂_derivedTensor
    | throwError "missing consumer"
  let value := info.value! true
  let rec openBinders (expected value : Expr) (n : Nat) : TermElabM Unit := do
    if n == 0 then
      let inferred ← inferType value
      IO.FS.writeFile "../results/ocr-ensure-expected.raw" (repr expected).pretty
      IO.FS.writeFile "../results/ocr-ensure-inferred.raw" (repr inferred).pretty
      logInfo m!"[OCR-ENSURE] start structural={expected == inferred} valueSize={value.sizeWithoutSharing}"
      let start ← IO.monoMsNow
      let result ← ensureHasType (some expected) value
      let stop ← IO.monoMsNow
      logInfo m!"[OCR-ENSURE] resultSame={result == value} ms={stop-start}"
      let kernel := Kernel.check env (← getLCtx) value
      match kernel with
      | .ok ty => logInfo m!"[OCR-ENSURE] kernelInferredSame={ty == inferred}"
      | .error _ => logInfo m!"[OCR-ENSURE] Kernel.check failed"
    else
      match expected, value with
      | .forallE name dom rest _, .lam _ _ body _ =>
        withLocalDeclD name dom fun x =>
          openBinders (rest.instantiate1 x) (body.instantiate1 x) (n-1)
      | _, _ => throwError "binder shape mismatch"
  liftTermElabM <| openBinders info.type value 10
