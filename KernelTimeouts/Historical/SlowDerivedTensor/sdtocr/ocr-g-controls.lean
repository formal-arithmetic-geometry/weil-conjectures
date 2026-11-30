import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => s!"{n}/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `AlgebraicGeometry.Etale.isLeftDerivedFunctor₂_derivedTensor
    | throwError "missing consumer"
  let .ok checked := Kernel.check env default (info.value! true)
    | throwError "Kernel.check failed"
  let rec inspect (expected actual : Expr) (n : Nat) : MetaM Unit := do
    if n == 0 then
      let ea := expected.getAppArgs
      let ca := actual.getAppArgs
      let lctx ← getLCtx
      let some unfolded10 ← unfoldDefinition? ea[10]! | throwError "derivedTensor did not unfold"
      let targetProvider := unfolded10.getAppArgs[2]!
      let checked10 := ca[10]!
      let aligned10 := mkAppN checked10.getAppFn (checked10.getAppArgs.set! 2 targetProvider)
      let targetAligned := mkAppN actual.getAppFn (ca.set! 10 aligned10)
      let targetType := Kernel.check env lctx targetAligned
      let targetState ← saveState
      let t0 ← IO.monoMsNow
      let targetEq ← isDefEq expected targetAligned
      let t1 ← IO.monoMsNow
      restoreState targetState
      let targetKernel := Kernel.isDefEq env lctx expected targetAligned
      logInfo m!"[G3] provider={head targetProvider} checkedProvider={head checked10.getAppArgs[2]!} typeOK={targetType.isOk} meta={targetEq} ms={t1-t0} kernel={targetKernel.isOk}"
      let expectedMu := ea[14]!
      let checkedMu := ca[14]!
      let sourceK := expectedMu.getAppArgs[2]!
      let alignedMu := mkAppN checkedMu.getAppFn (checkedMu.getAppArgs.set! 2 sourceK)
      let sourceAligned := mkAppN actual.getAppFn (ca.set! 14 alignedMu)
      let sourceType := Kernel.check env lctx sourceAligned
      let sourceState ← saveState
      let s0 ← IO.monoMsNow
      let sourceEq ← isDefEq expected sourceAligned
      let s1 ← IO.monoMsNow
      restoreState sourceState
      let sourceKernel := Kernel.isDefEq env lctx expected sourceAligned
      logInfo m!"[G1] sourceK={head sourceK} checkedK={head checkedMu.getAppArgs[2]!} typeOK={sourceType.isOk} meta={sourceEq} ms={s1-s0} kernel={sourceKernel.isOk}"
      let some expectedInner ← unfoldDefinition? expected | throwError "abbreviation did not unfold"
      let some checkedInner ← unfoldDefinition? actual | throwError "abbreviation did not unfold"
      let ei := expectedInner.getAppArgs
      let ci := checkedInner.getAppArgs
      for i in [0:ei.size] do
        let state ← saveState
        let start ← IO.monoMsNow
        let result ← isDefEq ei[i]! ci[i]!
        let stop ← IO.monoMsNow
        restoreState state
        logInfo m!"[G4] innerArg={i} expected={head ei[i]!} checked={head ci[i]!} structural={ei[i]! == ci[i]!} meta={result} ms={stop-start}"
    else
      match expected, actual with
      | .forallE name dom a _, .forallE _ _ b _ =>
        withLocalDeclD name dom fun x => inspect (a.instantiate1 x) (b.instantiate1 x) (n-1)
      | _, _ => throwError "binder mismatch"
  liftTermElabM <| inspect info.type checked 10
