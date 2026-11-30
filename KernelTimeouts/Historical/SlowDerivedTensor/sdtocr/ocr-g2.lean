import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => s!"{n}/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def findWrapper (e : Expr) : Option Expr :=
  if e.getAppFn.isConstOf `CategoryTheory.toDerivedMonoidal && e.getAppNumArgs == 6 then
    some e
  else
    match e with
    | .app f a => findWrapper f |>.orElse fun _ => findWrapper a
    | .lam _ d b _ | .forallE _ d b _ => findWrapper d |>.orElse fun _ => findWrapper b
    | .letE _ t v b _ =>
      findWrapper t |>.orElse fun _ => (findWrapper v |>.orElse fun _ => findWrapper b)
    | .proj _ _ x | .mdata _ x => findWrapper x
    | _ => none

set_option maxHeartbeats 0 in
set_option trace.Meta.isDefEq.delta true in
run_cmd do
  let env ← getEnv
  let some info := env.find? `CategoryTheory.Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂
    | throwError "missing field"
  let rec inspect (e : Expr) (n : Nat) : MetaM Unit := do
    if n == 0 then
      let some wrapped := findWrapper e | throwError "wrapper not found"
      let some direct ← unfoldDefinition? wrapped | throwError "wrapper did not unfold"
      let newBody := e.replace fun x => if x == wrapped then some direct else none
      let lctx ← getLCtx
      let oldType := Kernel.check env lctx e
      let newType := Kernel.check env lctx newBody
      IO.FS.writeFile "../results/ocr-g2-before.raw" (repr wrapped).pretty
      IO.FS.writeFile "../results/ocr-g2-after.raw" (repr direct).pretty
      logInfo m!"[G2] wrapped={head wrapped} direct={head direct} body={head e}"
      logInfo m!"[G2] kernelTypes body={oldType.isOk}/{newType.isOk}"
      let start ← IO.monoMsNow
      let metaEq ← isDefEq e newBody
      let stop ← IO.monoMsNow
      let kernelEq := Kernel.isDefEq env lctx e newBody
      let result := match kernelEq with | .ok x => s!"{x}" | .error _ => "error"
      logInfo m!"[G2] bodyMeta={metaEq} ms={stop-start} bodyKernel={result}"
    else
      match e with
      | .forallE name dom rest _ =>
        withLocalDeclD name dom fun x => inspect (rest.instantiate1 x) (n-1)
      | _ => throwError "binder mismatch"
  liftTermElabM <| inspect info.type 10
