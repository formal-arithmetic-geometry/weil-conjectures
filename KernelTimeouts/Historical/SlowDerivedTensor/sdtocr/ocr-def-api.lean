import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

namespace CategoryTheory.Functor

variable {C₁ C₂ D₁ D₂ H : Type*} [Category C₁] [Category C₂]
  [Category D₁] [Category D₂] [Category H]

variable (LF : D₁ ⥤ D₂ ⥤ H) (F : C₁ ⥤ C₂ ⥤ H)
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂}
  (α : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶ F)
  (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  [W₁.ContainsIdentities] [W₂.ContainsIdentities]

variable {F}

def IsLeftDerivedFunctor₂Regular : Prop :=
  (uncurry.obj LF).IsLeftDerivedFunctor (whiskeringLeft₂Equiv α) (W₁.prod W₂)

end CategoryTheory.Functor

private def changeHead (e : Expr) : Expr :=
  let f := e.getAppFn
  match f with
  | .const n ls =>
    if n == `CategoryTheory.Functor.IsLeftDerivedFunctor₂ then
      mkAppN (mkConst `CategoryTheory.Functor.IsLeftDerivedFunctor₂Regular ls) e.getAppArgs
    else e
  | _ => e

set_option maxHeartbeats 0 in
set_option trace.Meta.isDefEq.delta true in
run_cmd do
  let env ← getEnv
  let some info := env.find? `AlgebraicGeometry.Etale.isLeftDerivedFunctor₂_derivedTensor
    | throwError "missing consumer"
  let .ok checked := Kernel.check env default (info.value! true)
    | throwError "Kernel.check failed"
  let some regular := env.find? `CategoryTheory.Functor.IsLeftDerivedFunctor₂Regular
    | throwError "missing regular definition"
  let hint := match regular with
    | .defnInfo d => match d.hints with
      | .abbrev => "abbrev"
      | .regular n => s!"regular({n})"
      | .opaque => "opaque"
    | _ => "not a definition"
  let oldHint := match env.find? `CategoryTheory.Functor.IsLeftDerivedFunctor₂ with
    | some (.defnInfo d) => match d.hints with
      | .abbrev => "abbrev"
      | .regular n => s!"regular({n})"
      | .opaque => "opaque"
    | _ => "not a definition"
  logInfo m!"[REGULAR] typeSize={regular.type.sizeWithoutSharing} hint={hint} originalHint={oldHint}"
  let rec compare (a b : Expr) (n : Nat) : MetaM Unit := do
    if n == 0 then
      let ra := changeHead a
      let rb := changeHead b
      IO.FS.writeFile "../results/ocr-regular-expected.raw" (repr ra).pretty
      IO.FS.writeFile "../results/ocr-regular-checked.raw" (repr rb).pretty
      let lctx ← getLCtx
      let ka := Kernel.check env lctx ra
      let kb := Kernel.check env lctx rb
      let namesMatch := ra.getAppFn.constName? == rb.getAppFn.constName?
      logInfo m!"[REGULAR] kernelTypes={ka.isOk}/{kb.isOk} sameName={namesMatch}"
      let start ← IO.monoMsNow
      let result ← isDefEq ra rb
      let stop ← IO.monoMsNow
      let kstart ← IO.monoMsNow
      let kres := Kernel.isDefEq env lctx ra rb
      let kstop ← IO.monoMsNow
      let answer := match kres with | .ok x => s!"{x}" | .error _ => "error"
      logInfo m!"[REGULAR] meta={result} ms={stop-start} kernel={answer} kernelMs={kstop-kstart}"
    else
      match a, b with
      | .forallE name dom rest _, .forallE _ _ rest' _ =>
        withLocalDeclD name dom fun x =>
          compare (rest.instantiate1 x) (rest'.instantiate1 x) (n-1)
      | _, _ => throwError "binder mismatch"
  liftTermElabM <| compare info.type checked 10
