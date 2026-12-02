/-
Copyright (c) 2025 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import WeilConjectures.FromJoel.Algebra.Homology.HomotopyCategory.Monoidal
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat

/-!
# The derived category is monoidal

Migrated from `Mathlib/Algebra/Homology/DerivedCategory/Monoidal.lean`
on the branch `jriou_localization` of Joël Riou's mathlib fork
(leanprover-community/mathlib4#25848), adapted to mathlib `v4.33.1`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

universe w v u

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

namespace DerivedCategory

open Lean Elab Command Meta

private partial def r40TypeBody : Lean.Expr → Lean.Expr
  | .forallE _ _ body _ => r40TypeBody body
  | e => e

private def r40Record (label : String) (stx : Syntax) (xs : Array Expr)
    (baselineK baselineD binderK : Expr) : TermElabM Expr := do
  let e ← Term.elabType stx
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if (← MonadLog.hasErrors) then throwError "C2 elaboration logged errors"
  unless e.getAppNumArgs == 21 do throwError "C2 expected proposition application, got {e.getAppNumArgs} arguments"
  check e
  let target := e.getAppArgs[10]!
  let source := e.getAppArgs[11]!
  let mu := e.getAppArgs[14]!
  let d := target.getAppArgs[2]!
  let k := source.getAppArgs[5]!.getAppArgs[2]!
  logInfo m!"[C2] {label} D={d.getAppFn.constName?} K={k.getAppFn.constName?} mu-K={mu.getAppArgs[2]!.getAppFn.constName?} mu-D={mu.getAppArgs[5]!.getAppFn.constName?} K-eq-mu={k == mu.getAppArgs[2]!} D-eq-mu={d == mu.getAppArgs[5]!}"
  logInfo m!"[C2-EQ] {label} sourceK=baseline:{k == baselineK},binder:{k == binderK}; targetD=baseline:{d == baselineD}; muK=baseline:{mu.getAppArgs[2]! == baselineK}; muD=baseline:{mu.getAppArgs[5]! == baselineD}"
  IO.FS.writeFile s!"../captures/bridge-c2-{label}-prop.raw" (repr e).pretty
  Term.levelMVarToParam (← mkForallFVars xs e)

private def r40Probe (mode : Nat) : CommandElabM Unit := do
  let refEnv ← liftIO <| importModules
    #[{ module := `WeilConjectures.FromJoel.Algebra.Homology.DerivedCategory.Monoidal }] {} 0
  let some info := refEnv.find? `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso
    | throwError "missing baseline bridge declaration"
  let prop := r40TypeBody info.type
  let dRaw := prop.getAppArgs[10]!.getAppArgs[2]!
  let kRaw := prop.getAppArgs[11]!.getAppArgs[5]!.getAppArgs[2]!
  let closed ← runTermElabM fun xs => do
    let d := dRaw.instantiateRev xs
    let k := kRaw.instantiateRev xs
    let binderType ← instantiateMVars (← inferType xs[10]!)
    let binderK := binderType.getAppArgs[4]!
    logInfo m!"[C2] mode={mode} binder-count={xs.size} fixed-D={d.getAppFn.constName?} fixed-K={k.getAppFn.constName?}"
    match mode with
    | 0 => Term.elabToSyntax (fun _ => pure d) fun ds => do
        let stx ← `(term| ((@curriedTensor (DerivedCategory C) _ $ds).IsLeftDerivedFunctor₂
          (Functor.LaxMonoidal.μNatTrans Qh)
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
        r40Record "target-d" stx xs k d binderK
    | 1 => Term.elabToSyntax (fun _ => pure k) fun ks => do
        let stx ← `(term| ((curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
          (@Functor.LaxMonoidal.μNatTrans
            (HomotopyCategory C (ComplexShape.up ℤ)) _ $ks
            (DerivedCategory C) _ _ Qh _)
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
        r40Record "mu-k" stx xs k d binderK
    | 2 => Term.elabToSyntax (fun _ => pure d) fun ds => do
        let stx ← `(term| ((curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
          (@Functor.LaxMonoidal.μNatTrans
            (HomotopyCategory C (ComplexShape.up ℤ)) _ _
            (DerivedCategory C) _ $ds Qh _)
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
        r40Record "mu-d" stx xs k d binderK
    | _ => Term.elabToSyntax (fun _ => pure k) fun ks =>
        Term.elabToSyntax (fun _ => pure d) fun ds => do
          let stx ← `(term| ((curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
            (@Functor.LaxMonoidal.μNatTrans
              (HomotopyCategory C (ComplexShape.up ℤ)) _ $ks
              (DerivedCategory C) _ $ds Qh _)
            (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
            (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
          r40Record "mu-both" stx xs k d binderK
  let decl := Declaration.axiomDecl {
    name := Name.mkSimple s!"r40BridgeControl{mode}"
    levelParams := info.levelParams
    type := closed
    isUnsafe := false
  }
  withoutModifyingEnv <| liftCoreM <| addDecl decl
  logInfo m!"[C2-KERNEL] bridge mode={mode} checked"

variable [Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

noncomputable instance instMonoidalCategory : MonoidalCategory (DerivedCategory C) :=
  inferInstanceAs (MonoidalCategory (DerivedMonoidal Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))

noncomputable instance : (Qh (C := C)).LaxMonoidal :=
  inferInstanceAs (toDerivedMonoidal Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))).LaxMonoidal

set_option trace.Meta.synthInstance true in
run_cmd r40Probe 0
set_option trace.Meta.synthInstance true in
run_cmd r40Probe 1
set_option trace.Meta.synthInstance true in
run_cmd r40Probe 2
set_option trace.Meta.synthInstance true in
run_cmd r40Probe 3

instance : (curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
    (Functor.LaxMonoidal.μNatTrans Qh) (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) :=
  inferInstanceAs ((curriedTensor (DerivedMonoidal Qh (HomotopyCategory.quasiIso C
    (ComplexShape.up ℤ)))).IsLeftDerivedFunctor₂
    (Functor.LaxMonoidal.μNatTrans (toDerivedMonoidal Qh
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))

noncomputable instance instLaxMonoidalQ : (Q (C := C)).LaxMonoidal :=
  Functor.LaxMonoidal.ofIso (quotientCompQhIso C)

end DerivedCategory
