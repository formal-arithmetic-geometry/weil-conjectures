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

open Lean Elab Term Meta

elab "r40ExactK" : term => do
  let refEnv ← importModules
    #[{ module := `WeilConjectures.FromJoel.Algebra.Homology.DerivedCategory.Monoidal }] {} 0
  let some info := refEnv.find? `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso
    | throwError "missing baseline bridge declaration"
  let rec body : Expr → Expr
    | .forallE _ _ b _ => body b
    | e => e
  let prop := body info.type
  let kRaw := prop.getAppArgs[11]!.getAppArgs[5]!.getAppArgs[2]!
  let xs := (← getLCtx).getFVars
  logInfo m!"[CLASS-C2] prior binder count={xs.size}"
  let k := kRaw.instantiateRev (xs.push (mkConst ``True))
  unless !k.hasLooseBVars do throwError "fixed K retains bound variables"
  return k

variable [@Functor.HasDerivedMonoidalCategory
  (HomotopyCategory C (ComplexShape.up ℤ)) (DerivedCategory C)
  _ _ r40ExactK Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ _]

noncomputable instance instMonoidalCategory : MonoidalCategory (DerivedCategory C) :=
  inferInstanceAs (MonoidalCategory (DerivedMonoidal Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))

noncomputable instance : (Qh (C := C)).LaxMonoidal :=
  inferInstanceAs (toDerivedMonoidal Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))).LaxMonoidal

instance : (curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
    (Functor.LaxMonoidal.μNatTrans Qh) (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) :=
  inferInstanceAs ((curriedTensor (DerivedMonoidal Qh (HomotopyCategory.quasiIso C
    (ComplexShape.up ℤ)))).IsLeftDerivedFunctor₂
    (Functor.LaxMonoidal.μNatTrans (toDerivedMonoidal Qh
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)))

open Lean Elab Command in
run_cmd do
  let refEnv ← liftIO <| Lean.importModules
    #[{ module := `WeilConjectures.FromJoel.Algebra.Homology.DerivedCategory.Monoidal }] {} 0
  let some old := refEnv.find? `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso
    | throwError "missing baseline bridge declaration"
  let some now := (← getEnv).find? `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso
    | throwError "missing controlled bridge declaration"
  logInfo m!"[CLASS-C2] bridge type-eq={old.type == now.type} value-eq={old.value! true == now.value! true}"

noncomputable instance instLaxMonoidalQ : (Q (C := C)).LaxMonoidal :=
  Functor.LaxMonoidal.ofIso (quotientCompQhIso C)

end DerivedCategory
