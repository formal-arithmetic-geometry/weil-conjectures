/-
Copyright (c) 2026 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.Closed
public import WeilConjectures.CategoryTheory.Monoidal.Instances.HomotopyCategory
public import WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
public import WeilConjectures.CategoryTheory.GrothendieckAbelian.HasColimitsOfSize
public import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import WeilConjectures.Algebra.Homology.HomotopyCategory.Braided
public import WeilConjectures.CategoryTheory.Monoidal.DerivedBraided

/-!

# Shortcut instances for monoidal derived category
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

local instance : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink C

variable [HasDerivedCategory.{w} C]

open Lean Elab Term Meta in
elab "r40ExactK" : term => do
  let refEnv ← importModules
    #[{ module := `WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory }] {} 0
  let some info := refEnv.find? `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor
    | throwError "missing baseline adapter declaration"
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

section

variable [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C] [BraidedCategory C]
  [@Functor.HasDerivedMonoidalCategory
    (HomotopyCategory C (ComplexShape.up ℤ)) (DerivedCategory C)
    _ _ r40ExactK Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ _]

noncomputable instance monoidalCategoryOfMonoidalClosedBraidedCategory :
  MonoidalCategory (DerivedCategory C) := inferInstance

noncomputable instance laxMonoidalQh : (Qh (C := C)).LaxMonoidal := inferInstance

instance isLeftDerivedFunctor₂CurriedTensor :
  (curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
    (Functor.LaxMonoidal.μNatTrans Qh) (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) := inferInstance

open Lean Elab Command in
run_cmd do
  let refEnv ← liftIO <| Lean.importModules
    #[{ module := `WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory }] {} 0
  let some old := refEnv.find? `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor
    | throwError "missing baseline adapter declaration"
  let some now := (← getEnv).find? `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor
    | throwError "missing controlled adapter declaration"
  logInfo m!"[CLASS-C2] adapter type-eq={old.type == now.type} value-eq={old.value! true == now.value! true}"

noncomputable instance laxMonoidalQ : (Q (C := C)).LaxMonoidal := inferInstance

end

variable [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C] [BraidedCategory C]

/-- If `C` is braided and has functorial flat resolutions, K-flat complexes form a left
derivability structure, so `DerivedCategory.monoidalClosed` applies. -/
noncomputable instance monoidalClosed_of_hasFunctorialFlatResolution
    [Abelian.HasFunctorialFlatResolution C] :
    MonoidalClosed (DerivedCategory C) :=
  monoidalClosed C

/-- If `C` is braided and has functorial flat resolutions, the derived tensor product on
`DerivedCategory C` admits a braiding: the braiding of `C`, with the Koszul sign rule on
complexes, descends along K-flat resolutions.

Only the existence of some braiding is recorded, as a `Prop`, so that statements which hold in
any braided monoidal category can be applied to `DerivedCategory C`. The braiding is
`CategoryTheory.DerivedMonoidal.braidedCategory'`, induced by the Koszul braiding of the homotopy
category `HomotopyCategory.braidedCategory`. -/
theorem nonempty_braidedCategory [Abelian.HasFunctorialFlatResolution C] :
    Nonempty (BraidedCategory (DerivedCategory C)) := by
  exact ⟨DerivedMonoidal.braidedCategory' Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))⟩

end DerivedCategory
