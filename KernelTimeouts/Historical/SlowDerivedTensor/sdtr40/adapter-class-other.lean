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
elab "r40OtherK" : term => do
  let refEnv ← importModules
    #[{ module := `WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory }] {} 0
  let some info := refEnv.find? `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor
    | throwError "missing baseline adapter declaration"
  let xs := (← getLCtx).getFVars
  unless xs.size == 9 do throwError "expected 9 prior binders, got {xs.size}"
  let mut ty := info.type
  let mut value := info.value! true
  for x in xs do
    match ty, value with
    | .forallE _ _ tyBody _, .lam _ _ valBody _ =>
      ty := tyBody.instantiate1 x
      value := valBody.instantiate1 x
    | _, _ => throwError "baseline adapter telescope mismatch"
  let .forallE _ classDomain _ _ := ty
    | throwError "missing baseline class domain"
  let k ← withLocalDeclD `r40Class classDomain fun h => do
    let .lam _ _ valBody _ := value
      | throwError "missing baseline class lambda"
    let bridge := (valBody.instantiate1 h).getAppArgs[1]!
    let inferred ← inferType bridge
    let k := inferred.getAppArgs[11]!.getAppArgs[5]!.getAppArgs[2]!
    if k.containsFVar h.fvarId! then throwError "bridge K depends on class proof"
    return k
  check k
  logInfo m!"[CLASS-C2] transported bridge K={k.getAppFn.constName?} prior-binders={xs.size}"
  return k

section

variable [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C] [BraidedCategory C]
  [@Functor.HasDerivedMonoidalCategory
    (HomotopyCategory C (ComplexShape.up ℤ)) (DerivedCategory C)
    _ _ r40OtherK Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ _]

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
  let rec body : Lean.Expr → Lean.Expr
    | .forallE _ _ b _ => body b
    | e => e
  let oldProp := body old.type
  let nowProp := body now.type
  let oldK := oldProp.getAppArgs[11]!.getAppArgs[5]!.getAppArgs[2]!
  let nowK := nowProp.getAppArgs[11]!.getAppArgs[5]!.getAppArgs[2]!
  let oldD := oldProp.getAppArgs[10]!.getAppArgs[2]!
  let nowD := nowProp.getAppArgs[10]!.getAppArgs[2]!
  logInfo m!"[CLASS-C2] adapter type-eq={old.type == now.type} value-eq={old.value! true == now.value! true} sourceK-old={oldK.getAppFn.constName?} sourceK-now={nowK.getAppFn.constName?} sourceK-eq={oldK == nowK} targetD-old={oldD.getAppFn.constName?} targetD-now={nowD.getAppFn.constName?} targetD-eq={oldD == nowD}"
  IO.FS.writeFile "../captures/adapter-class-other-type.raw" (repr now.type).pretty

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
