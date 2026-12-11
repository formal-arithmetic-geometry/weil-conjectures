/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Products
public import WeilConjectures.CategoryTheory.RingedSiteModulesGrothendieckOfUniverses
public import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution
public import WeilConjectures.CategoryTheory.Triangulated.HomotopyLimit
public import WeilConjectures.AlgebraicGeometry.ProEtaleProductsExact
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.Grp.AB

/-!
# Unbounded derived sections and direct images of modules over a sheaf of rings

Let `𝓡` be a sheaf of rings on `X_proét`, `U` an object of `X_proét` and `f : X ⟶ Y` a morphism
of schemes. Sheaves of `𝓡`-modules form a Grothendieck abelian category, so every complex has a
K-injective resolution and the total right derived functors on the *unbounded* derived categories
exist:

* `AlgebraicGeometry.ProEtale.Modules.rightDerivedSections 𝓡 U : D(X_proét, 𝓡) ⥤ D(Ab)`, the
  derived sections `RΓ(U, -)`;
* `AlgebraicGeometry.ProEtale.Modules.rightDerivedLowerStar 𝓡 f :
  D(X_proét, 𝓡) ⥤ D(Y_proét, f_* 𝓡)`, the derived direct image `Rf_*`.

Both preserve products and derived inverse limits of towers (for example
`AlgebraicGeometry.ProEtale.Modules.isHomotopyLimit_rightDerivedSections_mapCone`).
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Pretriangulated

namespace AlgebraicGeometry.ProEtale.Modules

open Scheme

variable {X Y : Scheme.{u}} (𝓡 : Sheaf (ProEt.topology X) RingCat.{u + 1})

/-- The sections `Γ(U, -)` over an object `U` of `X_proét` of sheaves of `𝓡`-modules, as
abelian groups. -/
noncomputable def sections (U : X.ProEt) : SheafOfModules.{u + 1} 𝓡 ⥤ Ab.{u + 1} :=
  SheafOfModules.evaluation 𝓡 (op U) ⋙ forget₂ _ Ab.{u + 1}

/-- The direct image `f_*` from sheaves of `𝓡`-modules on `X_proét` to sheaves of
`f_* 𝓡`-modules on `Y_proét`. -/
noncomputable def lowerStar (f : X ⟶ Y) :
    SheafOfModules.{u + 1} 𝓡 ⥤ SheafOfModules.{u + 1} ((f)_*[RingCat.{u + 1}].obj 𝓡) :=
  SheafOfModules.pushforward.{u + 1} (F := MorphismProperty.Over.pullback @WeaklyEtale ⊤ f) (𝟙 _)

instance additive_sections (U : X.ProEt) : (sections 𝓡 U).Additive where
  map_add := rfl

instance additive_lowerStar (f : X ⟶ Y) : (lowerStar 𝓡 f).Additive where
  map_add := rfl

instance preservesLimitsOfShape_sections (U : X.ProEt) (J : Type (u + 1)) :
    PreservesLimitsOfShape (Discrete J) (sections 𝓡 U) := by
  dsimp only [sections]
  infer_instance

instance preservesLimitsOfShape_lowerStar (f : X ⟶ Y) (J : Type (u + 1)) :
    PreservesLimitsOfShape (Discrete J) (lowerStar 𝓡 f) := by
  have : PreservesLimitsOfShape (Discrete J)
      (lowerStar 𝓡 f ⋙ SheafOfModules.forget _) := by
    change PreservesLimitsOfShape _ (SheafOfModules.forget 𝓡 ⋙ PresheafOfModules.pushforward _)
    have := PresheafOfModules.isRightAdjoint_pushforward_of_asSmall
      (MorphismProperty.Over.pullback @WeaklyEtale ⊤ f) 𝓡.obj ((f)_*[RingCat.{u + 1}].obj 𝓡).obj
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (SheafOfModules.forget _)

instance isGrothendieckAbelian (R : Sheaf (ProEt.topology Y) RingCat.{u + 1}) :
    IsGrothendieckAbelian.{u + 1} (SheafOfModules.{u + 1} R) :=
  SheafOfModules.isGrothendieckAbelianOfUniverses.{u + 1, u, u + 1, 0} _ R

instance hasExactLimitsOfShape_discrete (R : Sheaf (ProEt.topology Y) RingCat.{u + 1})
    (J : Type (u + 1)) : HasExactLimitsOfShape (Discrete J) (SheafOfModules.{u + 1} R) :=
  ProEt.products_exact.{u, u + 1, u + 1} Y R J

variable [HasDerivedCategory (SheafOfModules.{u + 1} 𝓡)] [HasDerivedCategory Ab.{u + 1}]

/-- The derived sections `RΓ(U, -) : D(X_proét, 𝓡) ⥤ D(Ab)` on the unbounded derived category
of sheaves of `𝓡`-modules, the total right derived functor of `Γ(U, -)` computed by K-injective
resolutions. -/
noncomputable abbrev rightDerivedSections (U : X.ProEt) :
    DerivedCategory (SheafOfModules.{u + 1} 𝓡) ⥤ DerivedCategory Ab.{u + 1} :=
  (sections 𝓡 U).rightDerivedFunctor

/-- The derived direct image `Rf_* : D(X_proét, 𝓡) ⥤ D(Y_proét, f_* 𝓡)` on the unbounded
derived categories, the total right derived functor of `f_*` computed by K-injective
resolutions. -/
noncomputable abbrev rightDerivedLowerStar (f : X ⟶ Y)
    [HasDerivedCategory (SheafOfModules.{u + 1} ((f)_*[RingCat.{u + 1}].obj 𝓡))] :
    DerivedCategory (SheafOfModules.{u + 1} 𝓡) ⥤
      DerivedCategory (SheafOfModules.{u + 1} ((f)_*[RingCat.{u + 1}].obj 𝓡)) :=
  (lowerStar 𝓡 f).rightDerivedFunctor

instance preservesLimitsOfShape_discrete_rightDerivedSections (U : X.ProEt) (J : Type (u + 1)) :
    PreservesLimitsOfShape (Discrete J) (rightDerivedSections 𝓡 U) :=
  (sections 𝓡 U).preservesLimitsOfShape_discrete_rightDerivedFunctor

instance preservesLimitsOfShape_discrete_rightDerivedLowerStar (f : X ⟶ Y)
    [HasDerivedCategory (SheafOfModules.{u + 1} ((f)_*[RingCat.{u + 1}].obj 𝓡))]
    (J : Type (u + 1)) : PreservesLimitsOfShape (Discrete J) (rightDerivedLowerStar 𝓡 f) :=
  (lowerStar 𝓡 f).preservesLimitsOfShape_discrete_rightDerivedFunctor

/-- The derived sections `RΓ(U, -)` send a homotopy limit cone of a tower to a homotopy limit
cone. -/
theorem isHomotopyLimit_rightDerivedSections_mapCone (U : X.ProEt)
    {K : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u + 1} 𝓡)} {c : Cone K}
    (hc : IsHomotopyLimit c) : IsHomotopyLimit ((rightDerivedSections 𝓡 U).mapCone c) := by
  have : PreservesLimitsOfShape (Discrete ℕ) (rightDerivedSections 𝓡 U) :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u + 1}) _
  exact hc.map _

omit [HasDerivedCategory Ab.{u + 1}] in
/-- The derived direct image `Rf_*` sends a homotopy limit cone of a tower to a homotopy limit
cone. -/
theorem isHomotopyLimit_rightDerivedLowerStar_mapCone (f : X ⟶ Y)
    [HasDerivedCategory (SheafOfModules.{u + 1} ((f)_*[RingCat.{u + 1}].obj 𝓡))]
    {K : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u + 1} 𝓡)} {c : Cone K}
    (hc : IsHomotopyLimit c) : IsHomotopyLimit ((rightDerivedLowerStar 𝓡 f).mapCone c) := by
  have : PreservesLimitsOfShape (Discrete ℕ) (rightDerivedLowerStar 𝓡 f) :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u + 1}) _
  exact hc.map _

/-- The derived sections `RΓ(U, -)` and the derived direct image `Rf_*` preserve products and
send a homotopy limit cone of a tower, whose point is the derived limit `R lim Kₙ`, to a homotopy
limit cone. -/
theorem rightDerived_preserve_products_and_derivedLimits (U : X.ProEt) (f : X ⟶ Y)
    [HasDerivedCategory (SheafOfModules.{u + 1} ((f)_*[RingCat.{u + 1}].obj 𝓡))] :
    (∀ J : Type (u + 1), PreservesLimitsOfShape (Discrete J) (rightDerivedSections 𝓡 U)) ∧
      (∀ J : Type (u + 1), PreservesLimitsOfShape (Discrete J) (rightDerivedLowerStar 𝓡 f)) ∧
      (∀ {K : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u + 1} 𝓡)} {c : Cone K},
        IsHomotopyLimit c → IsHomotopyLimit ((rightDerivedSections 𝓡 U).mapCone c)) ∧
      (∀ {K : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u + 1} 𝓡)} {c : Cone K},
        IsHomotopyLimit c → IsHomotopyLimit ((rightDerivedLowerStar 𝓡 f).mapCone c)) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    isHomotopyLimit_rightDerivedSections_mapCone 𝓡 U,
    isHomotopyLimit_rightDerivedLowerStar_mapCone 𝓡 f⟩

end AlgebraicGeometry.ProEtale.Modules
