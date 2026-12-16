/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategorySquareUnit
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategoryUnitSingle
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.UpperStarMon.UnitCounit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarDerived
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarUnit

/-!
# The derived finite-coefficient comparison, the pullbacks and the unit comparisons

For a morphism of schemes `f : X ⟶ Y` and a finite discrete ring `T`, the commutation
`Lf^* ⋙ D(Φ_X) ≅ D(Φ_Y) ⋙ Lf^*` of the derived finite-coefficient comparison with the derived
pullbacks (`ProEtale.leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso`) is compatible
with the unit comparisons
(`ProEtale.leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_unit_comp`). This
follows from its underived version
`ProEtale.upperStarFiniteCoefficientModEquivalenceIso_hom_app_unit_comp`, all unit comparisons
being computed through the counits of the derived functors
(`CategoryTheory.Functor.leftDerivedFunctorMapDerivedCategorySquareIso_hom_app_unit_comp`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open _root_.DerivedCategory

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (T : Type) [TopologicalSpace T] [CommRing T]
  [IsTopologicalRing T] [DiscreteTopology T] [Finite T]

variable (X) in
/-- The unit comparison `D(Φ_X) Λ ≅ Λ` of the derived finite-coefficient comparison is the
comparison `D(Φ_X) ∘ Qh ≅ Qh ∘ K(Φ_X)` at the unit followed by the morphism induced by the
unit comparison `Φ_X Λ ≅ Λ`. -/
lemma finiteCoefficientDerivedEquivalenceUnitIso_hom_eq :
    (finiteCoefficientDerivedEquivalenceUnitIso X T).hom =
      (finiteCoefficientModEquivalence X T).functor.mapDerivedCategoryFactorsh.hom.app _ ≫
        Qh.map (Functor.mapHomotopyCategorySingleHom (finiteCoefficientModEquivalence X T).functor
          (finiteCoefficientModEquivalenceUnitIso X T).hom) :=
  Functor.mapDerivedCategoryObjUnitIso_hom_eq_singleHom _ _

/-- **The derived finite-coefficient comparison commutes with the derived pullbacks compatibly
with the units**: `Lf^* ⋙ D(Φ_X) ≅ D(Φ_Y) ⋙ Lf^*` carries the composite
`D(Φ_X)(Lf^* T̲_Y) ⟶ D(Φ_X)(T̲_X) ⟶ T_X` of the unit comparisons to
`Lf^*(D(Φ_Y) T̲_Y) ⟶ Lf^* T_Y ⟶ T_X`. -/
theorem leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_unit_comp :
    (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).hom.app (𝟙_ _) ≫
        L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map
          (finiteCoefficientDerivedEquivalenceUnitIso Y T).hom ≫
        (ProEtale.leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).hom =
      (finiteCoefficientDerivedEquivalence X T).functor.map
          (CondensedRing.leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj T) f).hom ≫
        (finiteCoefficientDerivedEquivalenceUnitIso X T).hom :=
  Functor.leftDerivedFunctorMapDerivedCategorySquareIso_hom_app_unit_comp
    (upperStarFiniteCoefficientModEquivalenceIso f T)
    (Functor.Monoidal.εIso (CondensedRing.upperStar (Profinite.continuousMapRingObj T) f)).inv
    (finiteCoefficientModEquivalenceUnitIso X T).hom
    (finiteCoefficientModEquivalenceUnitIso Y T).hom
    (Functor.Monoidal.εIso (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f)).inv
    (upperStarFiniteCoefficientModEquivalenceIso_hom_app_unit_comp f T)
    (CondensedRing.leftDerivedUpperStarUnitIso_hom_eq _ _)
    (finiteCoefficientDerivedEquivalenceUnitIso_hom_eq X T)
    (finiteCoefficientDerivedEquivalenceUnitIso_hom_eq Y T)
    (leftDerivedUpperStarUnitIso_hom_eq _ _)

end AlgebraicGeometry.ProEtale
