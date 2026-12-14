/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.PasteUnitSquares
public import WeilConjectures.PoincareDuality.Biduality.EtaleReductionDualizingUnit
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonBaseChangeUnit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionProperLowerStar
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarCoherence
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarDerivedUnit

/-!
# The reduction comparison of the pullback and the unit comparisons

For a morphism `f : X ⟶ Y` of schemes over `k` and a level `n`, the comparison
`υ_f : red_n ∘ Lf^* ≅ Lf^* ∘ red_n` of the reduction `red_n` modulo `ℓⁿ` with the derived pullbacks
(`ProEtale.CondensedRing.etaleReductionUpperStarIso`) is compatible with the unit comparisons:
it carries `red_n(Lf^* 𝒪_E ≅ 𝒪_E)` followed by `red_n 𝒪_E ≅ Λ_X`
(`ProEtale.CondensedRing.etaleReductionUnitIso`) to `Lf^*(red_n 𝒪_E ≅ Λ_Y)` followed by
`Lf^* Λ ≅ Λ` (`ProEtale.CondensedRing.etaleReduction_map_εIso_inv_comp_etaleReductionUnitIso_hom`).

The reduction is the composite of the derived extension of scalars `𝒪_E ⊗ᴸ -` to `𝒪_E/ℓⁿ`, the
derived finite-coefficient comparison `Φ` and `Rν_*`; each of them commutes with the pullbacks
compatibly with the units:
* `ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso_hom_app_unit`;
* `ProEtale.leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_unit_comp`;
* `ProEtale.rightDerivedComparisonBaseChange_app_unit_comp`,
and these three squares paste (`CategoryTheory.comp_map_comp_eq_of_unit_comp`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Functor CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (f : X ⟶ Y)

/-- **The reduction comparison of the pullback is compatible with the unit comparisons**: `υ_f`
carries `red_n(Lf^* 𝒪_E ≅ 𝒪_E)` followed by `red_n 𝒪_E ≅ Λ_X` to `Lf^*(red_n 𝒪_E ≅ Λ_Y)` followed
by `Lf^* Λ ≅ Λ`. -/
theorem etaleReduction_map_εIso_inv_comp_etaleReductionUnitIso_hom :
    (etaleReduction ℓ E n X).map (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f)).inv ≫
      (etaleReductionUnitIso ℓ E n X).hom =
    (etaleReductionUpperStarIso ℓ E n f).hom.app (𝟙_ _) ≫
      (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)).map
        (etaleReductionUnitIso ℓ E n Y).hom ≫
      (Etale.leftDerivedUpperStarUnitIso _ f.left).hom := by
  rw [← cancel_epi ((etaleReductionUpperStarIso ℓ E n f).inv.app (𝟙_ _)), Iso.inv_hom_id_app_assoc,
    etaleReductionUpperStarIso_inv_app, finiteEtaleReadingUpperStarIso_inv_app]
  have key := comp_map_comp_eq_of_unit_comp
    (integersModPowReductionUpperStarIso ℓ E n f.left)
    (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f.left
      (PadicAlgCl.integersModPow ℓ E n))
    (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)
    _ _ _ _ _ _ _ _ _ _
    (derivedUpperStarExtendScalarsIso_hom_app_unit
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) f.left)
    (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_unit_comp f.left
      (PadicAlgCl.integersModPow ℓ E n))
    (rightDerivedComparisonBaseChange_app_unit_comp (integersModPowCoeff.{u} ℓ E n) f.left)
  simp only [etaleReductionUnitIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.εIso_inv, Functor.map_comp, Category.assoc] at key ⊢
  have e₁ : ∀ M, (boundedConstructibleUpperStarCompatibility (Profinite.integersModPowRingObj ℓ E n)
      ℓ f).inv.app M = 𝟙 _ := fun _ ↦ rfl
  have e₂ : ∀ (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] M,
      ((boundedConstructibleIntegersModPowReductionCompatibility Z.left ℓ E n).app M).hom = 𝟙 _ :=
    fun _ _ _ _ _ ↦ rfl
  simp only [e₁, e₂, finiteEtaleReading, etaleReduction, Functor.comp_map, ObjectProperty.ι_map,
    Functor.OplaxMonoidal.comp_η,
    boundedConstructibleUpperStarIntegersModPowReductionIso_inv_app_hom]
  have e₃ : ∀ (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom], Functor.OplaxMonoidal.η
        (boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Z.left)).ι =
        𝟙 _ := fun _ _ _ _ ↦ rfl
  have e₄ : ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).map
      (Functor.OplaxMonoidal.η
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f))).hom =
      L(Mod.extendScalars (integersModPowReduction X.left ℓ E n)).map
        (leftDerivedUpperStarUnitIso (Profinite.padicIntegersRingObj ℓ E) f.left).hom := rfl
  rw [e₃, e₃, e₄]
  repeat (first | erw [CategoryTheory.Functor.map_id] | erw [Category.id_comp])
  refine Eq.trans ?_ (key.trans ?_) <;> rfl

end AlgebraicGeometry.ProEtale.CondensedRing
