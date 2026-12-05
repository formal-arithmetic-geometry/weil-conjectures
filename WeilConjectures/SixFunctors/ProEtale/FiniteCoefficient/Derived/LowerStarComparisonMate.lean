/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PlusBaseChangeMate
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStar
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStarCoherence
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriekComparison

/-!
# The comparison of derived direct images is a mate

For a quasi-compact quasi-separated morphism `g : Z ⟶ Y`, the comparison
`Rg_*^{proét} ∘ ν_Z^* ≅ ν_Y^* ∘ Rg_*^{ét}` on bounded below complexes
(`AlgebraicGeometry.ProEtale.rightDerivedLowerStarComparisonIso`) is inverse to the mate, under the
derived adjunctions `Lg^* ⊣ Rg_*`, of the commutation `ν_Y^* ⋙ Lg^* ≅ Lg^* ⋙ ν_Z^*`
(`AlgebraicGeometry.ProEtale.derivedComparisonUpperStarUpperStarIso`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

section

variable (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- The base change morphism `ν_Y^* g_* ⟶ g_* ν_Z^*` is the mate, under the adjunctions
`g^* ⊣ g_*`, of the commutation `ν_Y^* ⋙ g^*_{proét} ≅ g^*_{ét} ⋙ ν_Z^*`: both are mates of the
identification `ν_* g_* ≅ g_* ν_*` (`CategoryTheory.iterated_mateEquiv_conjugateEquiv`). -/
lemma mateEquiv_comparisonUpperStarUpperStarIso_hom :
    mateEquiv (Etale.upperStarLowerStarAdjunction A g)
        (ProEtale.upperStarLowerStarAdjunction A g)
        (TwoSquare.mk _ _ _ _ (comparisonUpperStarUpperStarIso A g).hom) =
      lowerStarComparisonUpperStarBaseChange g A := by
  rw [lowerStarComparisonUpperStarBaseChange, Equiv.eq_symm_apply,
    iterated_mateEquiv_conjugateEquiv, lowerStarCompComparisonLowerStarIso_eq,
    comparisonUpperStarUpperStarIso]
  exact congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply _)

variable [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]

/-- The mate, under the derived adjunctions `Lg^* ⊣ Rg_*`, of the commutation
`D(ν_Y^*) ⋙ Lg^* ≅ Lg^* ⋙ D(ν_Z^*)` is the derived base change morphism of the commutation
`ν_Y^* ⋙ g^* ≅ g^* ⋙ ν_Z^*` of the underived functors. -/
lemma mateEquiv_derivedComparisonUpperStarUpperStarIso_hom :
    mateEquiv (Etale.derivedUpperStarLowerStarAdjunction A g)
        (derivedUpperStarLowerStarAdjunction A g)
        (derivedComparisonUpperStarUpperStarIso A g).hom =
      (Etale.upperStarLowerStarAdjunction A g).derivedBaseChange
        (ProEtale.upperStarLowerStarAdjunction A g) (comparisonUpperStarUpperStarIso A g) := by
  rw [Etale.derivedUpperStarLowerStarAdjunction, derivedUpperStarLowerStarAdjunction,
    Adjunction.derivedAdjunction_eq_ofNatIsoLeft, Adjunction.derivedAdjunction_eq_ofNatIsoLeft,
    mateEquiv_ofNatIsoLeft, mateEquiv_ofNatIsoLeft_right, Adjunction.derivedBaseChange]
  congr 1
  ext K
  simp [derivedComparisonUpperStarUpperStarIso, leftDerivedUpperStarIsoMapDerivedCategory,
    Etale.leftDerivedUpperStarIsoMapDerivedCategory]

end

variable (Λ : Type (u + 1)) [CommRing Λ] {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- **The comparison of derived direct images is a mate.** On a bounded below complex `N`, the
inverse of the comparison `Rg_*^{proét} (ν_Z^* N) ≅ ν_Y^* (Rg_*^{ét} N)` is the mate, under the
derived adjunctions `Lg^* ⊣ Rg_*`, of the commutation `ν_Y^* ⋙ Lg^* ≅ Lg^* ⋙ ν_Z^*`. -/
theorem rightDerivedLowerStarComparisonIso_inv_app [QuasiCompact g] [QuasiSeparated g]
    (N : DerivedCategory.Plus (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerStarComparisonIso (ModuleCat.{u + 1} Λ) g).inv.app N =
      (mateEquiv (Etale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
        (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).hom).app N.obj := by
  have h := (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
    |>.ι_map_rightDerivedFunctorPlusBaseChange_mateEquiv_app
      (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
      (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g) N
  rw [mateEquiv_comparisonUpperStarUpperStarIso_hom] at h
  rw [mateEquiv_derivedComparisonUpperStarUpperStarIso_hom]
  simp only [rightDerivedLowerStarComparisonIso, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv, Iso.symm_inv,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, rightDerivedLowerStarComparisonPlusIso_hom]
  erw [h]
  simp only [Functor.mapDerivedCategoryPlusCompatibility, Iso.refl_inv, Iso.refl_hom,
    NatTrans.id_app]
  erw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  rfl

end AlgebraicGeometry.ProEtale
