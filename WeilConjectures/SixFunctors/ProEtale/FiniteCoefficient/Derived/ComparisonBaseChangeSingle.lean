/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateUnitIso
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFunctor
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStar
public import WeilConjectures.TateTwist.ComparisonSingleNaturality

/-!
# The base change morphism for `Rν_*` on sheaves placed in degree zero

For a morphism of schemes `g : Z ⟶ Y` and an étale sheaf `S` on `Y`, the base change morphism
`Lg^* Rν_* ⟶ Rν_* Lg^*` (`ProEtale.rightDerivedComparisonBaseChange`) at `(ν^* S)[0]` is, through
the identifications `Rν_* ν^* S[0] ≅ S[0]`
(`ProEtale.rightDerivedComparisonLowerStarSingleFunctorIso`) and `Lg^*(S[0]) ≅ (g^* S)[0]`, the
commutation `g^* ν^* ≅ ν^* g^*` of the underived pullbacks
(`ProEtale.comparisonUpperStarUpperStarIso`):
`ProEtale.rightDerivedComparisonBaseChange_app_singleFunctor`.
-/

@[expose] public section

universe u' u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

section Generic

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- On sheaves placed in degree zero, the commutation `D(ν^*) ⋙ Lg^* ≅ Lg^* ⋙ D(ν^*)` is the
commutation `g^* ν^* ≅ ν^* g^*` of the underived pullbacks. -/
lemma derivedComparisonUpperStarUpperStarIso_hom_app_singleFunctor
    (S : Sheaf Y.smallEtaleTopology A) :
    (derivedComparisonUpperStarUpperStarIso A g).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj S) ≫
      D(ν^*(Z)[A]).map ((Etale.singleFunctorCompLeftDerivedUpperStarIso A g).hom.app S) ≫
      ((ν^*(Z)[A]).mapDerivedCategorySingleFunctor 0).hom.app ((Etale.upperStar A g).obj S) =
    L(ProEtale.upperStar A g).map (((ν^*(Y)[A]).mapDerivedCategorySingleFunctor 0).hom.app S) ≫
      (ProEtale.singleFunctorCompLeftDerivedUpperStarIso A g).hom.app (ν^*(Y)[A].obj S) ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((comparisonUpperStarUpperStarIso A g).hom.app S) := by
  have h₁ := Functor.mapDerivedCategoryCompIso_hom_app_singleFunctor (Etale.upperStar A g)
    (ν^*(Z)[A]) S
  have h₂ := Functor.mapDerivedCategoryNatIso_hom_app_singleFunctor
    (comparisonUpperStarUpperStarIso A g) S
  have h₃ := Functor.mapDerivedCategoryCompIso_hom_app_singleFunctor (ν^*(Y)[A])
    (ProEtale.upperStar A g) S
  have hn := (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory A g).hom.naturality
    (((ν^*(Y)[A]).mapDerivedCategorySingleFunctor 0).hom.app S)
  simp only [derivedComparisonUpperStarUpperStarIso,
    Etale.singleFunctorCompLeftDerivedUpperStarIso,
    ProEtale.singleFunctorCompLeftDerivedUpperStarIso,
    Functor.singleFunctorCompLeftDerivedFunctorIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, Category.assoc, Functor.map_comp] at hn ⊢
  erw [← Functor.map_comp_assoc D(ν^*(Z)[A]), Iso.inv_hom_id_app]
  rw [CategoryTheory.Functor.map_id, Category.id_comp, h₁, h₂, ← h₃]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  erw [reassoc_of% hn]

end Generic

variable (Λ : Type (u + 1)) [CommRing Λ] {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- **The base change morphism for `Rν_*` on sheaves placed in degree zero**: through the
identifications `Rν_* (ν^* S)[0] ≅ S[0]` (`rightDerivedComparisonLowerStarSingleFunctorIso`) and
`Lg^*(S[0]) ≅ (g^* S)[0]`, the base change morphism `Lg^* Rν_* ⟶ Rν_* Lg^*` at `(ν^* S)[0]` is
the commutation `g^* ν^* S ≅ ν^* g^* S` of the underived pullbacks. -/
theorem rightDerivedComparisonBaseChange_app_singleFunctor
    (S : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} Λ) g).app
        ((DerivedCategory.singleFunctor _ 0).obj (ν^*(Y)[ModuleCat.{u + 1} Λ].obj S)) ≫
      R(ν_*(Z)[ModuleCat.{u + 1} Λ]).map
        ((ProEtale.singleFunctorCompLeftDerivedUpperStarIso _ g).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map
            ((comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).hom.app S)) ≫
      (rightDerivedComparisonLowerStarSingleFunctorIso Λ Z
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) g).obj S)).hom =
    L(Etale.upperStar (ModuleCat.{u + 1} Λ) g).map
        (rightDerivedComparisonLowerStarSingleFunctorIso Λ Y S).hom ≫
      (Etale.singleFunctorCompLeftDerivedUpperStarIso _ g).hom.app S := by
  have := isIso_derivedComparisonAdjunction_unit_app (ModuleCat.{u + 1} Λ) Y
    ((DerivedCategory.singleFunctor _ 0).obj S) ⟨0, inferInstance⟩
  have := isIso_derivedComparisonAdjunction_unit_app (ModuleCat.{u + 1} Λ) Z
    ((DerivedCategory.singleFunctor _ 0).obj ((Etale.upperStar (ModuleCat.{u + 1} Λ) g).obj S))
    ⟨0, inferInstance⟩
  have h := mateEquiv_inv_app_comp_map_comp_of_unit
    (derivedComparisonAdjunction (ModuleCat.{u + 1} Λ) Y)
    (derivedComparisonAdjunction (ModuleCat.{u + 1} Λ) Z)
    (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g)
    (((ν^*(Y)[ModuleCat.{u + 1} Λ]).mapDerivedCategorySingleFunctor 0).app S)
    (((ν^*(Z)[ModuleCat.{u + 1} Λ]).mapDerivedCategorySingleFunctor 0).app
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) g).obj S))
    ((Etale.singleFunctorCompLeftDerivedUpperStarIso _ g).hom.app S)
    ((ProEtale.singleFunctorCompLeftDerivedUpperStarIso _ g).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).hom.app S))
    (derivedComparisonUpperStarUpperStarIso_hom_app_singleFunctor _ g S)
  simp only [rightDerivedComparisonLowerStarSingleFunctorIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, asIso_inv, Iso.app_inv, Functor.map_comp, Category.assoc] at h ⊢
  exact h

end AlgebraicGeometry.ProEtale
