/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.UnitOfCounit
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategoryUnit
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientComparison
public import WeilConjectures.SixFunctors.ProEtale.ScalarExtensionComparisonUpperStar

/-!
# The commutation of `ν^*` with the derived extension of scalars and the units

Let `φ : Λ →+* Λ'` be a surjective morphism of commutative rings with principal kernel and
`Ψ = - ⊗ᴸ_Λ Λ'` the derived extensions of scalars of étale and pro-étale sheaves. This file
prepares the compatibility of the commutation `Ψ ν^* ≅ ν^* Ψ`
(`AlgebraicGeometry.ProEtale.comparisonUpperStarDerivedExtendScalarsIso`) with the unit
comparisons `Ψ Λ ≅ Λ'`, to be computed through the counits of the left derived functors
(`CategoryTheory.Functor.app_unit_comp_map_comp_eq_of_counit`):

* the isomorphism `ν^*(Λ' ⊗_Λ -) ≅ Λ' ⊗_Λ ν^*(-)` of sheaves is compatible with the unit
  comparisons, being monoidal
  (`ProEtale.comparisonUpperStarCompExtendScalarsIso_inv_app_unit_comp_η`), and so
  is the induced isomorphism on homotopy categories
  (`comparisonUpperStarCompExtendScalarsIso_inv_app_mapHomotopyCategory_unit_comp_η`);
* the commutation `Ψ ν^* ≅ ν^* Ψ` is induced by it through the counits
  (`AlgebraicGeometry.ProEtale.comparisonUpperStarDerivedExtendScalarsIso_inv_app_comp_counit`).

## Main definitions

- `AlgebraicGeometry.ProEtale.derivedExtendScalarsUnitIso`: the unit comparison `Ψ Λ ≅ Λ'` of the
  pro-étale `Ψ`, and its description through the counit
  (`AlgebraicGeometry.ProEtale.derivedExtendScalarsUnitIso_hom_eq`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
open _root_.DerivedCategory

open scoped CategoryTheory.Functor

-- The instances used by `AlgebraicGeometry.ProEtale.derivedExtendScalars` and by the derived tensor
-- products of sheaves (see `WeilConjectures.SixFunctors.Etale.Derived.ReductionHom`), and the
-- preadditive structure of an abelian category underlying `DerivedCategory.Qh`: with other
-- instance paths the kernel compares the resulting structures very slowly.
attribute [local instance 2000] Abelian.toPreadditive
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.ProEtale.sheafBraidedCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

section Sheaf

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ') (X : Scheme.{u})

/-- The isomorphism `ν^*(Λ' ⊗_Λ -) ≅ Λ' ⊗_Λ ν^*(-)` of sheaves is compatible with the unit
comparisons, being monoidal. -/
lemma comparisonUpperStarCompExtendScalarsIso_inv_app_unit_comp_η :
    (comparisonUpperStarCompExtendScalarsIso φ X).inv.app (𝟙_ _) ≫
        (Sheaf.extendScalars (ProEt.topology X) φ).map (η ν^*(X)[ModuleCat.{u + 1} Λ]) ≫
          η (Sheaf.extendScalars (ProEt.topology X) φ) =
      ν^*(X)[ModuleCat.{u + 1} Λ'].map (η (Sheaf.extendScalars X.smallEtaleTopology φ)) ≫
        η ν^*(X)[ModuleCat.{u + 1} Λ'] := by
  let := φ.toAlgebra
  have h := (isMonoidal_sheafExtendScalarsCompComparisonUpperStarIso_hom Λ Λ' X).unit
  have h' : (sheafExtendScalarsCompComparisonUpperStarIso Λ Λ' X).hom.app (𝟙_ _) ≫
      η (ν^*(X)[ModuleCat.{u + 1} Λ] ⋙ sheafExtendScalars (algebraMap Λ Λ') X) =
      η (Etale.sheafExtendScalars (algebraMap Λ Λ') X ⋙ ν^*(X)[ModuleCat.{u + 1} Λ']) := by
    rw [← cancel_epi (ε (Etale.sheafExtendScalars (algebraMap Λ Λ') X ⋙
      ν^*(X)[ModuleCat.{u + 1} Λ'])), reassoc_of% h, Functor.Monoidal.ε_η,
      Functor.Monoidal.ε_η]
  rw [Functor.OplaxMonoidal.comp_η, Functor.OplaxMonoidal.comp_η] at h'
  exact h'

end Sheaf

section Counit

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {φ : Λ →+* Λ'}
  (hφ : Function.Surjective φ) {a : Λ} (ha : RingHom.ker φ = Ideal.span {a}) (X : Scheme.{u})

/-- The commutation `Ψ ν^* ≅ ν^* Ψ` is induced through the counits of the left derived functors
by the isomorphism `ν^*(Λ' ⊗_Λ -) ≅ Λ' ⊗_Λ ν^*(-)` of sheaves. -/
lemma comparisonUpperStarDerivedExtendScalarsIso_inv_app_comp_counit
    [(Sheaf.extendScalars (ProEt.topology X) φ).PreservesKFlatQuasiIso]
    [(Sheaf.extendScalars X.smallEtaleTopology φ).PreservesKFlatQuasiIso]
    (K : HomotopyCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (.up ℤ)) :
    (comparisonUpperStarDerivedExtendScalarsIso hφ ha X).inv.app (Qh.obj K) ≫
        (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctor.map
          ((ν^*(X)[ModuleCat.{u + 1} Λ]).mapDerivedCategoryFactorsh.hom.app K) ≫
        (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctorCounit.app
          (((ν^*(X)[ModuleCat.{u + 1} Λ]).mapHomotopyCategory (.up ℤ)).obj K) =
      D(ν^*(X)[ModuleCat.{u + 1} Λ']).map
          ((Sheaf.extendScalars X.smallEtaleTopology φ).leftDerivedFunctorCounit.app K) ≫
        (ν^*(X)[ModuleCat.{u + 1} Λ']).mapDerivedCategoryFactorsh.hom.app
          (((Sheaf.extendScalars X.smallEtaleTopology φ).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app K ≫
          (Functor.mapHomotopyCategoryCompIso (comparisonUpperStarCompExtendScalarsIso φ X)
            (.up ℤ)).inv.app K) := by
  have h := Functor.leftDerivedNatTrans_app _ _
    (derivedExtendScalarsComparisonUpperStarCounit hφ ha X)
    (comparisonUpperStarDerivedExtendScalarsCounit hφ ha X)
    (HomotopyCategory.quasiIso _ (.up ℤ)) (Iso.refl _).inv K
  have h₁ : (comparisonUpperStarDerivedExtendScalarsCounit hφ ha X).app K =
      (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctor.map
          ((ν^*(X)[ModuleCat.{u + 1} Λ]).mapDerivedCategoryFactorsh.hom.app K) ≫
        (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctorCounit.app
          (((ν^*(X)[ModuleCat.{u + 1} Λ]).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (comparisonUpperStarCompExtendScalarsIso φ X)
            (.up ℤ)).hom.app K) := by
    simp only [comparisonUpperStarDerivedExtendScalarsCounit,
      Functor.mapDerivedCategoryCompLeftDerivedFunctorCounit, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Category.id_comp]
    exact Category.id_comp _
  have h₂ : (derivedExtendScalarsComparisonUpperStarCounit hφ ha X).app K =
      D(ν^*(X)[ModuleCat.{u + 1} Λ']).map
          ((Sheaf.extendScalars X.smallEtaleTopology φ).leftDerivedFunctorCounit.app K) ≫
        (ν^*(X)[ModuleCat.{u + 1} Λ']).mapDerivedCategoryFactorsh.hom.app
          (((Sheaf.extendScalars X.smallEtaleTopology φ).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app K) := by
    simp only [derivedExtendScalarsComparisonUpperStarCounit,
      Functor.leftDerivedFunctorCompMapDerivedCategoryRightCounit, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Category.id_comp]
    exact Category.id_comp _
  rw [h₁, h₂, Iso.refl_inv, NatTrans.id_app, Category.comp_id] at h
  rw [Functor.map_comp, ← reassoc_of% h]
  simp only [← Functor.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The unit comparison of the derived extension of scalars of pro-étale sheaves,
`Ψ Λ_X ≅ Λ'_X`. -/
noncomputable def derivedExtendScalarsUnitIso :
    (derivedExtendScalars hφ ha X).obj (𝟙_ _) ≅ 𝟙_ _ :=
  haveI := preservesKFlatQuasiIso_extendScalars hφ ha X
  letI := (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).leftDerivedFunctorOplaxMonoidal
  haveI := (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).isIso_leftDerivedFunctorOplaxMonoidal_η
  asIso (η (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).leftDerivedFunctor)

/-- The unit comparison of the pro-étale `Ψ`, through the counit of `Ψ`. -/
lemma derivedExtendScalarsUnitIso_hom_eq
    [(Sheaf.extendScalars (ProEt.topology X) φ).PreservesKFlatQuasiIso] :
    haveI := isIso_ε_Qh (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))
    haveI := isIso_ε_Qh (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ'))
    (derivedExtendScalarsUnitIso hφ ha X).hom =
      (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctor.map (asIso (ε Qh)).hom ≫
        (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctorCounit.app (𝟙_ _) ≫
        Qh.map (η ((Sheaf.extendScalars (ProEt.topology X) φ).mapHomotopyCategory (.up ℤ))) ≫
        (asIso (ε Qh)).inv :=
  (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctorOplaxMonoidal_η_eq

/-- The isomorphism `K(ν^*) ⋙ K(Λ' ⊗_Λ -) ≅ K(Λ' ⊗_Λ -) ⋙ K(ν^*)` on homotopy categories is
compatible with the unit comparisons. -/
lemma comparisonUpperStarCompExtendScalarsIso_inv_app_mapHomotopyCategory_unit_comp_η :
    ((Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app (𝟙_ _) ≫
        (Functor.mapHomotopyCategoryCompIso (comparisonUpperStarCompExtendScalarsIso φ X)
          (.up ℤ)).inv.app (𝟙_ _)) ≫
        ((Sheaf.extendScalars (ProEt.topology X) φ).mapHomotopyCategory (.up ℤ)).map
          (η ((ν^*(X)[ModuleCat.{u + 1} Λ]).mapHomotopyCategory (.up ℤ))) ≫
        η ((Sheaf.extendScalars (ProEt.topology X) φ).mapHomotopyCategory (.up ℤ)) =
      ((ν^*(X)[ModuleCat.{u + 1} Λ']).mapHomotopyCategory (.up ℤ)).map
          (η ((Sheaf.extendScalars X.smallEtaleTopology φ).mapHomotopyCategory (.up ℤ))) ≫
        η ((ν^*(X)[ModuleCat.{u + 1} Λ']).mapHomotopyCategory (.up ℤ)) := by
  rw [Functor.mapHomotopyCategory_map_η_comp_η, Functor.mapHomotopyCategory_map_η_comp_η,
    Functor.mapHomotopyCategoryCompIso_refl_hom_app, Category.id_comp]
  refine (?_ : (NatTrans.mapHomotopyCategory (comparisonUpperStarCompExtendScalarsIso φ X).inv
    (.up ℤ)).app (𝟙_ _) ≫ _ = _)
  refine Functor.natTransMapHomotopyCategory_app_unit_comp_η_of_unit _ ?_
  exact comparisonUpperStarCompExtendScalarsIso_inv_app_unit_comp_η φ X

end Counit

end AlgebraicGeometry.ProEtale
