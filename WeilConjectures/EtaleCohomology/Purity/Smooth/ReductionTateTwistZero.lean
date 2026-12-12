/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionUnitComparison

/-!
# The Tate twist of weight zero under the reduction of coefficients

Let `Ψ = - ⊗ᴸ_Λ Λ'` be the derived extension of scalars along a surjection `ρ : Λ →+* Λ'` with
principal kernel. In weight zero, the identification `Ψ Λ_X(0) ≅ Λ'_X(0)` of the Tate twists
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`) is, through `Λ_X(0) ≅ Λ_X`, the unit
comparison `Ψ Λ_X ≅ Λ'_X` of the monoidal functor `Ψ`
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso_zero_hom`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme Functor.OplaxMonoidal Functor.LaxMonoidal

variable (X : Scheme.{u})

/-- The identification `Λ_X(0) ≅ 𝟙[0]` of the Tate twist of weight zero with the unit sheaf in
degree zero is the identification `Λ_X(0) ≅ Λ_X` of the Tate twist datum. -/
lemma tateTwistObjectIsoSingleFunctor_zero_hom_comp (Γ : Type (u + 1)) [CommRing Γ]
    [NeZero (ringChar Γ)]
    [HasInvertibleExponent Γ X] :
    (tateTwistObjectIsoSingleFunctor Γ X 0).hom ≫
        (DerivedCategory.singleFunctor _ 0).map
          (η ((toInvertibleExponentBase (Λ := Γ) X)^*[ModuleCat.{u + 1} Γ])) =
      (tateTwistObjectZeroIso Γ X).hom ≫ (singleFunctorObjUnitIso (ModuleCat.{u + 1} Γ) X).inv := by
  simp only [tateTwistObjectIsoSingleFunctor, tateTwistObjectZeroIso, tateTwistIntTensorFamily,
    IntTensorFamily.copy_zeroIso, pullbackIntTensorFamily, IntTensorFamily.map,
    tateIntTensorFamily, TensorInverse.intTensorFamily, Iso.trans_hom, eqToIso.hom,
    Functor.mapIso_hom, Iso.app_hom, asIso_hom, Iso.refl_hom, Category.assoc]
  congr 1
  have h₀ : ((tateSheafTensorInverse Γ).zpowSingleFunctorIso 0).hom =
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Γ) (invertibleExponentBase.{u} Γ)).inv :=
    rfl
  rw [CategoryTheory.Functor.map_id, Category.id_comp, leftDerivedUpperStarOplaxMonoidal_η, h₀,
    ← upperStarConstantSheafIso_hom_app_tensorUnit]
  exact leftDerivedUpperStar_map_singleFunctorObjUnitIso_inv_comp_upperStarConstantSheafIso_unit
    Γ _

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ')
  [NeZero (ringChar Λ)] [NeZero (ringChar Λ')] [HasInvertibleExponent Λ X]
  [HasInvertibleExponent Λ' X]

/-- In weight zero, the extension of scalars of the Tate twist `Λ' ⊗_Λ Λ_X(0) ≅ Λ'_X(0)` is
induced by the unit comparisons of the pullbacks and of the extension of scalars. -/
lemma sheafExtendScalarsTateTwistSheafIso_zero_hom :
    (sheafExtendScalarsTateTwistSheafIso ρ X 0).hom =
      (Sheaf.extendScalars X.smallEtaleTopology ρ).map
          (η ((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ])) ≫
        η (Sheaf.extendScalars X.smallEtaleTopology ρ) ≫
          ε ((toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ']) := by
  change (Functor.Monoidal.εIso _).inv ≫ (Functor.Monoidal.εIso _).hom = _
  rw [Functor.Monoidal.εIso_inv, Functor.Monoidal.εIso_hom, Functor.OplaxMonoidal.comp_η,
    Category.assoc]

variable {ρ} (hρ : Function.Surjective ρ) {a : Λ} (ha : RingHom.ker ρ = Ideal.span {a})

/-- **In weight zero, the identification of the Tate twists is the unit comparison**: through
`Λ_X(0) ≅ Λ_X` and `Λ'_X(0) ≅ Λ'_X`, the identification `Ψ Λ_X(0) ≅ Λ'_X(0)`
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`) is the unit comparison
`Ψ Λ_X ≅ Λ'_X` of the monoidal functor `Ψ`
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexEtaIso`). -/
theorem derivedExtendScalarsTateObjectIso_zero_hom :
    (derivedExtendScalarsTateObjectIso hρ ha X 0).hom =
      (derivedExtendScalars hρ ha X).map (tateTwistObjectZeroIso Λ X).hom ≫
        (derivedExtendScalarsConstantComplexEtaIso hρ ha X).hom ≫
          (tateTwistObjectZeroIso Λ' X).inv := by
  have := preservesKFlatQuasiIso_extendScalars hρ ha X
  have R₁ := tateTwistObjectIsoSingleFunctor_zero_hom_comp X Λ
  have R₁' := tateTwistObjectIsoSingleFunctor_zero_hom_comp X Λ'
  have hn := Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_naturality
    (Sheaf.extendScalars X.smallEtaleTopology ρ) (flat_tateTwistSheaf Λ X 0)
    (flat_unit_sheaf X Λ) (η ((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]))
  have R₂ : (tateTwistObjectZeroIso Λ X).hom ≫
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) X).inv =
      (tateTwistObjectIsoSingleFunctor Λ X 0).hom ≫
        (DerivedCategory.singleFunctor _ 0).map
          (η ((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ])) := R₁.symm
  have R₂' : (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ') X).hom ≫
      (tateTwistObjectZeroIso Λ' X).inv =
      (DerivedCategory.singleFunctor _ 0).map
          (ε ((toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ'])) ≫
        (tateTwistObjectIsoSingleFunctor Λ' X 0).inv := by
    rw [← cancel_epi (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ') X).inv,
      Iso.inv_hom_id_assoc, ← cancel_epi (tateTwistObjectZeroIso Λ' X).hom, Iso.hom_inv_id,
      ← reassoc_of% R₁', ← Functor.map_comp_assoc]
    erw [Functor.Monoidal.η_ε]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  rw [derivedExtendScalarsTateObjectIso, derivedExtendScalarsConstantComplexEtaIso_hom_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    sheafExtendScalarsTateTwistSheafIso_zero_hom X ρ]
  simp only [Category.assoc,
    (DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ')) 0).map_comp]
  rw [R₂', ← Functor.map_comp_assoc (derivedExtendScalars hρ ha X) (tateTwistObjectZeroIso Λ X).hom,
    R₂, Functor.map_comp, Category.assoc]
  erw [reassoc_of% hn]
  rfl

end AlgebraicGeometry.Etale
