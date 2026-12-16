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

## Implementation details

The unfolding lemmas of the section `Unfold` are stated rather than obtained by unfolding: their
terms then carry the same proofs as the statements, which keeps the kernel from unfolding the
derived single functors when they are compared.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme Functor.OplaxMonoidal Functor.LaxMonoidal

variable (X : Scheme.{u})
section Unfold

variable (Γ : Type (u + 1)) [CommRing Γ] [NeZero (ringChar Γ)] [HasInvertibleExponent Γ X]

private lemma tateTwistObjectIsoSingleFunctor_zero_eq_trans :
    tateTwistObjectIsoSingleFunctor Γ X 0 =
      eqToIso (congrFun (tateTwistObject_eq Γ X) 0) ≪≫
        L((toInvertibleExponentBase (Λ := Γ) X)^*[ModuleCat.{u + 1} Γ]).mapIso
          ((tateSheafTensorInverse Γ).zpowSingleFunctorIso 0) ≪≫
        (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Γ)
          (toInvertibleExponentBase (Λ := Γ) X)).app ((tateSheafTensorInverse Γ).zpow 0) :=
  rfl

omit [HasInvertibleExponent Γ X] in
private lemma tateSheafTensorInverse_zpowSingleFunctorIso_zero :
    (tateSheafTensorInverse Γ).zpowSingleFunctorIso 0 =
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Γ) (invertibleExponentBase.{u} Γ)).symm :=
  rfl

private lemma tateTwistObjectZeroIso_eq_trans :
    tateTwistObjectZeroIso Γ X =
      letI := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Γ)
        (toInvertibleExponentBase (Λ := Γ) X)
      haveI := isIso_leftDerivedUpperStarOplaxMonoidal_η (ModuleCat.{u + 1} Γ)
        (toInvertibleExponentBase (Λ := Γ) X)
      eqToIso (congrFun (tateTwistObject_eq Γ X) 0) ≪≫
        (L((toInvertibleExponentBase (Λ := Γ) X)^*[ModuleCat.{u + 1} Γ]).mapIso
          (tateIntTensorFamily Γ).zeroIso ≪≫
        asIso (η L((toInvertibleExponentBase (Λ := Γ) X)^*[ModuleCat.{u + 1} Γ]))) :=
  rfl

omit [HasInvertibleExponent Γ X] in
private lemma tateIntTensorFamily_zeroIso_hom :
    (tateIntTensorFamily Γ).zeroIso.hom = 𝟙 (𝟙_ _) :=
  rfl

/-- `Λ_X(0) ≅ Λ_X` is the unit comparison of the derived pullback to `X`. -/
private lemma tateTwistObjectZeroIso_hom_eq :
    (tateTwistObjectZeroIso Γ X).hom = eqToHom (congrFun (tateTwistObject_eq Γ X) 0) ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Γ)
        (toInvertibleExponentBase (Λ := Γ) X)).hom := by
  rw [tateTwistObjectZeroIso_eq_trans]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, asIso_hom,
    tateIntTensorFamily_zeroIso_hom]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [leftDerivedUpperStarOplaxMonoidal_η]

private lemma singleFunctorCompLeftDerivedUpperStarIso_app_zpow_zero :
    (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Γ)
        (toInvertibleExponentBase (Λ := Γ) X)).app ((tateSheafTensorInverse Γ).zpow 0) =
      (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Γ)
        (toInvertibleExponentBase (Λ := Γ) X)).app
          ((constantSheaf (invertibleExponentBase.{u} Γ).smallEtaleTopology
            (ModuleCat.{u + 1} Γ)).obj (𝟙_ _)) :=
  rfl

omit [NeZero (ringChar Γ)] in
private lemma η_upperStar_eq_upperStarConstantSheafIso_hom_app :
    η ((toInvertibleExponentBase (Λ := Γ) X)^*[ModuleCat.{u + 1} Γ]) =
      (upperStarConstantSheafIso (ModuleCat.{u + 1} Γ)
        (toInvertibleExponentBase (Λ := Γ) X)).hom.app (𝟙_ _) :=
  (upperStarConstantSheafIso_hom_app_tensorUnit _ _).symm

/-- The unit of `D(S)` placed in degree zero, pulled back to `X`, read at `Λ_S(0)`. -/
private lemma leftDerivedUpperStar_map_singleFunctorObjUnitIso_inv_comp_app_zpow_zero :
    L((toInvertibleExponentBase (Λ := Γ) X)^*[ModuleCat.{u + 1} Γ]).map
          (singleFunctorObjUnitIso (ModuleCat.{u + 1} Γ) (invertibleExponentBase.{u} Γ)).inv ≫
        (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Γ)
          (toInvertibleExponentBase (Λ := Γ) X)).hom.app ((tateSheafTensorInverse Γ).zpow 0) ≫
        (DerivedCategory.singleFunctor _ 0).map
          (η ((toInvertibleExponentBase (Λ := Γ) X)^*[ModuleCat.{u + 1} Γ])) =
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Γ)
          (toInvertibleExponentBase (Λ := Γ) X)).hom ≫
        (singleFunctorObjUnitIso (ModuleCat.{u + 1} Γ) X).inv := by
  rw [← Iso.app_hom, singleFunctorCompLeftDerivedUpperStarIso_app_zpow_zero, Iso.app_hom,
    η_upperStar_eq_upperStarConstantSheafIso_hom_app]
  exact leftDerivedUpperStar_map_singleFunctorObjUnitIso_inv_comp_upperStarConstantSheafIso_unit
    Γ _

end Unfold

/-- The identification `Λ_X(0) ≅ 𝟙[0]` of the Tate twist of weight zero with the unit sheaf in
degree zero is the identification `Λ_X(0) ≅ Λ_X` of the Tate twist datum. -/
lemma tateTwistObjectIsoSingleFunctor_zero_hom_comp (Γ : Type (u + 1)) [CommRing Γ]
    [NeZero (ringChar Γ)]
    [HasInvertibleExponent Γ X] :
    (tateTwistObjectIsoSingleFunctor Γ X 0).hom ≫
        (DerivedCategory.singleFunctor _ 0).map
          (η ((toInvertibleExponentBase (Λ := Γ) X)^*[ModuleCat.{u + 1} Γ])) =
      (tateTwistObjectZeroIso Γ X).hom ≫ (singleFunctorObjUnitIso (ModuleCat.{u + 1} Γ) X).inv := by
  rw [tateTwistObjectIsoSingleFunctor_zero_eq_trans, tateTwistObjectZeroIso_hom_eq,
    tateSheafTensorInverse_zpowSingleFunctorIso_zero]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
  exact congrArg (_ ≫ ·)
    (leftDerivedUpperStar_map_singleFunctorObjUnitIso_inv_comp_app_zpow_zero X Γ)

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

/-- A diagram chase in arbitrary categories: from `Z ≫ u = T ≫ S η`, `u' ≫ Z' = S' ε ≫ T'`,
`Ψ (S η) ≫ i_U = i_Q ≫ S' (F η)` and `s = F η ≫ η_F ≫ ε`, the composite
`Ψ T ≫ i_Q ≫ S' s ≫ T'` is `Ψ Z ≫ (Ψ u ≫ i_U ≫ S' η_F ≫ u') ≫ Z'`. -/
private lemma map_comp_comp_map_comp_eq_of_naturality {𝒟 𝒟' 𝒮 𝒮' : Type*} [Category* 𝒟]
    [Category* 𝒟'] [Category* 𝒮] [Category* 𝒮'] (Ψ : 𝒟 ⥤ 𝒟') (S : 𝒮 ⥤ 𝒟) (S' : 𝒮' ⥤ 𝒟')
    (F : 𝒮 ⥤ 𝒮') {A O : 𝒟} {Q U : 𝒮} {A' O' : 𝒟'} {Q' U' : 𝒮'} {T : A ⟶ S.obj Q} {Z : A ⟶ O}
    {u : O ⟶ S.obj U} {η : Q ⟶ U} {iQ : Ψ.obj (S.obj Q) ⟶ S'.obj (F.obj Q)}
    {iU : Ψ.obj (S.obj U) ⟶ S'.obj (F.obj U)} {ηF : F.obj U ⟶ U'} {ε : U' ⟶ Q'}
    {u' : S'.obj U' ⟶ O'} {Z' : O' ⟶ A'} {T' : S'.obj Q' ⟶ A'} {s : F.obj Q ⟶ Q'}
    (hR : Z ≫ u = T ≫ S.map η) (hR' : u' ≫ Z' = S'.map ε ≫ T')
    (hn : Ψ.map (S.map η) ≫ iU = iQ ≫ S'.map (F.map η)) (hs : s = F.map η ≫ ηF ≫ ε) :
    Ψ.map T ≫ iQ ≫ S'.map s ≫ T' = Ψ.map Z ≫ (Ψ.map u ≫ iU ≫ S'.map ηF ≫ u') ≫ Z' := by
  subst hs
  simp only [Category.assoc, hR', ← Ψ.map_comp_assoc, hR, Ψ.map_comp, reassoc_of% hn,
    S'.map_comp]

private lemma derivedExtendScalarsTateObjectIso_zero_eq_trans :
    derivedExtendScalarsTateObjectIso hρ ha X 0 =
      haveI := preservesKFlatQuasiIso_extendScalars hρ ha X
      (derivedExtendScalars hρ ha X).mapIso (tateTwistObjectIsoSingleFunctor Λ X 0) ≪≫
        Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _ (flat_tateTwistSheaf Λ X 0) ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso (sheafExtendScalarsTateTwistSheafIso ρ X 0) ≪≫
        (tateTwistObjectIsoSingleFunctor Λ' X 0).symm :=
  rfl

omit [NeZero (ringChar Λ')] [HasInvertibleExponent Λ' X] in
/-- The identification `Ψ(M[0]) ≅ (Λ' ⊗_Λ M)[0]` is natural along `Λ_X(0) ⟶ Λ_X`. -/
private lemma derivedExtendScalars_map_singleFunctor_map_η_comp :
    haveI := preservesKFlatQuasiIso_extendScalars hρ ha X
    (derivedExtendScalars hρ ha X).map ((DerivedCategory.singleFunctor _ 0).map
        (η ((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]))) ≫
      ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
        (flat_unit_sheaf X Λ)).hom =
      ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
        (flat_tateTwistSheaf Λ X 0)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map ((Sheaf.extendScalars X.smallEtaleTopology ρ).map
        (η ((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]))) :=
  haveI := preservesKFlatQuasiIso_extendScalars hρ ha X
  Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_naturality _ (flat_tateTwistSheaf Λ X 0)
    (flat_unit_sheaf X Λ) _

omit [CommRing Λ] [CommRing Λ'] [NeZero (ringChar Λ)] [NeZero (ringChar Λ')]
  [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X] in
/-- The inverse form of `AlgebraicGeometry.Etale.tateTwistObjectIsoSingleFunctor_zero_hom_comp`. -/
private lemma singleFunctorObjUnitIso_hom_comp_tateTwistObjectZeroIso_inv (Γ : Type (u + 1))
    [CommRing Γ] [NeZero (ringChar Γ)] [HasInvertibleExponent Γ X] :
    (singleFunctorObjUnitIso (ModuleCat.{u + 1} Γ) X).hom ≫ (tateTwistObjectZeroIso Γ X).inv =
      (DerivedCategory.singleFunctor _ 0).map
          (ε ((toInvertibleExponentBase (Λ := Γ) X)^*[ModuleCat.{u + 1} Γ])) ≫
        (tateTwistObjectIsoSingleFunctor Γ X 0).inv := by
  rw [← cancel_epi (singleFunctorObjUnitIso (ModuleCat.{u + 1} Γ) X).inv,
    Iso.inv_hom_id_assoc, ← cancel_epi (tateTwistObjectZeroIso Γ X).hom, Iso.hom_inv_id,
    ← reassoc_of% (tateTwistObjectIsoSingleFunctor_zero_hom_comp X Γ), ← Functor.map_comp_assoc]
  erw [Functor.Monoidal.η_ε]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]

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
  rw [derivedExtendScalarsTateObjectIso_zero_eq_trans,
    derivedExtendScalarsConstantComplexEtaIso_hom_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  exact map_comp_comp_map_comp_eq_of_naturality _ _ _ _
    (tateTwistObjectIsoSingleFunctor_zero_hom_comp X Λ).symm
    (singleFunctorObjUnitIso_hom_comp_tateTwistObjectZeroIso_inv X Λ')
    (derivedExtendScalars_map_singleFunctor_map_η_comp X hρ ha)
    (sheafExtendScalarsTateTwistSheafIso_zero_hom X ρ)

end AlgebraicGeometry.Etale
