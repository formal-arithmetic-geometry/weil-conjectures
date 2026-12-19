/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass

/-!
# Pullback of the Kummer boundary along an arbitrary map to `𝔾ₘ`

For a morphism `φ : C ⟶ 𝔾ₘ` of étale sheaves on `Y` from a sheaf with projective stalks, the
connecting morphism `∂(φ) : Λ ⊗ C ⟶ (μₙ ⊗ Λ)[1]` of the Kummer sequence pulled back along `φ`
(`AlgebraicGeometry.Etale.kummerδ`) is natural under pullback along `f : X ⟶ Y`: the derived
pullback of `∂(φ)` is `∂(f^* φ)`, where `f^* φ : f^* C ⟶ f^* 𝔾ₘ ⟶ 𝔾ₘ`
(`AlgebraicGeometry.Etale.leftDerivedUpperStar_map_kummerδ_of_hom`). This generalizes
`AlgebraicGeometry.Etale.leftDerivedUpperStar_map_kummerδ`, the case `C = ℤ`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {X : Scheme.{u}} (Λ : Type (u + 1)) [CommRing Λ] [HasInvertibleExponent Λ X]
  {Y : Scheme.{u}} [HasInvertibleExponent Λ Y] (f : X ⟶ Y)

/-- The comparison map from the pullback of the Kummer sequence pulled back along `φ : C ⟶ 𝔾ₘ` to
the Kummer sequence pulled back along `f^* C ⟶ f^* 𝔾ₘ ⟶ 𝔾ₘ`, on the middle terms. -/
noncomputable def upperStarKummerPullbackX₂OfHom
    {C : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : C ⟶ Y.gmSheaf) :
    (Etale.upperStar AddCommGrpCat.{u + 1} f).obj
        ((Y.kummerSequence (ringChar Λ)).pullback φ).X₂ ⟶
      ((X.kummerSequence (ringChar Λ)).pullback
        ((Etale.upperStar AddCommGrpCat.{u + 1} f).map φ ≫ upperStarGmSheafToGmSheaf f)).X₂ :=
  pullback.lift ((Etale.upperStar _ f).map (pullback.fst _ _) ≫ upperStarGmSheafToGmSheaf f)
    ((Etale.upperStar _ f).map (pullback.snd _ _)) (by
    change _ ≫ (ringChar Λ • 𝟙 X.gmSheaf) = _
    rw [Category.assoc, upperStarGmSheafToGmSheaf_comp_nsmul, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc]
    congr 2
    exact pullback.condition)

/-- The comparison from the pullback of the Kummer sequence pulled back along `φ : C ⟶ 𝔾ₘ` to the
Kummer sequence pulled back along `f^* C ⟶ f^* 𝔾ₘ ⟶ 𝔾ₘ`. -/
noncomputable def upperStarKummerPullbackHomOfHom
    {C : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : C ⟶ Y.gmSheaf) :
    ((Y.kummerSequence (ringChar Λ)).pullback φ).map
        (Etale.upperStar AddCommGrpCat.{u + 1} f) ⟶
      (X.kummerSequence (ringChar Λ)).pullback
        ((Etale.upperStar AddCommGrpCat.{u + 1} f).map φ ≫ upperStarGmSheafToGmSheaf f) where
  τ₁ := upperStarRootsOfUnitySheafToRootsOfUnitySheaf _ f
  τ₂ := upperStarKummerPullbackX₂OfHom Λ f φ
  τ₃ := 𝟙 _
  comm₁₂ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, upperStarKummerPullbackX₂OfHom, pullback.lift_fst,
        ShortComplex.map_f, ShortComplex.pullback, ← Functor.map_comp_assoc]
      exact upperStarRootsOfUnitySheafToRootsOfUnitySheaf_ι _ f
    · simp only [Category.assoc, upperStarKummerPullbackX₂OfHom, pullback.lift_snd,
        ShortComplex.map_f, ShortComplex.pullback]
      rw [← Functor.map_comp, pullback.lift_snd, Functor.map_zero, Limits.comp_zero]
  comm₂₃ := by
    simp [upperStarKummerPullbackX₂OfHom, ShortComplex.pullback]

/-- The comparison from the pullback of the Kummer sequence pulled back along `φ : C ⟶ 𝔾ₘ`, with
coefficients extended to `Λ`, to the Kummer sequence pulled back along `f^* C ⟶ f^* 𝔾ₘ ⟶ 𝔾ₘ`,
with coefficients extended to `Λ`. -/
noncomputable def upperStarKummerExtendScalarsHomOfHom
    {C : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : C ⟶ Y.gmSheaf) :
    (((Y.kummerSequence (ringChar Λ)).pullback φ).map (extendScalars Λ Y)).map
        (f)^*[ModuleCat.{u + 1} Λ] ⟶
      ((X.kummerSequence (ringChar Λ)).pullback
        ((Etale.upperStar AddCommGrpCat.{u + 1} f).map φ ≫ upperStarGmSheafToGmSheaf f)).map
          (extendScalars Λ X) where
  τ₁ := (upperStarExtendScalarsIso Λ f).hom.app _ ≫
    (extendScalars Λ X).map (upperStarKummerPullbackHomOfHom Λ f φ).τ₁
  τ₂ := (upperStarExtendScalarsIso Λ f).hom.app _ ≫
    (extendScalars Λ X).map (upperStarKummerPullbackHomOfHom Λ f φ).τ₂
  τ₃ := (upperStarExtendScalarsIso Λ f).hom.app C
  comm₁₂ := by
    simp only [ShortComplex.map_f, Category.assoc, ← Functor.map_comp,
      (upperStarKummerPullbackHomOfHom Λ f φ).comm₁₂]
    rw [Functor.map_comp]
    exact ((upperStarExtendScalarsIso Λ f).hom.naturality_assoc _ _).symm
  comm₂₃ := by
    have h : (upperStarKummerPullbackHomOfHom Λ f φ).τ₂ ≫
        ((X.kummerSequence (ringChar Λ)).pullback
          ((Etale.upperStar _ f).map φ ≫ upperStarGmSheafToGmSheaf f)).g =
        (Etale.upperStar _ f).map ((Y.kummerSequence (ringChar Λ)).pullback φ).g :=
      (upperStarKummerPullbackHomOfHom Λ f φ).comm₂₃.trans
        (Category.comp_id
          ((Etale.upperStar _ f).map ((Y.kummerSequence (ringChar Λ)).pullback φ).g))
    simp only [ShortComplex.map_g]
    rw [Category.assoc, ← Functor.map_comp, h]
    exact ((upperStarExtendScalarsIso Λ f).hom.naturality _).symm

/-- The connecting morphism `∂(φ)` is the connecting morphism of the short exact sequence it is
defined from, up to the identification of the end terms. -/
lemma heq_kummerδ_singleδ {C : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (φ : C ⟶ X.gmSheaf)
    (hC : ∀ x : X, Projective ((X.uliftPointSmallEtale x).sheafFiber.obj C)) :
    HEq (kummerδ Λ φ hC) (shortExact_kummerSequence_pullback_map_extendScalars Λ φ hC).singleδ :=
  HEq.rfl

omit [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] in
/-- The first component of `AlgebraicGeometry.Etale.upperStarKummerExtendScalarsHomOfHom`. -/
lemma heq_upperStarKummerExtendScalarsHomOfHom_τ₁
    {C : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : C ⟶ Y.gmSheaf) :
    HEq ((upperStarExtendScalarsIso Λ f).hom.app (Y.rootsOfUnitySheaf (ringChar Λ)) ≫
      (extendScalars Λ X).map (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) f))
      (upperStarKummerExtendScalarsHomOfHom Λ f φ).τ₁ :=
  HEq.rfl

omit [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] in
/-- The third component of `AlgebraicGeometry.Etale.upperStarKummerExtendScalarsHomOfHom`. -/
lemma heq_upperStarKummerExtendScalarsHomOfHom_τ₃
    {C : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : C ⟶ Y.gmSheaf) :
    HEq ((upperStarExtendScalarsIso Λ f).hom.app C)
      (upperStarKummerExtendScalarsHomOfHom Λ f φ).τ₃ :=
  HEq.rfl

/-- The derived pullback of the connecting morphism of the Kummer sequence pulled back along
`φ : C ⟶ 𝔾ₘ` is the connecting morphism of the Kummer sequence pulled back along
`f^* C ⟶ f^* 𝔾ₘ ⟶ 𝔾ₘ`. -/
lemma leftDerivedUpperStar_map_kummerδ_of_hom
    {C : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : C ⟶ Y.gmSheaf)
    (hC : ∀ y : Y, Projective ((Y.uliftPointSmallEtale y).sheafFiber.obj C))
    (hC' : ∀ x : X, Projective ((X.uliftPointSmallEtale x).sheafFiber.obj
      ((Etale.upperStar AddCommGrpCat.{u + 1} f).obj C))) :
    (L((f)^*[ModuleCat.{u + 1} Λ])).map (kummerδ Λ φ hC) ≫
      ((L((f)^*[ModuleCat.{u + 1} Λ])).commShiftIso (1 : ℤ)).hom.app _ ≫
        ((singleFunctorCompLeftDerivedUpperStarIso _ f).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map
            ((upperStarExtendScalarsIso Λ f).hom.app (Y.rootsOfUnitySheaf (ringChar Λ)) ≫
              (extendScalars Λ X).map
                (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) f)))⟦(1 : ℤ)⟧' =
      (singleFunctorCompLeftDerivedUpperStarIso _ f).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map ((upperStarExtendScalarsIso Λ f).hom.app C) ≫
        kummerδ Λ ((Etale.upperStar AddCommGrpCat.{u + 1} f).map φ ≫
          upperStarGmSheafToGmSheaf f) hC' := by
  refine leftDerivedUpperStar_map_singleδ_comp _ f
    (shortExact_kummerSequence_pullback_map_extendScalars Λ φ hC)
    (shortExact_kummerSequence_pullback_map_extendScalars Λ
      ((Etale.upperStar AddCommGrpCat.{u + 1} f).map φ ≫ upperStarGmSheafToGmSheaf f) hC')
    (upperStarKummerExtendScalarsHomOfHom Λ f φ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 4 rfl
  · exact heq_kummerδ_singleδ Λ φ hC
  · exact heq_kummerδ_singleδ Λ _ hC'
  · exact heq_upperStarKummerExtendScalarsHomOfHom_τ₁ Λ f φ
  · exact heq_upperStarKummerExtendScalarsHomOfHom_τ₃ Λ f φ

end AlgebraicGeometry.Etale
