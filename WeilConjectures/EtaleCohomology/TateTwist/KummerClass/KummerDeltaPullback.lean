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

/-- Pasting a commutative square onto a commutative triangle, the second one under a functor. -/
private lemma comp_comp_map_comp_eq' {D : Type*} [Category D] (T : D ⥤ D) {a b c d e g k : D}
    {x : a ⟶ b} {y : b ⟶ T.obj c} {z : c ⟶ d} {w : a ⟶ e} {δ : e ⟶ T.obj d} {t₁ : d ⟶ g}
    {t₃ : e ⟶ k} {δ' : k ⟶ T.obj g} (h₁ : x ≫ y ≫ T.map z = w ≫ δ)
    (h₂ : δ ≫ T.map t₁ = t₃ ≫ δ') :
    x ≫ y ≫ T.map (z ≫ t₁) = w ≫ t₃ ≫ δ' := by
  rw [T.map_comp, reassoc_of% h₁, h₂]

section SingleDelta

variable (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]

/-- `leftDerivedUpperStar_map_singleδ` followed by a morphism `σ` of short exact sequences, with
the end terms, the connecting morphisms and the components of `σ` given up to equality. -/
private lemma leftDerivedUpperStar_map_singleδ_comp' {X Y : Scheme.{u}} (f : X ⟶ Y)
    {S : ShortComplex (Sheaf Y.smallEtaleTopology A)} (hS : S.ShortExact)
    {S' : ShortComplex (Sheaf X.smallEtaleTopology A)} (hS' : S'.ShortExact)
    (σ : S.map (f)^*[A] ⟶ S') {Z₁ Z₃ : Sheaf Y.smallEtaleTopology A} (h₁ : S.X₁ = Z₁)
    (h₃ : S.X₃ = Z₃) {Z₁' Z₃' : Sheaf X.smallEtaleTopology A} (h₁' : S'.X₁ = Z₁')
    (h₃' : S'.X₃ = Z₃')
    {δ : (DerivedCategory.singleFunctor _ 0).obj Z₃ ⟶
      ((DerivedCategory.singleFunctor _ 0).obj Z₁)⟦(1 : ℤ)⟧} (hδ : HEq δ hS.singleδ)
    {δ' : (DerivedCategory.singleFunctor _ 0).obj Z₃' ⟶
      ((DerivedCategory.singleFunctor _ 0).obj Z₁')⟦(1 : ℤ)⟧} (hδ' : HEq δ' hS'.singleδ)
    {t₁ : (f)^*[A].obj Z₁ ⟶ Z₁'} (ht₁ : HEq t₁ σ.τ₁)
    {t₃ : (f)^*[A].obj Z₃ ⟶ Z₃'} (ht₃ : HEq t₃ σ.τ₃) :
    (L((f)^*[A])).map δ ≫ ((L((f)^*[A])).commShiftIso (1 : ℤ)).hom.app _ ≫
        ((singleFunctorCompLeftDerivedUpperStarIso A f).hom.app Z₁ ≫
          (DerivedCategory.singleFunctor _ 0).map t₁)⟦(1 : ℤ)⟧' =
      (singleFunctorCompLeftDerivedUpperStarIso A f).hom.app Z₃ ≫
        (DerivedCategory.singleFunctor _ 0).map t₃ ≫ δ' := by
  subst h₁ h₃ h₁' h₃'
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hδ'
  obtain rfl := eq_of_heq ht₁
  obtain rfl := eq_of_heq ht₃
  have h2 := (ShortComplex.ShortExact.singleTriangle.map (hS.map_of_exact (f)^*[A]) hS' σ).comm₃
  simp only [ShortComplex.ShortExact.singleTriangle_mor₃,
    ShortComplex.ShortExact.singleTriangle.map_hom₁,
    ShortComplex.ShortExact.singleTriangle.map_hom₃] at h2
  exact comp_comp_map_comp_eq' _ (leftDerivedUpperStar_map_singleδ A f hS) h2

end SingleDelta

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
  refine leftDerivedUpperStar_map_singleδ_comp' _ f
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
