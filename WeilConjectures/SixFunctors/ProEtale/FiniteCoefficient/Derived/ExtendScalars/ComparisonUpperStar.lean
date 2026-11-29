/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.Localization
import all Mathlib.Algebra.Homology.Localization
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.Monoidal
public import WeilConjectures.SixFunctors.ProEtale.Comparison.Flat
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.Comparison
public import WeilConjectures.SixFunctors.ProEtale.ScalarExtensionComparisonUpperStar

/-!
# Derived extension of scalars and the comparison pullback

Let `S` be an algebra over a commutative ring `R`, write `Ψ = L(S ⊗_R -)` for derived extension
of scalars of étale or pro-étale sheaves and `ν^* : D(X_ét) ⥤ D(X_proét)` for the (exact)
comparison pullback. Both composites `Ψ ⋙ ν^*` and `ν^* ⋙ Ψ` are total left derived functors of
the composite `ν^* (S ⊗_R -) ≅ S ⊗_R ν^* -` of sheaf functors, the second one being computed on
the complexes whose comparison pullback is K-flat (`CategoryTheory.Functor.kFlatMap`); this gives
the commutation `Ψ ⋙ ν^* ≅ ν^* ⋙ Ψ`
(`AlgebraicGeometry.ProEtale.leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso`).

Restricted back to `R`, `Ψ` is the derived tensor product with the sheaf `S_X` of `R`-modules
underlying the unit sheaf of `S`-modules
(`AlgebraicGeometry.ProEtale.leftDerivedSheafExtendScalarsProjection`), and the comparison
`ν^*(P ⊗ S_X) ⟶ ν^* P ⊗ S_X` of sheaves induces a natural transformation
`ν^* (K ⊗ᴸ S_X) ⟶ ν^* K ⊗ᴸ S_X`. We show that the transposes `Ψ (K ⊗ᴸ S_X) ⟶ Ψ K` of the
derived projection maps are compatible with this comparison and with the commutation
`Ψ ⋙ ν^* ≅ ν^* ⋙ Ψ`.

This is the counterpart for the comparison pullback of
`WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.ProjectionPullback`.

## Main definitions and results

- `AlgebraicGeometry.ProEtale.leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso`: the
  isomorphism `ν^* (K ⊗ᴸ_R S) ≅ (ν^* K) ⊗ᴸ_R S`.
- `AlgebraicGeometry.ProEtale.leftDerivedTensorRestrictScalarsUnitComparisonUpperStarMap`: the
  comparison `ν^* (K ⊗ᴸ S_X) ⟶ ν^* K ⊗ᴸ S_X`.
- `AlgebraicGeometry.ProEtale.leftDerivedSheafExtendScalarsProjection_transpose_comparison`:
  the compatibility of the transposed derived projection maps with `ν^*`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace CategoryTheory

section ProjectionTransposeComparison

variable {A B A' B' : Type*} [Category A] [Category B] [Category A'] [Category B']
  [Preadditive A] [Preadditive B] [Preadditive A'] [Preadditive B']
  {T : A ⥤ A} {E : A ⥤ B} {gA : A ⥤ A'} {gB : B ⥤ B'} {T' : A' ⥤ A'} {E' : A' ⥤ B'}
  [T.Additive] [E.Additive] [gA.Additive] [gB.Additive] [T'.Additive] [E'.Additive]

/-- A commutative square of natural transformations `gB (p P) ≫ σ P = σ (T P) ≫ E' (τ P) ≫
p' (gA P)` induces the corresponding commutative square on homotopy categories. -/
private lemma NatTrans.mapHomotopyCategory_transpose_square (p : T ⋙ E ⟶ E) (p' : T' ⋙ E' ⟶ E')
    (σ : E ⋙ gB ⟶ gA ⋙ E') (τ : T ⋙ gA ⟶ gA ⋙ T')
    (h : ∀ P, gB.map (p.app P) ≫ σ.app P = σ.app (T.obj P) ≫ E'.map (τ.app P) ≫ p'.app (gA.obj P))
    (σH : E.mapHomotopyCategory (.up ℤ) ⋙ gB.mapHomotopyCategory (.up ℤ) ⟶
      gA.mapHomotopyCategory (.up ℤ) ⋙ E'.mapHomotopyCategory (.up ℤ))
    (hσH : σH = (Functor.mapHomotopyCategoryCompIso (Iso.refl (E ⋙ gB)) (.up ℤ)).hom ≫
      NatTrans.mapHomotopyCategory σ (.up ℤ) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (gA ⋙ E')) (.up ℤ)).inv)
    (τH : T.mapHomotopyCategory (.up ℤ) ⋙ gA.mapHomotopyCategory (.up ℤ) ⟶
      gA.mapHomotopyCategory (.up ℤ) ⋙ T'.mapHomotopyCategory (.up ℤ))
    (hτH : τH = (Functor.mapHomotopyCategoryCompIso (Iso.refl (T ⋙ gA)) (.up ℤ)).hom ≫
      NatTrans.mapHomotopyCategory τ (.up ℤ) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (gA ⋙ T')) (.up ℤ)).inv)
    (K : HomotopyCategory A (.up ℤ)) :
    (gB.mapHomotopyCategory (.up ℤ)).map
        ((Functor.mapHomotopyCategoryCompIso (Iso.refl (T ⋙ E)) (.up ℤ)).hom.app K ≫
          (NatTrans.mapHomotopyCategory p (.up ℤ)).app K) ≫ σH.app K =
    σH.app ((T.mapHomotopyCategory (.up ℤ)).obj K) ≫
      (E'.mapHomotopyCategory (.up ℤ)).map (τH.app K) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (T' ⋙ E')) (.up ℤ)).hom.app
        ((gA.mapHomotopyCategory (.up ℤ)).obj K) ≫
      (NatTrans.mapHomotopyCategory p' (.up ℤ)).app ((gA.mapHomotopyCategory (.up ℤ)).obj K) := by
  subst hσH hτH
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  simp only [NatTrans.comp_app, Functor.mapHomotopyCategoryCompIso_refl_hom_app,
    Functor.mapHomotopyCategoryCompIso_refl_inv_app, Category.id_comp, Category.comp_id,
    NatTrans.mapHomotopyCategory]
  erw [Quotient.natTransLift_app, Quotient.natTransLift_app, Quotient.natTransLift_app,
    Quotient.natTransLift_app]
  simp only [Functor.comp_obj, Functor.whiskerRight_app, Category.id_comp,
    Functor.mapHomotopyCategory_map]
  simp only [← Functor.map_comp]
  congr 1
  refine HomologicalComplex.hom_ext _ _ (fun n ↦ ?_)
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f]
  exact h (K.X n)

end ProjectionTransposeComparison

section ProjectionTransposeComparisonAux

variable {𝒟₁ 𝒟₂ 𝒟₃ 𝒟₄ ℋ₁ ℋ₂ ℋ₃ ℋ₄ : Type*} [Category 𝒟₁] [Category 𝒟₂] [Category 𝒟₃]
  [Category 𝒟₄] [Category ℋ₁] [Category ℋ₂] [Category ℋ₃] [Category ℋ₄]
  {Q₁ : ℋ₁ ⥤ 𝒟₁} {Q₂ : ℋ₂ ⥤ 𝒟₂} {Q₃ : ℋ₃ ⥤ 𝒟₃} {Q₄ : ℋ₄ ⥤ 𝒟₄}
  {LT₁ : 𝒟₁ ⥤ 𝒟₁} {LT₃ : 𝒟₃ ⥤ 𝒟₃} {LE₁ : 𝒟₁ ⥤ 𝒟₂} {LE₃ : 𝒟₃ ⥤ 𝒟₄}
  {LgR : 𝒟₁ ⥤ 𝒟₃} {LgS : 𝒟₂ ⥤ 𝒟₄} {LRes₂ : 𝒟₂ ⥤ 𝒟₁} {LRes₄ : 𝒟₄ ⥤ 𝒟₃}
  {T₁ : ℋ₁ ⥤ ℋ₁} {T₃ : ℋ₃ ⥤ ℋ₃} {E₁ : ℋ₁ ⥤ ℋ₂} {E₃ : ℋ₃ ⥤ ℋ₄} {gR : ℋ₁ ⥤ ℋ₃}
  {gS : ℋ₂ ⥤ ℋ₄} {TE₁ : ℋ₁ ⥤ ℋ₂} {TE₃ : ℋ₃ ⥤ ℋ₄}

/-- The diagram chase behind
`AlgebraicGeometry.ProEtale.leftDerivedSheafExtendScalarsProjection_transpose_comparison`,
stated for arbitrary categories, functors and natural transformations: localization functors
`Qᵢ`, derived functors `L…` with counits `κ…`, derived projection maps `θᵢ` and adjunctions
`adjᵢ`, the comparison maps `α` and `β` and their homotopy category counterparts `σ` and `τ`. -/
private lemma transpose_comparison_aux
    (κT₁ : Q₁ ⋙ LT₁ ⟶ T₁ ⋙ Q₁) (κT₃ : Q₃ ⋙ LT₃ ⟶ T₃ ⋙ Q₃)
    (κE₁ : Q₁ ⋙ LE₁ ⟶ E₁ ⋙ Q₂) (κE₃ : Q₃ ⋙ LE₃ ⟶ E₃ ⋙ Q₄)
    (κgR : Q₁ ⋙ LgR ⟶ gR ⋙ Q₃) (κgS : Q₂ ⋙ LgS ⟶ gS ⋙ Q₄)
    (θ₁ : LT₁ ⟶ LE₁ ⋙ LRes₂) (θ₃ : LT₃ ⟶ LE₃ ⋙ LRes₄)
    (adj₁ : LE₁ ⊣ LRes₂) (adj₃ : LE₃ ⊣ LRes₄)
    (α : LE₁ ⋙ LgS ≅ LgR ⋙ LE₃) (β : LT₁ ⋙ LgR ⟶ LgR ⋙ LT₃)
    (cZ : Q₁ ⋙ LgR ⋙ LE₃ ⟶ gR ⋙ E₃ ⋙ Q₄)
    (hcZ : cZ = Functor.whiskerRight κgR LE₃ ≫ Functor.whiskerLeft gR κE₃)
    (cY : Q₁ ⋙ LE₁ ⋙ LgS ⟶ E₁ ⋙ gS ⋙ Q₄)
    (hcY : cY = Functor.whiskerRight κE₁ LgS ≫ Functor.whiskerLeft E₁ κgS)
    (cT : Q₁ ⋙ LT₁ ⋙ LgR ⟶ T₁ ⋙ gR ⋙ Q₃)
    (hcT : cT = Functor.whiskerRight κT₁ LgR ≫ Functor.whiskerLeft T₁ κgR)
    (cT' : Q₁ ⋙ LgR ⋙ LT₃ ⟶ gR ⋙ T₃ ⋙ Q₃)
    (hcT' : cT' = Functor.whiskerRight κgR LT₃ ≫ Functor.whiskerLeft gR κT₃)
    (σ : E₁ ⋙ gS ≅ gR ⋙ E₃) (τ : T₁ ⋙ gR ⟶ gR ⋙ T₃)
    (e₁ : T₁ ⋙ E₁ ≅ TE₁) (p₁ : TE₁ ⟶ E₁) (e₃ : T₃ ⋙ E₃ ≅ TE₃) (p₃ : TE₃ ⟶ E₃)
    (hα : ∀ K, α.hom.app (Q₁.obj K) ≫ cZ.app K = cY.app K ≫ Q₄.map (σ.hom.app K))
    (hβ : ∀ K, β.app (Q₁.obj K) ≫ cT'.app K = cT.app K ≫ Q₃.map (τ.app K))
    (htr₁ : ∀ K, LE₁.map (θ₁.app (Q₁.obj K)) ≫ adj₁.counit.app (LE₁.obj (Q₁.obj K)) ≫
        κE₁.app K =
      LE₁.map (κT₁.app K) ≫ κE₁.app (T₁.obj K) ≫ Q₂.map (e₁.hom.app K ≫ p₁.app K))
    (htr₃ : ∀ K, LE₃.map (θ₃.app (Q₃.obj K)) ≫ adj₃.counit.app (LE₃.obj (Q₃.obj K)) ≫
        κE₃.app K =
      LE₃.map (κT₃.app K) ≫ κE₃.app (T₃.obj K) ≫ Q₄.map (e₃.hom.app K ≫ p₃.app K))
    (hH : ∀ K, gS.map (e₁.hom.app K ≫ p₁.app K) ≫ σ.hom.app K =
      σ.hom.app (T₁.obj K) ≫ E₃.map (τ.app K) ≫ e₃.hom.app (gR.obj K) ≫ p₃.app (gR.obj K))
    (K : ℋ₁) :
    (LgS.map (LE₁.map (θ₁.app (Q₁.obj K)) ≫ adj₁.counit.app (LE₁.obj (Q₁.obj K))) ≫
      α.hom.app (Q₁.obj K)) ≫ cZ.app K =
    (α.hom.app (LT₁.obj (Q₁.obj K)) ≫
      LE₃.map (β.app (Q₁.obj K) ≫ θ₃.app (LgR.obj (Q₁.obj K))) ≫
      adj₃.counit.app (LE₃.obj (LgR.obj (Q₁.obj K)))) ≫ cZ.app K := by
  have hα₁ := hα K
  have hα₂ := hα (T₁.obj K)
  have hY := congrArg LgS.map (htr₁ K)
  have hZ := htr₃ (gR.obj K)
  have ha := congrArg LE₃.map (hβ K)
  have hS := κgS.naturality (e₁.hom.app K ≫ p₁.app K)
  have hϑ := congrArg LE₃.map (θ₃.naturality (κgR.app K))
  have hΨ := κE₃.naturality (τ.app K)
  have hn := α.hom.naturality (κT₁.app K)
  have hH' := congrArg Q₄.map (hH K)
  subst hcZ hcY hcT hcT'
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.map_comp, Functor.comp_map, Functor.comp_obj, Category.assoc]
    at hα₁ hα₂ hY hZ ha hS hϑ hΨ hn hH' ⊢
  rw [hα₁, reassoc_of% hY, reassoc_of% hS, hH']
  erw [← Adjunction.counit_naturality_assoc]
  rw [← reassoc_of% hϑ, hZ, reassoc_of% ha, reassoc_of% hΨ, ← reassoc_of% hn, reassoc_of% hα₂]

end ProjectionTransposeComparisonAux

end CategoryTheory

namespace AlgebraicGeometry.ProEtale

open Scheme

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory

-- `GrothendieckTopology.W.monoidal` gives the monoidality of `W` directly; the instance going
-- through enough points of the site is tried first and makes the search time out.
attribute [-instance] instIsMonoidalFunctorOppositeWOfHasSheafComposeForgetOfHasEnoughPoints

variable (R S : Type (u + 1)) [CommRing R] [CommRing S] [Algebra R S] (X : Scheme.{u})

set_option hygiene false in
/-- Extension of scalars of étale sheaves on `X`. -/
local notation "𝓔e" => Etale.sheafExtendScalars (algebraMap R S) X

set_option hygiene false in
/-- Extension of scalars of pro-étale sheaves on `X`. -/
local notation "𝓔p" => sheafExtendScalars (algebraMap R S) X

set_option hygiene false in
/-- The comparison pullback with coefficients `R`. -/
local notation "𝓝R" => ν^*(X)[ModuleCat.{u + 1} R]

set_option hygiene false in
/-- The comparison pullback with coefficients `S`. -/
local notation "𝓝S" => ν^*(X)[ModuleCat.{u + 1} S]

set_option hygiene false in
/-- The étale sheaf `S_X` of `R`-modules. -/
local notation "𝓢e" => Etale.sheafRestrictScalarsUnit R S X

set_option hygiene false in
/-- The pro-étale sheaf `S_X` of `R`-modules. -/
local notation "𝓢p" => sheafRestrictScalarsUnit R S X

section Iso

/-- The isomorphism `ν^*(S ⊗_R -) ≅ S ⊗_R ν^* -` of
`AlgebraicGeometry.ProEtale.sheafExtendScalarsCompComparisonUpperStarIso`, on homotopy
categories. -/
noncomputable def mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso :
    (𝓔e).mapHomotopyCategory (.up ℤ) ⋙ (𝓝S).mapHomotopyCategory (.up ℤ) ≅
      (𝓝R).mapHomotopyCategory (.up ℤ) ⋙ (𝓔p).mapHomotopyCategory (.up ℤ) :=
  Functor.mapHomotopyCategoryCompIso (Iso.refl _) _ ≪≫
    { hom := NatTrans.mapHomotopyCategory
        (sheafExtendScalarsCompComparisonUpperStarIso R S X).hom (.up ℤ)
      inv := NatTrans.mapHomotopyCategory
        (sheafExtendScalarsCompComparisonUpperStarIso R S X).inv (.up ℤ)
      hom_inv_id := by simp [← NatTrans.mapHomotopyCategory_comp]
      inv_hom_id := by simp [← NatTrans.mapHomotopyCategory_comp] } ≪≫
    (Functor.mapHomotopyCategoryCompIso (Iso.refl _) _).symm

/-- The counit exhibiting `L(S ⊗_R -) ⋙ ν^*` as a total left derived functor of
`S ⊗_R - ⋙ ν^*`: the counit of `L(S ⊗_R -)` followed by the identification of `D(ν^*)` with
`ν^*` applied levelwise. -/
noncomputable def leftDerivedEtaleSheafExtendScalarsComparisonCounit :
    DerivedCategory.Qh ⋙ L(𝓔e) ⋙ D(𝓝S) ⟶
      (𝓔e).mapHomotopyCategory (.up ℤ) ⋙ (𝓝S).mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh :=
  Functor.whiskerRight (𝓔e).leftDerivedFunctorCounit D(𝓝S) ≫
    Functor.whiskerLeft ((𝓔e).mapHomotopyCategory (.up ℤ)) (𝓝S).mapDerivedCategoryFactorsh.hom

instance isLeftDerivedFunctor_leftDerivedEtaleSheafExtendScalarsComparison :
    (L(𝓔e) ⋙ D(𝓝S)).IsLeftDerivedFunctor
      (leftDerivedEtaleSheafExtendScalarsComparisonCounit R S X)
      (HomotopyCategory.quasiIso _ (.up ℤ)) := by
  refine LocalizerMorphism.isLeftDerivedFunctor_of_isLeftDerivabilityStructure
    (HomotopyCategory.quasiIso _ (.up ℤ)).localizerMorphismKFlat _ (fun K ↦ ?_)
  have : IsIso ((𝓔e).leftDerivedFunctorCounit.app
      ((HomotopyCategory.quasiIso _ (.up ℤ)).localizerMorphismKFlat.functor.obj K)) :=
    (𝓔e).isIso_leftDerivedFunctorCounit_app_of_kFlat
      K.obj.as ((HomotopyCategory.kFlat_quotient_obj_iff _).1 K.property)
  simp only [leftDerivedEtaleSheafExtendScalarsComparisonCounit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  infer_instance

/-- The counit exhibiting `ν^* ⋙ L(S ⊗_R -)` as a total left derived functor of
`ν^* ⋙ S ⊗_R -`: the identification of `D(ν^*)` with `ν^*` applied levelwise followed by the
counit of `L(S ⊗_R -)`. -/
noncomputable def comparisonLeftDerivedSheafExtendScalarsCounit :
    DerivedCategory.Qh ⋙ D(𝓝R) ⋙ L(𝓔p) ⟶
      (𝓝R).mapHomotopyCategory (.up ℤ) ⋙ (𝓔p).mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh :=
  Functor.whiskerRight (𝓝R).mapDerivedCategoryFactorsh.hom L(𝓔p) ≫
    Functor.whiskerLeft ((𝓝R).mapHomotopyCategory (.up ℤ)) (𝓔p).leftDerivedFunctorCounit

/-- The counit of a left derived functor of pro-étale sheaves computed on K-flat complexes is an
isomorphism at every K-flat object of the homotopy category. -/
private lemma isIso_leftDerivedFunctorCounit_app_of_kFlat' {T : Type*} [Category T] [Abelian T]
    [HasDerivedCategory T] (F : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} R) ⥤ T)
    [F.Additive] [F.PreservesKFlatQuasiIso]
    {K : HomotopyCategory (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} R)) (.up ℤ)}
    (hK : (HomotopyCategory.quasiIso _ (.up ℤ)).kFlat K) :
    IsIso (F.leftDerivedFunctorCounit.app K) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  exact F.isIso_leftDerivedFunctorCounit_app_of_kFlat K
    ((HomotopyCategory.kFlat_quotient_obj_iff K).1 hK)

instance isLeftDerivedFunctor_comparisonLeftDerivedSheafExtendScalars :
    (D(𝓝R) ⋙ L(𝓔p)).IsLeftDerivedFunctor
      (comparisonLeftDerivedSheafExtendScalarsCounit R S X)
      (HomotopyCategory.quasiIso _ (.up ℤ)) := by
  refine LocalizerMorphism.isLeftDerivedFunctor_of_isLeftDerivabilityStructure
    (HomotopyCategory.quasiIsoLocalizerMorphism (𝓝R).kFlatMap) _ (fun K ↦ ?_)
  have : IsIso ((𝓔p).leftDerivedFunctorCounit.app (((𝓝R).mapHomotopyCategory (.up ℤ)).obj
      ((HomotopyCategory.quasiIsoLocalizerMorphism (𝓝R).kFlatMap).functor.obj K))) :=
    isIso_leftDerivedFunctorCounit_app_of_kFlat' R X 𝓔p K.property
  simp only [comparisonLeftDerivedSheafExtendScalarsCounit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  infer_instance

/-- **Derived extension of scalars commutes with the comparison pullback.** The isomorphism
`ν^*(K ⊗ᴸ_R S) ≅ (ν^* K) ⊗ᴸ_R S` of functors `D(X_ét, R) ⥤ D(X_proét, S)` induced by the
isomorphism `ν^*(S ⊗_R F) ≅ S ⊗_R ν^* F` of
`AlgebraicGeometry.ProEtale.sheafExtendScalarsCompComparisonUpperStarIso`: both composites are
total left derived functors of the two sides. -/
noncomputable def leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso :
    L(𝓔e) ⋙ D(𝓝S) ≅ D(𝓝R) ⋙ L(𝓔p) :=
  Functor.leftDerivedNatIso _ _ (leftDerivedEtaleSheafExtendScalarsComparisonCounit R S X)
    (comparisonLeftDerivedSheafExtendScalarsCounit R S X) (HomotopyCategory.quasiIso _ (.up ℤ))
    (Functor.isoWhiskerRight (mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso R S X)
      DerivedCategory.Qh)

/-- The isomorphism `leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso` is compatible
with the counits: it is induced by `ν^*(S ⊗_R F) ≅ S ⊗_R ν^* F`. -/
@[reassoc]
lemma leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso_hom_app_comp_counit
    (K : HomotopyCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)) (.up ℤ)) :
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom.app
        (DerivedCategory.Qh.obj K) ≫
        (comparisonLeftDerivedSheafExtendScalarsCounit R S X).app K =
      (leftDerivedEtaleSheafExtendScalarsComparisonCounit R S X).app K ≫
        DerivedCategory.Qh.map
          ((mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso R S X).hom.app K) :=
  Functor.leftDerivedNatTrans_app _ _ _ _ (HomotopyCategory.quasiIso _ (.up ℤ)) _ K

end Iso

section Tensor

/-- The comparison `ν^*(P ⊗ S_X) ⟶ ν^* P ⊗ S_X` on homotopy categories. -/
noncomputable abbrev mapHomotopyCategoryTensorRestrictScalarsUnitComparisonUpperStarMap :
    (tensorRight 𝓢e).mapHomotopyCategory (.up ℤ) ⋙ (𝓝R).mapHomotopyCategory (.up ℤ) ⟶
      (𝓝R).mapHomotopyCategory (.up ℤ) ⋙ (tensorRight 𝓢p).mapHomotopyCategory (.up ℤ) :=
  mapHomotopyCategoryTensorRightComparisonUpperStarMap
    (comparisonUpperStarSheafRestrictScalarsUnitMap R S X)

/-- The comparison `ν^* (K ⊗ᴸ S_X) ⟶ ν^* K ⊗ᴸ S_X` induced by the comparison
`ν^*(P ⊗ S_X) ⟶ ν^* P ⊗ S_X` of sheaves, where `- ⊗ᴸ S_X` is the left derived functor of
`- ⊗ S_X`. -/
noncomputable abbrev leftDerivedTensorRestrictScalarsUnitComparisonUpperStarMap :
    L(tensorRight 𝓢e) ⋙ D(𝓝R) ⟶ D(𝓝R) ⋙ L(tensorRight 𝓢p) :=
  leftDerivedTensorRightComparisonUpperStarMap
    (comparisonUpperStarSheafRestrictScalarsUnitMap R S X)

end Tensor

section Transpose

/-- `AlgebraicGeometry.ProEtale.sheafExtendScalarsProjectionTranspose_comparisonUpperStar` on
homotopy categories. -/
lemma mapHomotopyCategory_sheafExtendScalarsProjectionTranspose_comparisonUpperStar
    (K : HomotopyCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)) (.up ℤ)) :
    ((𝓝S).mapHomotopyCategory (.up ℤ)).map
        ((Functor.mapHomotopyCategoryCompIso (Iso.refl (tensorRight 𝓢e ⋙ 𝓔e)) (.up ℤ)).hom.app K ≫
          (NatTrans.mapHomotopyCategory (Etale.sheafExtendScalarsProjectionTranspose R S X)
            (.up ℤ)).app K) ≫
      (mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso R S X).hom.app K =
    (mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso R S X).hom.app
        (((tensorRight 𝓢e).mapHomotopyCategory (.up ℤ)).obj K) ≫
      ((𝓔p).mapHomotopyCategory (.up ℤ)).map
        ((mapHomotopyCategoryTensorRestrictScalarsUnitComparisonUpperStarMap R S X).app K) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (tensorRight 𝓢p ⋙ 𝓔p)) (.up ℤ)).hom.app
        (((𝓝R).mapHomotopyCategory (.up ℤ)).obj K) ≫
      (NatTrans.mapHomotopyCategory (sheafExtendScalarsProjectionTranspose R S X) (.up ℤ)).app
        (((𝓝R).mapHomotopyCategory (.up ℤ)).obj K) :=
  NatTrans.mapHomotopyCategory_transpose_square
    (Etale.sheafExtendScalarsProjectionTranspose R S X)
    (sheafExtendScalarsProjectionTranspose R S X)
    (sheafExtendScalarsCompComparisonUpperStarIso R S X).hom
    (tensorRestrictScalarsUnitComparisonUpperStarMap R S X)
    (sheafExtendScalarsProjectionTranspose_comparisonUpperStar R S X)
    (mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso R S X).hom rfl
    (mapHomotopyCategoryTensorRestrictScalarsUnitComparisonUpperStarMap R S X) rfl K

set_option hygiene false in
/-- Derived extension of scalars of étale sheaves. -/
local notation "Ψe" => L(Etale.sheafExtendScalars (algebraMap R S) X)

set_option hygiene false in
/-- Derived extension of scalars of pro-étale sheaves. -/
local notation "Ψp" => L(sheafExtendScalars (algebraMap R S) X)

set_option hygiene false in
/-- The derived tensor product with the étale sheaf `S_X`. -/
local notation "𝓣e" => L(tensorRight (Etale.sheafRestrictScalarsUnit R S X))

set_option hygiene false in
/-- The derived tensor product with the pro-étale sheaf `S_X`. -/
local notation "𝓣p" => L(tensorRight (sheafRestrictScalarsUnit R S X))

/-- The two sides of `leftDerivedSheafExtendScalarsProjection_transpose_comparison` agree after
composition with the counit of `ν^* ⋙ Ψ` on the image of an object of the homotopy category. -/
private lemma leftDerivedSheafExtendScalarsProjection_transpose_comparison_aux
    (K : HomotopyCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)) (.up ℤ)) :
    ((D(𝓝S)).map ((Ψe).map ((Etale.leftDerivedSheafExtendScalarsProjection R S X).app
          (DerivedCategory.Qh.obj K)) ≫
        (Etale.leftDerivedEtaleSheafExtendScalarsAdjunction (algebraMap R S) X).counit.app
          ((Ψe).obj (DerivedCategory.Qh.obj K))) ≫
      (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom.app
        (DerivedCategory.Qh.obj K)) ≫
      (comparisonLeftDerivedSheafExtendScalarsCounit R S X).app K =
    ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom.app
        ((𝓣e).obj (DerivedCategory.Qh.obj K)) ≫
      (Ψp).map ((leftDerivedTensorRestrictScalarsUnitComparisonUpperStarMap R S X).app
          (DerivedCategory.Qh.obj K) ≫
        (leftDerivedSheafExtendScalarsProjection R S X).app
          ((D(𝓝R)).obj (DerivedCategory.Qh.obj K))) ≫
      (leftDerivedSheafExtendScalarsAdjunction R S X).counit.app
        ((Ψp).obj ((D(𝓝R)).obj (DerivedCategory.Qh.obj K)))) ≫
      (comparisonLeftDerivedSheafExtendScalarsCounit R S X).app K :=
  transpose_comparison_aux
    (T₁ := (tensorRight 𝓢e).mapHomotopyCategory (.up ℤ))
    (T₃ := (tensorRight 𝓢p).mapHomotopyCategory (.up ℤ))
    (E₁ := (𝓔e).mapHomotopyCategory (.up ℤ))
    (E₃ := (𝓔p).mapHomotopyCategory (.up ℤ))
    (gR := (𝓝R).mapHomotopyCategory (.up ℤ))
    (gS := (𝓝S).mapHomotopyCategory (.up ℤ))
    (tensorRight 𝓢e).leftDerivedFunctorCounit
    (tensorRight 𝓢p).leftDerivedFunctorCounit
    (𝓔e).leftDerivedFunctorCounit
    (𝓔p).leftDerivedFunctorCounit
    (𝓝R).mapDerivedCategoryFactorsh.hom
    (𝓝S).mapDerivedCategoryFactorsh.hom
    (Etale.leftDerivedSheafExtendScalarsProjection R S X)
    (leftDerivedSheafExtendScalarsProjection R S X)
    (Etale.leftDerivedEtaleSheafExtendScalarsAdjunction (algebraMap R S) X)
    (leftDerivedSheafExtendScalarsAdjunction R S X)
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X)
    (leftDerivedTensorRestrictScalarsUnitComparisonUpperStarMap R S X)
    (comparisonLeftDerivedSheafExtendScalarsCounit R S X) rfl
    (leftDerivedEtaleSheafExtendScalarsComparisonCounit R S X) rfl
    (leftDerivedTensorRightComparisonCounit 𝓢e) rfl
    (comparisonLeftDerivedTensorRightCounit 𝓢p) rfl
    (mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso R S X)
    (mapHomotopyCategoryTensorRestrictScalarsUnitComparisonUpperStarMap R S X)
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (tensorRight 𝓢e ⋙ 𝓔e)) (.up ℤ))
    (NatTrans.mapHomotopyCategory (Etale.sheafExtendScalarsProjectionTranspose R S X) (.up ℤ))
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (tensorRight 𝓢p ⋙ 𝓔p)) (.up ℤ))
    (NatTrans.mapHomotopyCategory (sheafExtendScalarsProjectionTranspose R S X) (.up ℤ))
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso_hom_app_comp_counit R S X)
    (leftDerivedTensorRightComparisonUpperStarMap_app_comp_counit
      (comparisonUpperStarSheafRestrictScalarsUnitMap R S X))
    (Etale.leftDerivedSheafExtendScalarsProjection_transpose R S X)
    (leftDerivedSheafExtendScalarsProjection_transpose R S X)
    (mapHomotopyCategory_sheafExtendScalarsProjectionTranspose_comparisonUpperStar R S X) K

/-- **The transposed derived projection maps commute with the comparison pullback**: for `K` in
`D(X_ét, R)`, the square
```
ν^* Ψ (K ⊗ᴸ S_X) ──ν^* ϑ♯──▶ ν^* Ψ K
       │ ≅                         │ ≅
       ▼                           ▼
Ψ ν^* (K ⊗ᴸ S_X) ──▶ Ψ (ν^* K ⊗ᴸ S_X) ──ϑ♯──▶ Ψ ν^* K
```
commutes, where `ϑ♯ : Ψ (K ⊗ᴸ S_X) ⟶ Ψ K` is the transpose along `Ψ ⊣ Res` of the derived
projection map. -/
lemma leftDerivedSheafExtendScalarsProjection_transpose_comparison
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))) :
    (D(𝓝S)).map ((Ψe).map ((Etale.leftDerivedSheafExtendScalarsProjection R S X).app K) ≫
        (Etale.leftDerivedEtaleSheafExtendScalarsAdjunction (algebraMap R S) X).counit.app
          ((Ψe).obj K)) ≫
      (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom.app K =
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom.app ((𝓣e).obj K) ≫
      (Ψp).map ((leftDerivedTensorRestrictScalarsUnitComparisonUpperStarMap R S X).app K ≫
        (leftDerivedSheafExtendScalarsProjection R S X).app ((D(𝓝R)).obj K)) ≫
      (leftDerivedSheafExtendScalarsAdjunction R S X).counit.app ((Ψp).obj ((D(𝓝R)).obj K)) := by
  let γ₁ : 𝓣e ⋙ Ψe ⋙ D(𝓝S) ⟶ D(𝓝R) ⋙ Ψp :=
    Functor.whiskerRight (Functor.whiskerRight
        (Etale.leftDerivedSheafExtendScalarsProjection R S X) (Ψe) ≫
        Functor.whiskerLeft (Ψe)
          (Etale.leftDerivedEtaleSheafExtendScalarsAdjunction (algebraMap R S) X).counit)
      (D(𝓝S)) ≫ (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom
  let γ₂ : 𝓣e ⋙ Ψe ⋙ D(𝓝S) ⟶ D(𝓝R) ⋙ Ψp :=
    Functor.whiskerLeft (𝓣e) (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom ≫
      Functor.whiskerRight (leftDerivedTensorRestrictScalarsUnitComparisonUpperStarMap R S X ≫
        Functor.whiskerLeft (D(𝓝R)) (leftDerivedSheafExtendScalarsProjection R S X)) (Ψp) ≫
      Functor.whiskerLeft (D(𝓝R))
        (Functor.whiskerLeft (Ψp) (leftDerivedSheafExtendScalarsAdjunction R S X).counit)
  have h : γ₁ = γ₂ := by
    apply (D(𝓝R) ⋙ Ψp).leftDerived_ext (comparisonLeftDerivedSheafExtendScalarsCounit R S X)
      (HomotopyCategory.quasiIso _ (.up ℤ))
    ext K
    simpa [γ₁, γ₂] using leftDerivedSheafExtendScalarsProjection_transpose_comparison_aux R S X K
  simpa [γ₁, γ₂] using NatTrans.congr_app h K

end Transpose

end AlgebraicGeometry.ProEtale
