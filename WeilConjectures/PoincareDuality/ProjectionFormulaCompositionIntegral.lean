/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ExchangeFormalism.ProjectionComposition
public import WeilConjectures.PoincareDuality.ProjectionFormulaOpenImmersionIntegral
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.PushforwardDataComposition
public import WeilConjectures.TraceFormula.IntegersToPadicAlgClLowerShriek
public import WeilConjectures.Tactic.ExactByKernel
import WeilConjectures.Tactic.RflByKernel

/-!

# The integral exceptional projection morphism and the composition of lower shrieks

The exceptional projection morphism `PF_f : Rf_! T ⊗ M ⟶ Rf_! (T ⊗ Lf^* M)` of bounded
constructible `𝒪_E`-complexes is compatible with the composition isomorphisms
`R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!` and `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*`
(`ProEtale.CondensedRing.PadicIntegersRingObj.exceptionalProjection_comp`).

This is the `𝒪_E`-analogue of `ProEtale.CondensedRing.exceptionalProjection_comp`
(`WeilConjectures.PoincareDuality.ProjectionFormulaComposition`), with the same proof, in the
exchange formalism of the pushforward datum of `𝒪_E`
(`ProEtale.CondensedRing.padicIntegersPushforwardData`):

1. the exceptional projection morphism of a compactification is the exceptional projection
   morphism of the factorization in the exchange formalism
   (`homMk_exceptionalProjectionMorphismOfCompactification_eq_shriekProjection`);
2. the comparison with the chosen compactification of `f ≫ g` intertwines the exceptional
   projection morphisms
   (`boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers_hom_app_whiskerRight_comp`);
3. the composition isomorphism is that of a triangle of compactifications
   (`BoundedConstructiblePushforwardData.lowerShriekCompOfCompactifications_hom_eq`), for which
   the statement is the abstract
   `CategoryTheory.ExchangeFormalism.compIso_inv_app_whiskerRight_comp_of_eq`.

## References

* [SGA 4, Exposé XVII, 5.2.2]

-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

-- see the implementation notes of `WeilConjectures.TraceFormula.KunnethVerdierOpen`
attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ)

set_option hygiene false in
/-- The condensed ring `𝒪̲_E`. -/
local notation "𝐎" => Profinite.padicIntegersRingObj.{u} ℓ E.val

set_option hygiene false in
/-- The exchange formalism of bounded constructible `𝒪_E`-sheaves. -/
local notation "𝔽" =>
  BoundedConstructiblePushforwardData.exchangeFormalism (padicIntegersPushforwardData ℓ k E.val)

namespace PadicIntegersRingObj

/-- The categories of the exchange formalism of bounded constructible `𝒪_E`-sheaves are
monoidal. -/
noncomputable instance exchangeFormalism.monoidalCategory (X : SepFinType k) :
    MonoidalCategory ((𝔽).obj X) :=
  inferInstanceAs (MonoidalCategory Dᵇc(X.obj.left)⟦𝐎⟧)

/-- The pullbacks of the exchange formalism of bounded constructible `𝒪_E`-sheaves are
monoidal. -/
noncomputable instance exchangeFormalism.monoidal_pb {X Y : SepFinType k} (f : X ⟶ Y) :
    ((𝔽).pb f).Monoidal :=
  monoidal_boundedConstructibleUpperStar ℓ E.val f.hom

/-- The projection comparisons of the extensions by zero of the exchange formalism of bounded
constructible `𝒪_E`-sheaves are isomorphisms. -/
instance exchangeFormalism.isIso_projectionComparison {X Y : SepFinType k}
    (j : X ⟶ Y) [Fact (SepFinType.openImmersion j)] (K : (𝔽).obj X) (N : (𝔽).obj Y) :
    IsIso (((𝔽).shAdj j).projectionComparison K N) := by
  exact_by_kernel isIso_boundedConstructibleOpenImmersionProjectionComparison ℓ E.val j.hom K N

/-- The composition isomorphisms of the pullbacks of bounded constructible `𝒪_E`-complexes are
compatible with the comultiplications, in the exchange formalism. -/
lemma exchangeFormalism_δ_pbComp {X Y Z : SepFinType k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M N : (𝔽).obj Z) :
    Functor.OplaxMonoidal.δ ((𝔽).pb (f ≫ g)) M N ≫
        (((𝔽).pbComp f g).hom.app M ⊗ₘ ((𝔽).pbComp f g).hom.app N) =
      ((𝔽).pbComp f g).hom.app (M ⊗ N) ≫
        ((𝔽).pb f).map (Functor.OplaxMonoidal.δ ((𝔽).pb g) M N) ≫
          Functor.OplaxMonoidal.δ ((𝔽).pb f) (((𝔽).pb g).obj M) (((𝔽).pb g).obj N) := by
  exact_by_kernel boundedConstructibleUpperStarComp_hom_app_tensor_δ ℓ E.val f.hom g.hom M N

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] {f : X ⟶ Y}

/-- The composition isomorphism of the pullbacks of a compactification in the exchange formalism
is that of the bounded constructible pullbacks. -/
lemma exchangeFormalism_pbComp'_compactification
    (c : Compactification f.left) :
    (𝔽).pbComp' (SepFinType.homMk c.overI) (SepFinType.homMk c.overG) (SepFinType.homMk f)
        (ObjectProperty.hom_ext _ c.overI_overG) =
      eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) c.overI_overG.symm) ≪≫
        boundedConstructibleUpperStarComp _ ℓ c.overI c.overG := by
  rfl_by_kernel

/-- The exceptional projection morphism of a compactification on bounded constructible
`𝒪_E`-complexes is the exceptional projection morphism of the factorization in the exchange
formalism. -/
lemma homMk_exceptionalProjectionMorphismOfCompactification_eq_shriekProjection
    (c : Compactification f.left) (K : Dᵇc(X.left)⟦𝐎⟧) (B : Dᵇc(Y.left)⟦𝐎⟧) :
    ObjectProperty.homMk
        (X := (boundedConstructibleLowerShriekOfCompactification ℓ E.val c).obj K ⊗ B)
        (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E.val c).obj
          (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
        (exceptionalProjectionMorphismOfCompactification _ c K.obj B.obj) =
      (𝔽).shriekProjection (SepFinType.homMk c.overI) (SepFinType.homMk c.overG)
        (SepFinType.homMk f) (ObjectProperty.hom_ext _ c.overI_overG) K B := by
  rw [homMk_exceptionalProjectionMorphismOfCompactification_eq ℓ E.val c K B _
    (ι_map_eqToIso_trans_upperStarComp_inv_app_compactification ℓ E.val c B)]
  unfold ExchangeFormalism.shriekProjection
  refine congrArg₂ (· ≫ ·) (by rfl_by_kernel) (congrArg _ (congrArg₂ (· ≫ ·) (by rfl_by_kernel) ?_))
  exact congrArg (fun e : boundedConstructibleUpperStar _ ℓ f ≅
      boundedConstructibleUpperStar _ ℓ c.overG ⋙ boundedConstructibleUpperStar _ ℓ c.overI ↦
        (boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).map (K ◁ e.inv.app B))
    (exchangeFormalism_pbComp'_compactification ℓ E c).symm

section Composite

variable {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom] {g : Y ⟶ Z}

/-- The composition isomorphism of the pullbacks of a compactification of a composite in the
exchange formalism is that of the bounded constructible pullbacks. -/
lemma exchangeFormalism_pbComp'_compactification_comp
    (c : Compactification (f ≫ g).left) :
    (𝔽).pbComp' (SepFinType.homMk c.overI) (SepFinType.homMk c.overG)
        (SepFinType.homMk f ≫ SepFinType.homMk g) (ObjectProperty.hom_ext _ c.overI_overG) =
      eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) c.overI_overG.symm) ≪≫
        boundedConstructibleUpperStarComp _ ℓ c.overI c.overG := by
  rfl_by_kernel

/-- `homMk_exceptionalProjectionMorphismOfCompactification_eq_shriekProjection` for a
compactification of a composite `f ≫ g`, written with the composite `homMk f ≫ homMk g` in the
exchange formalism. -/
lemma homMk_exceptionalProjectionMorphismOfCompactification_eq_shriekProjection_comp
    (c : Compactification (f ≫ g).left) (K : Dᵇc(X.left)⟦𝐎⟧) (B : Dᵇc(Z.left)⟦𝐎⟧) :
    ObjectProperty.homMk
        (X := (boundedConstructibleLowerShriekOfCompactification ℓ E.val c).obj K ⊗ B)
        (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E.val c).obj
          (K ⊗ (boundedConstructibleUpperStar _ ℓ (f ≫ g)).obj B))
        (exceptionalProjectionMorphismOfCompactification _ c K.obj B.obj) =
      (𝔽).shriekProjection (SepFinType.homMk c.overI) (SepFinType.homMk c.overG)
        (SepFinType.homMk f ≫ SepFinType.homMk g) (ObjectProperty.hom_ext _ c.overI_overG) K B := by
  rw [homMk_exceptionalProjectionMorphismOfCompactification_eq ℓ E.val c K B _
    (ι_map_eqToIso_trans_upperStarComp_inv_app_compactification ℓ E.val c B)]
  unfold ExchangeFormalism.shriekProjection
  refine congrArg₂ (· ≫ ·) (by rfl_by_kernel) (congrArg _ (congrArg₂ (· ≫ ·) (by rfl_by_kernel) ?_))
  exact congrArg (fun e : boundedConstructibleUpperStar _ ℓ (f ≫ g) ≅
      boundedConstructibleUpperStar _ ℓ c.overG ⋙ boundedConstructibleUpperStar _ ℓ c.overI ↦
        (boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).map (K ◁ e.inv.app B))
    (exchangeFormalism_pbComp'_compactification_comp ℓ E c).symm


end Composite

section Comp

variable {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom]

/-- The triangle of factorizations of the exchange formalism attached to a triangle of
compactifications. -/
local notation "τ" => triangleShriekTriangle

/-- The exceptional projection morphism of a morphism is that of its chosen compactification. -/
lemma boundedConstructibleExceptionalProjectionMorphism_eq_homMk {X Y : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (g : X ⟶ Y) (K : Dᵇc(X.left)⟦𝐎⟧) (B : Dᵇc(Y.left)⟦𝐎⟧) :
    boundedConstructibleExceptionalProjectionMorphism ℓ E.val g K B =
      ObjectProperty.homMk
        (X := (boundedConstructibleLowerShriekOfCompactification ℓ E.val
          (compactificationOverField g)).obj K ⊗ B)
        (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E.val
          (compactificationOverField g)).obj (K ⊗ (boundedConstructibleUpperStar _ ℓ g).obj B))
        (exceptionalProjectionMorphismOfCompactification _ (compactificationOverField g)
          K.obj B.obj) :=
  rfl

variable (f : X ⟶ Y) (g : Y ⟶ Z)
  (d : Compactification ((compactificationOverField f).overG ≫
    (compactificationOverField g).overI).left)
  (hd : IsPullback (compactificationOverField f).overG d.overI
    (compactificationOverField g).overI d.overG)

set_option hygiene false in
/-- The composition isomorphism `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!` of `𝒪_E`-complexes attached to the chosen
compactifications of `f` and `g` and to `d`. -/
local notation "𝐂" =>
  BoundedConstructiblePushforwardData.lowerShriekCompOfCompactifications
    (isIsoRefinementPushforward_padicIntegersPushforwardData ℓ k E.val)
    (compactificationOverField f) (compactificationOverField g) d hd

/-- The exceptional projection morphism of the second factor of the triangle of the chosen
compactifications, in the exchange formalism. -/
private lemma exceptionalProjection_snd_eq_shriekProjection (T : Dᵇc(X.left)⟦𝐎⟧)
    (B : Dᵇc(Z.left)⟦𝐎⟧) :
    boundedConstructibleExceptionalProjectionMorphism ℓ E.val g
        ((boundedConstructibleLowerShriek ℓ E.val f).obj T) B =
      @ExchangeFormalism.shriekProjection _ _ _ (𝔽) _ _ _ _ _
        (τ (triangleOfCompactifications _ _ d hd)).i₂
        (τ (triangleOfCompactifications _ _ d hd)).fact_i₂
        (τ (triangleOfCompactifications _ _ d hd)).p₂ (SepFinType.homMk g)
        (ObjectProperty.hom_ext _ (compactificationOverField g).overI_overG)
        (@exchangeFormalism.isIso_projectionComparison ℓ _ k _ _ _ E _ _
          (τ (triangleOfCompactifications _ _ d hd)).i₂
          (τ (triangleOfCompactifications _ _ d hd)).fact_i₂)
        ((@ExchangeFormalism.shriek _ _ _ (𝔽) _ _ _ (τ (triangleOfCompactifications _ _ d hd)).i₁
          (τ (triangleOfCompactifications _ _ d hd)).fact_i₁
          (τ (triangleOfCompactifications _ _ d hd)).p₁).obj T) B := by
  rw [boundedConstructibleExceptionalProjectionMorphism_eq_homMk ℓ E g]
  exact homMk_exceptionalProjectionMorphismOfCompactification_eq_shriekProjection ℓ E
    (compactificationOverField g) ((boundedConstructibleLowerShriek ℓ E.val f).obj T) B

/-- The exceptional projection morphism of the first factor of the triangle of the chosen
compactifications, in the exchange formalism. -/
private lemma exceptionalProjection_fst_eq_shriekProjection (T : Dᵇc(X.left)⟦𝐎⟧)
    (B : Dᵇc(Z.left)⟦𝐎⟧) :
    boundedConstructibleExceptionalProjectionMorphism ℓ E.val f T
        ((boundedConstructibleUpperStar _ ℓ g).obj B) =
      @ExchangeFormalism.shriekProjection _ _ _ (𝔽) _ _ _ _ _
          (τ (triangleOfCompactifications _ _ d hd)).i₁
          (τ (triangleOfCompactifications _ _ d hd)).fact_i₁
          (τ (triangleOfCompactifications _ _ d hd)).p₁ (SepFinType.homMk f)
          (ObjectProperty.hom_ext _ (compactificationOverField f).overI_overG)
          (@exchangeFormalism.isIso_projectionComparison ℓ _ k _ _ _ E _ _
            (τ (triangleOfCompactifications _ _ d hd)).i₁
            (τ (triangleOfCompactifications _ _ d hd)).fact_i₁) T
          (((𝔽).pb (SepFinType.homMk g)).obj B) := by
  rw [boundedConstructibleExceptionalProjectionMorphism_eq_homMk ℓ E f]
  exact homMk_exceptionalProjectionMorphismOfCompactification_eq_shriekProjection ℓ E
    (compactificationOverField f) T ((boundedConstructibleUpperStar _ ℓ g).obj B)

/-- `exceptionalProjection_fst_eq_shriekProjection` followed by the identification of
`T ⊗ f^* g^* B` in the exchange formalism with its bounded constructible form. -/
private lemma exceptionalProjection_fst_eq_shriekProjection_comp_eqToHom (T : Dᵇc(X.left)⟦𝐎⟧)
    (B : Dᵇc(Z.left)⟦𝐎⟧) :
    boundedConstructibleExceptionalProjectionMorphism ℓ E.val f T
        ((boundedConstructibleUpperStar _ ℓ g).obj B) =
      @ExchangeFormalism.shriekProjection _ _ _ (𝔽) _ _ _ _ _
          (τ (triangleOfCompactifications _ _ d hd)).i₁
          (τ (triangleOfCompactifications _ _ d hd)).fact_i₁
          (τ (triangleOfCompactifications _ _ d hd)).p₁ (SepFinType.homMk f)
          (ObjectProperty.hom_ext _ (compactificationOverField f).overI_overG)
          (@exchangeFormalism.isIso_projectionComparison ℓ _ k _ _ _ E _ _
            (τ (triangleOfCompactifications _ _ d hd)).i₁
            (τ (triangleOfCompactifications _ _ d hd)).fact_i₁) T
          (((𝔽).pb (SepFinType.homMk g)).obj B) ≫
      (@ExchangeFormalism.shriek _ _ _ (𝔽) _ _ _ (τ (triangleOfCompactifications _ _ d hd)).i₁
        (τ (triangleOfCompactifications _ _ d hd)).fact_i₁
        (τ (triangleOfCompactifications _ _ d hd)).p₁).map
          (eqToHom (rfl : T ⊗ ((𝔽).pb (SepFinType.homMk f)).obj
              (((𝔽).pb (SepFinType.homMk g)).obj B) =
            (T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj
              ((boundedConstructibleUpperStar _ ℓ g).obj B) : Dᵇc(X.left)⟦𝐎⟧))) :=
  (exceptionalProjection_fst_eq_shriekProjection ℓ E f g d hd T B).trans
    (by rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id])

omit d hd in
/-- Whiskering by `T` in the exchange formalism, followed by the identification of
`T ⊗ f^* g^* M` with its bounded constructible form. -/
private lemma whiskerLeft_eq_comp_eqToHom (T : Dᵇc(X.left)⟦𝐎⟧) (M : Dᵇc(Z.left)⟦𝐎⟧)
    (s : (boundedConstructibleUpperStar _ ℓ (f ≫ g)).obj M ⟶
      (boundedConstructibleUpperStar _ ℓ g ⋙ boundedConstructibleUpperStar _ ℓ f).obj M)
    (h : T ⊗ ((𝔽).pb (SepFinType.homMk g) ⋙ (𝔽).pb (SepFinType.homMk f)).obj M =
      (T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj
        ((boundedConstructibleUpperStar _ ℓ g).obj M) : Dᵇc(X.left)⟦𝐎⟧)) :
    (T ◁ s : T ⊗ _ ⟶ T ⊗ _) =
      @MonoidalCategoryStruct.whiskerLeft ((𝔽).obj (SepFinType.mk X)) _ _ T
        (((𝔽).pb (SepFinType.homMk f ≫ SepFinType.homMk g)).obj M)
        (((𝔽).pb (SepFinType.homMk g) ⋙ (𝔽).pb (SepFinType.homMk f)).obj M) s ≫
          eqToHom h := by
  rw [eqToHom_refl, Category.comp_id]

-- Comparing the two compactification triangles unfolds the lower shriek definitions.
/-- **The exceptional projection morphism is compatible with the composition isomorphism attached
to compactifications**: for the chosen compactifications of
`f` and `g` and a compactification `d` of `p ≫ j` with cartesian square, through the
composition isomorphism `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!` attached to them, the exceptional projection
morphism of `f ≫ g` is that of `g` followed by `Rg_!` of that of `f`. -/
theorem exceptionalProjection_comp_of_compactifications
    [IsIso ((padicIntegersPushforwardData ℓ k E.val).lowerStarOpenImmersionLowerShriekExchange hd)]
    [IsIso ((padicIntegersPushforwardData ℓ k E.val).lowerStarOpenImmersionLowerShriekExchange
      (Compactification.Triangle.isPullback_over (triangleOfCompactifications _ _ d hd)))]
    (T : Dᵇc(X.left)⟦𝐎⟧) (M : Dᵇc(Z.left)⟦𝐎⟧) :
    boundedConstructibleExceptionalProjectionMorphism ℓ E.val (f ≫ g) T M ≫
        (boundedConstructibleLowerShriek ℓ E.val (f ≫ g)).map
          (T ◁ (boundedConstructibleUpperStarComp _ ℓ f g).hom.app M) =
      𝐂.hom.app
          T ▷ M ≫
        boundedConstructibleExceptionalProjectionMorphism ℓ E.val g
          ((boundedConstructibleLowerShriek ℓ E.val f).obj T) M ≫
        (boundedConstructibleLowerShriek ℓ E.val g).map
          (boundedConstructibleExceptionalProjectionMorphism ℓ E.val f T
            ((boundedConstructibleUpperStar _ ℓ g).obj M)) ≫
        𝐂.inv.app
          (T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj
            ((boundedConstructibleUpperStar _ ℓ g).obj M)) := by
  have := (padicIntegersPushforwardData ℓ k E.val).isIso_baseChange_triangleShriekTriangle
    (triangleOfCompactifications _ _ d hd)
  have := (padicIntegersPushforwardData ℓ k E.val).isIso_exchange_triangleShriekTriangle
    (triangleOfCompactifications _ _ d hd)
  have hhom := (padicIntegersPushforwardData ℓ k E.val).lowerShriekCompOfCompactifications_hom_eq
    (compactificationOverField f) (compactificationOverField g) d hd
    (isIsoRefinementPushforward_padicIntegersPushforwardData ℓ k E.val)
  rw [← boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers_eq_pushforwardData]
    at hhom
  have hinv : 𝐂.inv = ((𝔽).compIso (τ (triangleOfCompactifications _ _ d hd))).hom ≫
        (boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers ℓ E.val
          (compactificationOverField (f ≫ g)) ((compactificationOverField f).overComp
            (compactificationOverField g) d)).inv := by
    rw [← cancel_epi 𝐂.hom, Iso.hom_inv_id, hhom]
    simp
  rw [hhom, hinv]
  simp only [NatTrans.comp_app, comp_whiskerRight, Category.assoc]
  -- cancel the comparison `J` of the chosen compactification of `f ≫ g` with the composite one
  rw [← cancel_mono ((boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers ℓ E.val
    (compactificationOverField (f ≫ g)) ((compactificationOverField f).overComp
      (compactificationOverField g) d)).hom.app (T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj
        ((boundedConstructibleUpperStar _ ℓ g).obj M)))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hn := (boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers ℓ E.val
    (compactificationOverField (f ≫ g)) ((compactificationOverField f).overComp
      (compactificationOverField g) d)).hom.naturality
      (X := T ⊗ (boundedConstructibleUpperStar _ ℓ (f ≫ g)).obj M)
      (Y := T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj
        ((boundedConstructibleUpperStar _ ℓ g).obj M))
      (T ◁ (boundedConstructibleUpperStarComp _ ℓ f g).hom.app M)
  erw [hn]
  have hJ :=
    boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers_hom_app_whiskerRight_comp ℓ
      E.val (compactificationOverField (f ≫ g)) ((compactificationOverField f).overComp
      (compactificationOverField g) d) T M
  refine ((reassoc_of% hJ) _).symm.trans ?_
  refine congrArg (_ ≫ ·) ?_
  -- the composition isomorphism of the triangle of compactifications; the statement is in the
  -- spelling of the exchange formalism, see `exact_by_kernel`
  exact_by_kernel ((𝔽).compIso_inv_app_whiskerRight_comp_of_eq
    (instMonoidal := exchangeFormalism.monoidalCategory ℓ (k := k) E)
    (instMonoidalPb := @exchangeFormalism.monoidal_pb ℓ _ k _ _ _ E)
    (exchangeFormalism_δ_pbComp ℓ E)
    (τ (triangleOfCompactifications _ _ d hd))
    (hbc := (padicIntegersPushforwardData ℓ k E.val).isIso_baseChange_triangleShriekTriangle
      (triangleOfCompactifications _ _ d hd))
    (hex := (padicIntegersPushforwardData ℓ k E.val).isIso_exchange_triangleShriekTriangle
      (triangleOfCompactifications _ _ d hd))
    (f := SepFinType.homMk f) (g := SepFinType.homMk g)
    (ObjectProperty.hom_ext _ (compactificationOverField f).overI_overG)
    (ObjectProperty.hom_ext _ (compactificationOverField g).overI_overG)
    (ObjectProperty.hom_ext _ (Compactification.Triangle.overCfg
      (triangleOfCompactifications _ _ d hd)).overI_overG) T M
    (T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj ((boundedConstructibleUpperStar _ ℓ g).obj M) :
      Dᵇc(X.left)⟦𝐎⟧) rfl
    (ObjectProperty.homMk (exceptionalProjectionMorphismOfCompactification _
      ((compactificationOverField f).overComp (compactificationOverField g) d) T.obj M.obj))
    (homMk_exceptionalProjectionMorphismOfCompactification_eq_shriekProjection_comp ℓ E _ T M)
    ((boundedConstructibleUpperStarComp _ ℓ f g).hom.app M :
      (boundedConstructibleUpperStar _ ℓ (f ≫ g)).obj M ⟶ _)
    (congrArg (fun e : boundedConstructibleUpperStar _ ℓ (f ≫ g) ≅
      boundedConstructibleUpperStar _ ℓ g ⋙ boundedConstructibleUpperStar _ ℓ f ↦ e.hom.app M)
      (by rfl_by_kernel))
    (T ◁ (boundedConstructibleUpperStarComp _ ℓ f g).hom.app M)
    (whiskerLeft_eq_comp_eqToHom ℓ E f g T M _ _)
    ((@ExchangeFormalism.shriek _ _ _ (𝔽) _ _ _ (τ (triangleOfCompactifications _ _ d hd)).i
      (τ (triangleOfCompactifications _ _ d hd)).fact_i
      (τ (triangleOfCompactifications _ _ d hd)).p).map
        (T ◁ (boundedConstructibleUpperStarComp _ ℓ f g).hom.app M)) rfl
    (boundedConstructibleExceptionalProjectionMorphism ℓ E.val g
      ((boundedConstructibleLowerShriek ℓ E.val f).obj T) M)
    (by exact_by_kernel exceptionalProjection_snd_eq_shriekProjection ℓ E f g d hd T M)
    (boundedConstructibleExceptionalProjectionMorphism ℓ E.val f T
      ((boundedConstructibleUpperStar _ ℓ g).obj M))
    (by exact_by_kernel
      exceptionalProjection_fst_eq_shriekProjection_comp_eqToHom ℓ E f g d hd T M)).symm

omit d hd in
/-- **The exceptional projection morphism is compatible with composition**: through the
composition isomorphisms
`R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!` and `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*`, the exceptional projection morphism of
`f ≫ g` is that of `g` followed by `Rg_!` of that of `f`. -/
theorem exceptionalProjection_comp
    (T : Dᵇc(X.left)⟦𝐎⟧) (M : Dᵇc(Z.left)⟦𝐎⟧) :
    boundedConstructibleExceptionalProjectionMorphism ℓ E.val (f ≫ g) T M ≫
        (boundedConstructibleLowerShriek ℓ E.val (f ≫ g)).map
          (T ◁ (boundedConstructibleUpperStarComp _ ℓ f g).hom.app M) =
      (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g).hom.app T ▷ M ≫
        boundedConstructibleExceptionalProjectionMorphism ℓ E.val g
          ((boundedConstructibleLowerShriek ℓ E.val f).obj T) M ≫
        (boundedConstructibleLowerShriek ℓ E.val g).map
          (boundedConstructibleExceptionalProjectionMorphism ℓ E.val f T
            ((boundedConstructibleUpperStar _ ℓ g).obj M)) ≫
        (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g).inv.app
          (T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj
            ((boundedConstructibleUpperStar _ ℓ g).obj M)) := by
  have hd := (Compactification.exists_isPullback_overG_overI (compactificationOverField f)
    (compactificationOverField g)).choose_spec
  have := isIso_padicIntegersPushforwardData_lowerStarOpenImmersionLowerShriekExchange ℓ E k hd
  have := isIso_padicIntegersPushforwardData_lowerStarOpenImmersionLowerShriekExchange ℓ E k
    (Compactification.Triangle.isPullback_over (triangleOfCompactifications _ _ _ hd))
  have h := exceptionalProjection_comp_of_compactifications ℓ E f g _ hd T M
  rw [← boundedConstructibleLowerShriekComp_padicIntegers_eq_pushforwardData ℓ E k f g] at h
  exact h

end Comp

end PadicIntegersRingObj

end AlgebraicGeometry.ProEtale.CondensedRing
