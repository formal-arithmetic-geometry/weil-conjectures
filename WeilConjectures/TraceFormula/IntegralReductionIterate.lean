/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.FrobeniusCorrespondenceOperator
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarCoherence
public import WeilConjectures.TraceFormula.IntegralCompactPullback
public import WeilConjectures.TraceFormula.IntegralPointUnitEnd

/-!

# Reduction modulo `ℓⁿ` of integral Frobenius correspondences

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ` with ring of integers `𝒪_E`, `K` a bounded
constructible `𝒪_E`-complex on `X` and `θ : LΦ^* K ⟶ K` an integral Frobenius correspondence.
Write `K_n` for the reduction of `K` modulo `ℓⁿ`, read on the small étale site
(`ProEtale.CondensedRing.etaleReduction`). This file defines the reduction
`θ̄_n : LΦ^* K_n ⟶ K_n` of `θ` and shows that the reductions of the iterates `θ_m` and of the
stalk maps `θ_{m,x}` are those of `θ̄_n`.

## Main results

- `ProEtale.CondensedRing.PadicIntegersRingObj.etaleReductionFrobenius`: the reduction
  `θ̄_n : LΦ^* K_n ⟶ K_n`.
- `ProEtale.CondensedRing.PadicIntegersRingObj.pointReduction`: the reduction modulo `ℓⁿ` on the
  point, followed by the derived global sections, `N ↦ RΓ(s, N_{𝒪_E ⧸ ℓⁿ})`.
- `ProEtale.CondensedRing.PadicIntegersRingObj.etaleReduction_map_frobeniusCoefficientIterate`,
  `ProEtale.CondensedRing.PadicIntegersRingObj.pointReduction_map_graphStalkMap`: the reductions
  of the iterates `θ_m` and of the stalk maps `θ_{m,x}` are those of `θ̄_n`.

## Implementation details

The compatibility with the iterates comes from the composition and identity laws of the
pullback comparisons (`ProEtale.CondensedRing.etaleReductionUpperStarIso_hom_app_comp`,
`ProEtale.CondensedRing.etaleReductionUpperStarIso_hom_app_id`).

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The reduction `𝒪_E →+* 𝒪_E ⧸ ℓⁿ`, with values in the universe-lifted coefficient ring of the
étale reduction. -/
noncomputable def integersModPowCoeffMk : integers ℓ E.val →+* integersModPowCoeff.{u} ℓ E.val n :=
  ULift.ringEquiv.symm.toRingHom.comp (integersModPowMk ℓ E.val n)

/-- The reduction `θ̄_n : LΦ^* K_n ⟶ K_n` modulo `ℓⁿ` of a morphism `θ : LΦ^* K ⟶ K` of bounded
constructible `𝒪_E`-complexes, read on the small étale site. -/
noncomputable def etaleReductionFrobenius {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ Φ).obj K ⟶ K) :
    L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) Φ.left).obj
        ((etaleReduction ℓ E.val n X).obj K) ⟶ (etaleReduction ℓ E.val n X).obj K :=
  (etaleReductionUpperStarIso ℓ E.val n Φ).inv.app K ≫ (etaleReduction ℓ E.val n X).map θ

attribute [local instance] boundedConstructibleBraiding DerivedCategory.braidedCategory'

variable (k) in
/-- The reduction modulo `ℓⁿ` on the point `s = Spec k`, followed by the derived global sections:
`Dᵇc(s)⟦𝒪_E⟧ ⥤ D(𝒪_E ⧸ ℓⁿ)`, `N ↦ RΓ(s, N_{𝒪_E ⧸ ℓⁿ})`. -/
noncomputable abbrev pointReduction :
    Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧ ⥤
      DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) :=
  etaleReduction ℓ E.val n (point k) ⋙
    Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
      (point k).left

/-- `etaleReduction_map_frobeniusCoefficientIterate` for `m = 0`. -/
private lemma etaleReduction_map_frobeniusCoefficientIterate_zero {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ Φ).obj K ⟶ K) :
    (etaleReduction ℓ E.val n X).map (frobeniusCoefficientIterate θ 0) =
      (etaleReductionUpperStarIso ℓ E.val n (frobeniusIterate Φ 0)).hom.app K ≫
        (eqToHom (congrArg (fun g ↦ (L(Etale.upperStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) g)).obj
            ((etaleReduction ℓ E.val n X).obj K)) (frobeniusIterate_left Φ 0)) :
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            (frobeniusIterate Φ 0).left)).obj ((etaleReduction ℓ E.val n X).obj K) ⟶
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            (ProEtale.iterateHom Φ.left 0))).obj ((etaleReduction ℓ E.val n X).obj K)) ≫
        Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) 0 := by
  have h₀ := etaleReductionUpperStarIso_hom_app_eqToHom ℓ E.val n (frobeniusIterate_zero Φ) K
  have hid := etaleReductionUpperStarIso_hom_app_id ℓ E.val n K
  simp only [frobeniusCoefficientIterate, CategoryTheory.Functor.map_comp,
    Etale.weilDatumIterate_zero]
  have h₁ := congrArg (fun t ↦ (etaleReduction ℓ E.val n X).map
    (eqToHom (congrArg (fun f ↦ (boundedConstructibleUpperStar
      (Profinite.padicIntegersRingObj ℓ E.val) ℓ f).obj K) (frobeniusIterate_zero Φ))) ≫ t)
      hid.symm
  exact h₁.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun t ↦ t ≫ (Etale.leftDerivedUpperStarId
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) X.left).hom.app
        ((etaleReduction ℓ E.val n X).obj K)) h₀).trans (Category.assoc _ _ _)))

/-- `etaleReduction_map_frobeniusCoefficientIterate` for `m + 1`, from the case `m`. -/
private lemma etaleReduction_map_frobeniusCoefficientIterate_succ {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ Φ).obj K ⟶ K)
    (m : ℕ)
    (ih :
    (etaleReduction ℓ E.val n X).map (frobeniusCoefficientIterate θ m) =
      (etaleReductionUpperStarIso ℓ E.val n (frobeniusIterate Φ m)).hom.app K ≫
        (eqToHom (congrArg (fun g ↦ (L(Etale.upperStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) g)).obj
            ((etaleReduction ℓ E.val n X).obj K)) (frobeniusIterate_left Φ m)) :
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            (frobeniusIterate Φ m).left)).obj ((etaleReduction ℓ E.val n X).obj K) ⟶
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            (ProEtale.iterateHom Φ.left m))).obj ((etaleReduction ℓ E.val n X).obj K)) ≫
        Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m) :
    (etaleReduction ℓ E.val n X).map (frobeniusCoefficientIterate θ (m + 1)) =
      (etaleReductionUpperStarIso ℓ E.val n (frobeniusIterate Φ (m + 1))).hom.app K ≫
        (eqToHom (congrArg (fun g ↦ (L(Etale.upperStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) g)).obj
            ((etaleReduction ℓ E.val n X).obj K)) (frobeniusIterate_left Φ (m + 1))) :
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            (frobeniusIterate Φ (m + 1)).left)).obj ((etaleReduction ℓ E.val n X).obj K) ⟶
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            (ProEtale.iterateHom Φ.left (m + 1)))).obj ((etaleReduction ℓ E.val n X).obj K)) ≫
        Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) (m + 1) := by
  have hc := etaleReductionUpperStarIso_hom_app_comp ℓ E.val n Φ (frobeniusIterate Φ m) K
  have he := etaleReductionUpperStarIso_hom_app_eqToHom ℓ E.val n (frobeniusIterate_succ Φ m) K
  have hn := (etaleReductionUpperStarIso ℓ E.val n Φ).hom.naturality
    (frobeniusCoefficientIterate θ m)
  have hθ : (etaleReduction ℓ E.val n X).map θ =
      (etaleReductionUpperStarIso ℓ E.val n Φ).hom.app K ≫ etaleReductionFrobenius ℓ E n θ := by
    simp [etaleReductionFrobenius]
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  simp only [frobeniusCoefficientIterate, CategoryTheory.Functor.map_comp,
    Etale.weilDatumIterate_succ]
  simp only [hθ, reassoc_of% hn, ih, CategoryTheory.Functor.map_comp, Category.assoc]
  simp only [← reassoc_of% hc, reassoc_of% he]
  have key := Etale.eqToHom_comp_leftDerivedUpperStarComp_hom_app
    (Λ := integersModPowCoeff.{u} ℓ E.val n) Φ.left (g₂' := ProEtale.iterateHom Φ.left m)
    (g₁₂' := ProEtale.iterateHom Φ.left (m + 1)) (frobeniusIterate_left Φ m)
    (by rw [ProEtale.iterateHom_succ, frobeniusIterate_left]; rfl) rfl
    (ProEtale.iterateHom_succ Φ.left m) ((etaleReduction ℓ E.val n X).obj K)
  simp only [← key]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- The reduction modulo `ℓⁿ` of the iterate `θ_m : LΦ_m^* K ⟶ K` of an integral Frobenius
correspondence is the iterate `(θ̄_n)_m` of its reduction, through the pullback comparison of the
reduction. -/
theorem etaleReduction_map_frobeniusCoefficientIterate {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ Φ).obj K ⟶ K)
    (m : ℕ) :
    (etaleReduction ℓ E.val n X).map (frobeniusCoefficientIterate θ m) =
      (etaleReductionUpperStarIso ℓ E.val n (frobeniusIterate Φ m)).hom.app K ≫
        (eqToHom (congrArg (fun g ↦ (L(Etale.upperStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) g)).obj
            ((etaleReduction ℓ E.val n X).obj K)) (frobeniusIterate_left Φ m)) :
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            (frobeniusIterate Φ m).left)).obj ((etaleReduction ℓ E.val n X).obj K) ⟶
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            (ProEtale.iterateHom Φ.left m))).obj ((etaleReduction ℓ E.val n X).obj K)) ≫
        Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m := by
  induction m with
  | zero => exact etaleReduction_map_frobeniusCoefficientIterate_zero ℓ E n θ
  | succ m ih => exact etaleReduction_map_frobeniusCoefficientIterate_succ ℓ E n θ m ih

/-- The reduction modulo `ℓⁿ` of the stalk map `θ_{m,x}` of an integral Frobenius correspondence
at a rational point `x` fixed by `Φ_m`, before taking sections over the point. -/
private lemma etaleReduction_map_graphStalkMap {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ Φ).obj K ⟶ K)
    (m : ℕ) (x : FixedPoint Φ m) (hx : x.val.left ≫ ProEtale.iterateHom Φ.left m = x.val.left) :
    (etaleReduction ℓ E.val n (point k)).map
        (graphStalkMap K (frobeniusIterate Φ m) (frobeniusCoefficientIterate θ m) x.val x.property)
            ≫
      (etaleReductionUpperStarIso ℓ E.val n x.val).hom.app K =
    (etaleReductionUpperStarIso ℓ E.val n x.val).hom.app K ≫
      (Etale.leftDerivedUpperStarComp _ x.val.left (ProEtale.iterateHom Φ.left m) x.val.left
        hx.symm).hom.app ((etaleReduction ℓ E.val n X).obj K) ≫
      L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) x.val.left).map
        (Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m) := by
  have hc := etaleReductionUpperStarIso_hom_app_comp ℓ E.val n x.val (frobeniusIterate Φ m) K
  have he := etaleReductionUpperStarIso_hom_app_eqToHom ℓ E.val n x.property.symm K
  have hn := (etaleReductionUpperStarIso ℓ E.val n x.val).hom.naturality
    (frobeniusCoefficientIterate θ m)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  simp only [graphStalkMap, CategoryTheory.Functor.map_comp, Category.assoc]
  simp only [hn, etaleReduction_map_frobeniusCoefficientIterate,
    CategoryTheory.Functor.map_comp]
  simp only [← reassoc_of% hc, reassoc_of% he]
  have key := Etale.eqToHom_comp_leftDerivedUpperStarComp_hom_app
    (Λ := integersModPowCoeff.{u} ℓ E.val n) x.val.left (g₂' := ProEtale.iterateHom Φ.left m)
    (g₁₂' := x.val.left) (frobeniusIterate_left Φ m)
    (by rw [← Over.comp_left, x.property]) rfl hx.symm ((etaleReduction ℓ E.val n X).obj K)
  simp only [← key]
  simp only [Category.assoc]

/-- **The reduction of the stalk maps**: the reduction modulo `ℓⁿ` of the stalk map `θ_{m,x}` of an
integral Frobenius correspondence at a rational point `x` fixed by `Φ_m` is the stalk map
`(θ̄_n)_{m,x}`, through the pullback comparison `RΓ(s, (x^* K)_{𝒪_E ⧸ ℓⁿ}) ≅ RΓ(s, x^* K_n)`. -/
theorem pointReduction_map_graphStalkMap {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ Φ).obj K ⟶ K)
    (m : ℕ) (x : FixedPoint Φ m) :
    (pointReduction ℓ k E n).map
        (graphStalkMap K (frobeniusIterate Φ m) (frobeniusCoefficientIterate θ m) x.val x.property)
            ≫
      (Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
        (point k).left).map ((etaleReductionUpperStarIso ℓ E.val n x.val).hom.app K) =
    (Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
        (point k).left).map ((etaleReductionUpperStarIso ℓ E.val n x.val).hom.app K) ≫
      Etale.frobeniusStalkMap (x := x.val.left) (h := ProEtale.iterateHom Φ.left m)
        (by rw [ProEtale.iterateHom, ← frobeniusIterate_left, ← Over.comp_left, x.property])
        (Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m) := by
  simp only [pointReduction, Functor.comp_map, Etale.frobeniusStalkMap,
    ← CategoryTheory.Functor.map_comp]
  exact congrArg (Etale.rightDerivedGlobalSections
    (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) (point k).left).map
      (etaleReduction_map_graphStalkMap ℓ E n θ m x
        (by rw [ProEtale.iterateHom, ← frobeniusIterate_left, ← Over.comp_left, x.property]))

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
