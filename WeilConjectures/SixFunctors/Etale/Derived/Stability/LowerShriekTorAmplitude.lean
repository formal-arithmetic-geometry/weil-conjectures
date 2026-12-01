/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekIndependenceUnbounded
public import WeilConjectures.SixFunctors.Etale.Derived.ProjectionFormula.Torsion
public import WeilConjectures.SixFunctors.Etale.Derived.Stability.DirectImage
public import WeilConjectures.Compactification.Dense
public import WeilConjectures.Compactification.RefinementPullback
public import WeilConjectures.AlgebraicGeometry.DenseCompactification

/-!
# Compactly supported direct image of torsion complexes over a Noetherian ring

Let `Λ` be a Noetherian ring (for instance `𝒪_E`) and `f : X ⟶ Y` a morphism of finite-type
schemes over a field `k` admitting a compactification. This file shows that `Rf_!` carries a
bounded constructible complex `K ∈ D(X_ét, Λ)` killed by an ideal `J` with `Λ ⧸ J` finite of
exponent invertible on `Y`, with Tor amplitude in `[a, b]`, to a bounded constructible complex
with Tor amplitude in `[a, b + 2d]`, where `dim X ≤ d`.

## Main statements

- `AlgebraicGeometry.Etale.isIso_rightDerivedLowerShriekOfCompactificationComparison_app`: the
  comparison of the lower shrieks attached to a refinement of compactifications is an
  isomorphism at bounded below objects killed by a nonzero integer, for any coefficient ring.
- `AlgebraicGeometry.Etale.boundedConstructible_and_torAmplitudeIn_rightDerivedLowerShriek`:
  the constructibility and the Tor amplitude bound for `Rf_!`.

## Implementation details

The bound uses the dimension of `X`, not that of the chosen compactification `X ⟶ Z ⟶ Y`, which
may be larger. The lower shriek is therefore first moved to the dense refinement of the chosen
compactification, the scheme-theoretic closure of `X` in `Z`, which has the dimension of `X`.
Proper base change is only available for torsion objects when `Λ` is not itself torsion, so the
comparison of the two lower shrieks is shown to be invertible at torsion objects only.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable {Λ : Type (u + 1)} [CommRing Λ]

set_option hygiene false in
/-- The derived category `D(X_ét, Λ)`. -/
local notation "𝐃(" X ")" =>
  DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))

section Refinement

variable {X Y : Scheme.{u}} {f : X ⟶ Y} {c d : Compactification f} (r : c.Refinement d)

/-- For a refinement `r : c.Refinement d` of compactifications whose square over `X` is cartesian,
the unit `j_! K ⟶ Rq_* q^* j_! K` of `D(q^*) ⊣ Rq_*`, for `q = r.hom` and `j = d.i`, is an
isomorphism at a bounded below object `K` killed by a nonzero integer. -/
theorem isIso_mapDerivedUpperStarLowerStarAdjunction_unit_app_openImmersionLowerShriek_of_nsmul
    (hcart : IsPullback c.i (𝟙 X) r.hom d.i) (K : 𝐃(X)) (n : ℤ) [K.IsGE n] {N : ℕ}
    (hN : N ≠ 0) (hK : N • 𝟙 K = 0) :
    IsIso ((Etale.mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) r.hom).unit.app
      (D((d.i)_!open[ModuleCat.{u + 1} Λ]).obj K)) := by
  apply isIso_of_isIso_mapDerivedCategoryUpperStar_map _ d.i d.i.closedComplement
    d.i.range_closedComplement
  · have : D((d.i)_!open[ModuleCat.{u + 1} Λ]).Full :=
      (derivedOpenImmersionLowerShriekUpperStarAdjunction _ d.i).fullyFaithfulLOfIsIsoUnit.full
    have : D((d.i)_!open[ModuleCat.{u + 1} Λ]).Faithful :=
      (derivedOpenImmersionLowerShriekUpperStarAdjunction _ d.i).fullyFaithfulLOfIsIsoUnit.faithful
    have : D((c.i)_!open[ModuleCat.{u + 1} Λ]).Full :=
      (derivedOpenImmersionLowerShriekUpperStarAdjunction _ c.i).fullyFaithfulLOfIsIsoUnit.full
    have : D((c.i)_!open[ModuleCat.{u + 1} Λ]).Faithful :=
      (derivedOpenImmersionLowerShriekUpperStarAdjunction _ c.i).fullyFaithfulLOfIsIsoUnit.faithful
    have : (D((d.i)_!open[ModuleCat.{u + 1} Λ]) ⋙ D((r.hom)^*[ModuleCat.{u + 1} Λ])).Full :=
      Functor.Full.of_iso (refinementLowerShriekBaseChangeDerivedIso _ r hcart)
    have : (D((d.i)_!open[ModuleCat.{u + 1} Λ]) ⋙ D((r.hom)^*[ModuleCat.{u + 1} Λ])).Faithful :=
      Functor.Faithful.of_iso (refinementLowerShriekBaseChangeDerivedIso _ r hcart)
    exact Adjunction.isIso_map_unit_app_obj _
      (derivedOpenImmersionLowerShriekUpperStarAdjunction _ d.i) K
  · have hdisj : Disjoint (Set.range d.i.closedComplement.base) (Set.range d.i.base) := by
      rw [d.i.range_closedComplement]
      exact disjoint_compl_left
    refine isIso_of_source_target_iso_zero _
      (isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _ d.i
        d.i.closedComplement hdisj K).isoZero (IsZero.isoZero ?_)
    let sq := IsPullback.of_hasPullback r.hom d.i.closedComplement
    let N' := D((r.hom)^*[ModuleCat.{u + 1} Λ]).obj (D((d.i)_!open[ModuleCat.{u + 1} Λ]).obj K)
    have : (D((d.i)_!open[ModuleCat.{u + 1} Λ]).obj K).IsGE n :=
      (d.i)_!open[ModuleCat.{u + 1} Λ].isGE_mapDerivedCategory_obj _ n
    have : N'.IsGE n := (r.hom)^*[ModuleCat.{u + 1} Λ].isGE_mapDerivedCategory_obj _ n
    have hN' : N • 𝟙 N' = 0 := by
      rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id, ← Functor.map_nsmul,
        ← Functor.map_nsmul, hK, Functor.map_zero, Functor.map_zero]
    have := isIso_derivedBaseChangeMap_app_of_nsmul_id_eq_zero sq N' n hN hN'
    have hN :
        IsZero (L((pullback.fst r.hom d.i.closedComplement)^*[ModuleCat.{u + 1} Λ]).obj N') := by
      refine IsZero.of_iso ?_
        ((leftDerivedUpperStarIsoMapDerivedCategory _ _).app N' ≪≫
          ((Functor.mapDerivedCategoryNatIso (Etale.upperStarComp _
            (pullback.fst r.hom d.i.closedComplement) r.hom) ≪≫
            (Functor.mapDerivedCategoryCompIso _ _).symm).app _).symm)
      refine isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _
        d.i _ (hdisj.mono_left ?_) K
      rw [pullback.condition, Scheme.Hom.comp_base, TopCat.coe_comp]
      exact Set.range_comp_subset_range _ _
    exact IsZero.of_iso
      ((R((pullback.snd r.hom d.i.closedComplement)_*[ModuleCat.{u + 1} Λ])).map_isZero hN)
      ((leftDerivedUpperStarIsoMapDerivedCategory _ _).symm.app _ ≪≫
        asIso ((derivedBaseChangeMap _ sq.toCommSq).app N'))

/-- **The comparison of derived lower shrieks along a refinement is invertible at torsion
objects**: for a refinement `r : c.Refinement d` whose square over `X` is cartesian, the
comparison `Rf_!(d) K ⟶ Rf_!(c) K` is an isomorphism at every bounded below `K` killed by a
nonzero integer, for any coefficient ring `Λ`. -/
theorem isIso_rightDerivedLowerShriekOfCompactificationComparison_app
    (hcart : IsPullback c.i (𝟙 X) r.hom d.i) (K : 𝐃(X)) (n : ℤ) [K.IsGE n] {N : ℕ}
    (hN : N ≠ 0) (hK : N • 𝟙 K = 0) :
    IsIso ((rightDerivedLowerShriekOfCompactificationComparison (ModuleCat.{u + 1} Λ) r
      hcart).app K) := by
  have := isIso_mapDerivedUpperStarLowerStarAdjunction_unit_app_openImmersionLowerShriek_of_nsmul
    r hcart K n hN hK
  simp only [rightDerivedLowerShriekOfCompactificationComparison, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  infer_instance

end Refinement

section TorAmplitude

variable [IsNoetherianRing Λ] (J : Ideal Λ) [Finite (Λ ⧸ J)] {k : Type u} [Field k]
  {X Y : Scheme.{u}}

/-- **Compactly supported direct image of torsion complexes.** Let `f : X ⟶ Y` be a
quasi-compact morphism admitting a compactification to a finite-type `k`-scheme, with
`dim X ≤ d`, let `Λ` be a Noetherian ring and `J` an ideal of `Λ` with `Λ ⧸ J` finite, containing
an integer `N` invertible on `Y`. If `K ∈ D(X_ét, Λ)` is bounded constructible, killed by `J` and
of Tor amplitude in `[a, b]`, then `Rf_! K` is bounded constructible of Tor amplitude in
`[a, b + 2d]`. -/
theorem boundedConstructible_and_torAmplitudeIn_rightDerivedLowerShriek
    (aY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType aY] [QuasiCompact aY] (f : X ⟶ Y) [QuasiCompact f]
    [HasCompactification f] (N : ℕ) [NeZero N]
    (hNJ : (N : Λ) ∈ J) (hNY : IsUnit (N : Γ(Y, ⊤))) {K : 𝐃(X)} (hJ : ∀ r ∈ J, r • 𝟙 K = 0)
    (hbc : DerivedCategory.boundedConstructible (ModuleCat.{u + 1} Λ) X K) (d : ℕ)
    (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) (a b : ℤ)
    (hta : DerivedCategory.torAmplitudeIn (ModuleCat.{u + 1} Λ) X a b K) :
    DerivedCategory.boundedConstructible (ModuleCat.{u + 1} Λ) Y
        ((R(f)_![ModuleCat.{u + 1} Λ]).obj K) ∧
      DerivedCategory.torAmplitudeIn (ModuleCat.{u + 1} Λ) Y a (b + 2 * (d : ℤ))
        ((R(f)_![ModuleCat.{u + 1} Λ]).obj K) := by
  let c := HasCompactification.compactification f
  let c' := c.denseRefinement
  let q : c'.Refinement c :=
    { hom := c.i.imageι
      i_hom := Scheme.Hom.toImage_imageι c.i
      hom_g := rfl }
  have hq := Compactification.Refinement.isPullback_denseRefinement c q
  obtain ⟨⟨n, hn⟩, -⟩ := hbc.1
  have hNK : N • 𝟙 K = 0 := by
    rw [← Nat.cast_smul_eq_nsmul Λ]
    exact hJ _ hNJ
  have := isIso_rightDerivedLowerShriekOfCompactificationComparison_app q hq K n
    (NeZero.ne N) hNK
  -- `Rf_! K` is computed by the dense refinement `X ⟶ Z' ⟶ Y`
  let e : (R(f)_![ModuleCat.{u + 1} Λ]).obj K ≅
      (R((c'.g)_*[ModuleCat.{u + 1} Λ])).obj (D((c'.i)_!open[ModuleCat.{u + 1} Λ]).obj K) :=
    asIso ((rightDerivedLowerShriekOfCompactificationComparison (ModuleCat.{u + 1} Λ) q hq).app K)
  have : QuasiCompact c'.i := c'.quasiCompact_openImmersion inferInstance
  have : QuasiCompact c.i := c.quasiCompact_openImmersion inferInstance
  have hK' := constructibleTorAmplitudeIn_mapDerivedCategory_openImmersionLowerShriek Λ c'.i a b
    ⟨⟨hbc, _root_.DerivedCategory.homologyConcentratedIn_of_torAmplitudeIn hta⟩, hta⟩
  have hJ' : ∀ r ∈ J, r • 𝟙 (D((c'.i)_!open[ModuleCat.{u + 1} Λ]).obj K) = 0 := fun r hr ↦ by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_smul, hJ r hr, Functor.map_zero]
  have hNK' : N • 𝟙 (D((c'.i)_!open[ModuleCat.{u + 1} Λ]).obj K) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul Λ]
    exact hJ' _ hNJ
  -- the dense refinement has the dimension of `X`
  let aZ := c'.g ≫ aY
  have hdense : Dense (Set.range c'.i.base) := by
    change Dense (Set.range c.i.toImage.base)
    have hι := c.i.imageι.isClosedEmbedding
    refine dense_iff_closure_eq.mpr (hι.injective.image_injective ?_)
    rw [Set.image_univ, ← hι.closure_image_eq, ← Set.range_comp, ← TopCat.coe_comp,
      ← Scheme.Hom.comp_base, c.i.toImage_imageι, c.i.range_imageι]
  have hdZ : topologicalKrullDim c'.Z ≤ (d : WithBot ℕ∞) := by
    refine (topologicalKrullDim_le_of_dense aZ c'.i.opensRange hdense).trans ?_
    exact (c'.i.isOpenEmbedding.isEmbedding.topologicalKrullDim_eq_range.symm.trans_le hd :)
  exact ⟨(DerivedCategory.boundedConstructible _ Y).prop_of_iso e.symm
      (boundedConstructible_rightDerivedLowerStar Λ J aZ aY c'.g rfl N hNJ hNY hJ' hK'.1.1),
    (DerivedCategory.torAmplitudeIn _ Y _ _).prop_of_iso e.symm
      (torAmplitudeIn_rightDerivedLowerStar_of_isNoetherianRing Λ aZ aY c'.g rfl d hdZ a b N
        hNK' hNY hK'.1.1 hK'.2)⟩

end TorAmplitude

end Etale

end AlgebraicGeometry
