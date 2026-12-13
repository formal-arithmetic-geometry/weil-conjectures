/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationCoefficientsFrame
public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationReductionOrientation
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistIntegersModPow
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionCriterion
public import WeilConjectures.SmoothPurity.OrientationTransitionShift
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalLift
import WeilConjectures.Tactic.ExactModProofs

/-!
# The canonical finite orientations and the change of level, read on the étale site

Let `f : X ⟶ Y` be smooth of pure relative dimension `d`, `K = 𝒪_{E,X}(d)[2d]`,
`W = Rf^! 𝒪_{E,Y}`, `γ_m : red_m K ≅ red_m W` the canonical finite orientations
(`ProEtale.CondensedRing.canonicalFiniteIntegralOrientationIso`), `ρ_m` the étale readings and
`Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓᵐ⁺¹} 𝒪_E ⧸ ℓᵐ` the étale change of level, with
`β : Ψ(ρ_{m+1}(red_{m+1} -)) ≅ ρ_m(red_m -)`
(`ProEtale.CondensedRing.etaleReductionExtendScalarsIsoApp`). This file reduces the
compatibility of the `γ_m` with the change of level
(`ProEtale.CondensedRing.CanonicalIntegralOrientationCompatible`) to statements on the small
étale site:

* `ProEtale.CondensedRing.canonicalIntegralOrientationCompatible_of_etaleReading`: it suffices
  that `Ψ(ρ(γ_{m+1})) ≫ β_W = β_K ≫ ρ(γ_m)` for all `m ≥ 1`;
* `map_canonicalFiniteIntegralOrientationIso_comp_etaleReductionExtendScalarsIsoApp`:
  by the compatibility of `β` with the shifts
  (`ProEtale.CondensedRing.map_reductionShift_comp_etaleReductionExtendScalarsIsoApp`), this
  identity follows from the shift-free identity
  `Ψ(O_{m+1}) ≫ β_W = (Ψ(ρ T)⟦2d⟧ ≅ Ψ(ρ T⟦2d⟧)) ≫ β_T⟦2d⟧ ≫ O_m` for the étale orientations
  `O_m` (`ProEtale.CondensedRing.etaleReductionSmoothOrientationIso`), `T = 𝒪_{E,X}(d)`.

## Implementation details

`ProEtale.CondensedRing.EtaleDualizingComplexTwistShiftCompatible` follows from
`Etale.map_dualizingComplexTwistShiftIso_reduction` once its hypotheses on the frame classes, the
composition isomorphisms and the section invariants are established.
-/

@[expose] public section

universe u

open CategoryTheory Category Limits MonoidalCategory

open scoped CategoryTheory.Obj

attribute [local instance] AlgebraicGeometry.Etale.derivedExtendScalarsCommShift

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (E : PadicAlgCl.FiniteIntermediateField ℓ) (f : X ⟶ Y) (d : ℕ)
  [SmoothOfRelativeDimension d f.left]

/-- The bookkeeping behind the compatibility of the étale orientations with a change of
coefficients `Ψ`. Let `O_i = A_i ≪≫ θ_i⁻¹ ≪≫ B_i⁻¹ : a_i ≅ r_i`, `i = 0, 1`, be composites of
isomorphisms `A_i : a_i ≅ t_i` (the twists), `θ_i : w_i ≅ t_i` (the orientations) and
`B_i : r_i ≅ w_i` (the dualizing complexes), and let `τ : Ψ t₁ ≅ t₀`, `β : Ψ r₁ ≅ r₀` and
`c : Ψ a₁ ⟶ a₀`. If `Ψ A₁ ≫ τ = c ≫ A₀` and `Ψ θ₁ ≫ τ = (Ψ B₁⁻¹ ≫ β ≫ B₀) ≫ θ₀`, then
`Ψ O₁ ≫ β = c ≫ O₀`. -/
private lemma _root_.CategoryTheory.Functor.map_trans_symm_symm_comp {C D : Type*} [Category C]
    [Category D] (Ψ : C ⥤ D) {a₁ t₁ w₁ r₁ : C} {a₀ t₀ w₀ r₀ : D} (A₁ : a₁ ≅ t₁) (θ₁ : w₁ ≅ t₁)
    (B₁ : r₁ ≅ w₁) (A₀ : a₀ ≅ t₀) (θ₀ : w₀ ≅ t₀) (B₀ : r₀ ≅ w₀) (τ : Ψ.obj t₁ ≅ t₀)
    (β : Ψ.obj r₁ ≅ r₀) {q : D} (c₁ : Ψ.obj a₁ ⟶ q) (c₂ : q ⟶ a₀)
    (hA : Ψ.map A₁.hom ≫ τ.hom = c₁ ≫ c₂ ≫ A₀.hom)
    (hθ : Ψ.map θ₁.hom ≫ τ.hom = ((Ψ.mapIso B₁).symm ≪≫ β ≪≫ B₀).hom ≫ θ₀.hom) :
    Ψ.map (A₁ ≪≫ θ₁.symm ≪≫ B₁.symm).hom ≫ β.hom =
      c₁ ≫ c₂ ≫ (A₀ ≪≫ θ₀.symm ≪≫ B₀.symm).hom := by
  have hθ' : Ψ.map θ₁.inv ≫ Ψ.map B₁.inv ≫ β.hom = τ.hom ≫ θ₀.inv ≫ B₀.inv := by
    rw [← cancel_epi (Ψ.map θ₁.hom), ← Ψ.map_comp_assoc, Iso.hom_inv_id, Ψ.map_id, id_comp,
      reassoc_of% hθ]
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, Ψ.map_comp, assoc, hθ', reassoc_of% hA]

/-- The bookkeeping behind moving the shifts out of the étale identity: if `g₁ = a₁ ≫ c₁ ≫ O₁`,
`g₀ = a₀ ≫ c₀ ≫ O₀`, `Ψ(a₁ ≫ c₁) ≫ s ≫ t = β_K ≫ a₀ ≫ c₀` and `Ψ O₁ ≫ β_W = s ≫ t ≫ O₀`, then
`Ψ g₁ ≫ β_W = β_K ≫ g₀`. -/
private lemma _root_.CategoryTheory.Functor.map_comp_eq_comp_of_eq_comp_comp {C D : Type*}
    [Category C] [Category D] (Ψ : C ⥤ D) {x₁ y₁ z₁ w₁ : C} {x₀ y₀ z₀ w₀ q : D}
    {a₁ : x₁ ⟶ y₁} {c₁ : y₁ ⟶ z₁} {O₁ : z₁ ⟶ w₁} {g₁ : x₁ ⟶ w₁} {a₀ : x₀ ⟶ y₀} {c₀ : y₀ ⟶ z₀}
    {O₀ : z₀ ⟶ w₀} {g₀ : x₀ ⟶ w₀} {βK : Ψ.obj x₁ ⟶ x₀} {βW : Ψ.obj w₁ ⟶ w₀}
    {s : Ψ.obj z₁ ⟶ q} {t : q ⟶ z₀} (e₁ : g₁ = a₁ ≫ c₁ ≫ O₁) (e₀ : g₀ = a₀ ≫ c₀ ≫ O₀)
    (hs : Ψ.map (a₁ ≫ c₁) ≫ s ≫ t = βK ≫ a₀ ≫ c₀) (h : Ψ.map O₁ ≫ βW = s ≫ t ≫ O₀) :
    Ψ.map g₁ ≫ βW = βK ≫ g₀ := by
  subst e₁ e₀
  simp only [Functor.map_comp, assoc] at hs ⊢
  rw [h, reassoc_of% hs]

/-- The bookkeeping behind the twists: if `ι_i : p_i ≅ t_i` and `u_i : t'_i ≅ t_i`, and
`Ψ(S ι₁) ≫ τ = c ≫ S' ι₀`, then the same holds for `S(ι_i ≪≫ u_i⁻¹)` and the transport
`Ψ(S t'₁) ≅ S' t'₀` of `τ` along `u_i`. -/
private lemma _root_.CategoryTheory.Functor.map_mapIso_trans_symm_comp {C D : Type*}
    [Category C] [Category D] (Ψ : C ⥤ D) (S : C ⥤ C) (S' : D ⥤ D) {p₁ t₁ t₁' : C}
    {p₀ t₀ t₀' : D} (ι₁ : p₁ ≅ t₁) (u₁ : t₁' ≅ t₁) (ι₀ : p₀ ≅ t₀) (u₀ : t₀' ≅ t₀)
    (τ : Ψ.obj (S.obj t₁) ≅ S'.obj t₀) {q : D} {c₁ : Ψ.obj (S.obj p₁) ⟶ q}
    {c₂ : q ⟶ S'.obj p₀} (h : Ψ.map (S.map ι₁.hom) ≫ τ.hom = c₁ ≫ c₂ ≫ S'.map ι₀.hom) :
    Ψ.map (S.mapIso (ι₁ ≪≫ u₁.symm)).hom ≫
        (Ψ.mapIso (S.mapIso u₁) ≪≫ τ ≪≫ (S'.mapIso u₀).symm).hom =
      c₁ ≫ c₂ ≫ (S'.mapIso (ι₀ ≪≫ u₀.symm)).hom := by
  have hu : Ψ.map (S.map u₁.inv) ≫ Ψ.map (S.map u₁.hom) = 𝟙 _ := by
    rw [← Ψ.map_comp, ← S.map_comp, u₁.inv_hom_id, S.map_id, Ψ.map_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp,
    assoc]
  rw [reassoc_of% hu, reassoc_of% h]

/-- **The compatibility of the canonical finite orientations with the change of level, read on
the étale site.** If, through the isomorphisms `β : Ψ(ρ(red_{m+1} -)) ≅ ρ(red_m -)`, the étale
change of level `Ψ` of the étale reading of `γ_{m+1}` is the étale reading of `γ_m` for every
`m ≥ 1`, then the canonical finite orientations commute with the reduction transitions. -/
theorem canonicalIntegralOrientationCompatible_of_etaleReading
    (h : ∀ n : ℕ, (integersModPowDerivedExtendScalars ℓ E.val (n + 1) X.left).map
          ((finiteEtaleReading ℓ E.val (n + 1 + 1) X).map
            (canonicalFiniteIntegralOrientationIso ℓ E f d (n + 1 + 1)).hom) ≫
        (etaleReductionExtendScalarsIsoApp ℓ E.val (n + 1) X
          ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _))).hom =
      (etaleReductionExtendScalarsIsoApp ℓ E.val (n + 1) X
          ((shiftFunctor _ (2 * d : ℤ)).obj
            (integralTateTwistBoundedConstructible ℓ E.val X.hom d))).hom ≫
        (finiteEtaleReading ℓ E.val (n + 1) X).map
          (canonicalFiniteIntegralOrientationIso ℓ E f d (n + 1)).hom) :
    CanonicalIntegralOrientationCompatible ℓ E f d := fun n ↦
  map_comp_reductionTransition_of_etaleReading ℓ E.val (n + 1) X _ _ (h n)

/-- **The étale identity for the canonical finite orientations, up to the shifts.** Write `O_m`
for the étale orientations (`etaleReductionSmoothOrientationIso`) and `T = 𝒪_{E,X}(d)`. If
`Ψ(O_{m+1}) ≫ β_W = (Ψ(ρ T)⟦2d⟧ ≅ Ψ(ρ T⟦2d⟧)) ≫ β_T⟦2d⟧ ≫ O_m`, then
`Ψ(ρ(γ_{m+1})) ≫ β_W = β_K ≫ ρ(γ_m)` for `K = T[2d]`: the shifts are moved out of the reductions,
the étale readings and `Ψ` compatibly with `β`
(`map_reductionShift_comp_etaleReductionExtendScalarsIsoApp`). -/
theorem map_canonicalFiniteIntegralOrientationIso_comp_etaleReductionExtendScalarsIsoApp
    (n : ℕ)
    (h : (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          (etaleReductionSmoothOrientationIso ℓ E f d (n + 1)).hom ≫
        (etaleReductionExtendScalarsIsoApp ℓ E.val n X
          ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _))).hom =
      ((integersModPowDerivedExtendScalars ℓ E.val n X.left).commShiftIso (2 * d : ℤ)).hom.app
          ((finiteEtaleReading ℓ E.val (n + 1) X).obj
            ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val (n + 1)).obj
              (integralTateTwistBoundedConstructible ℓ E.val X.hom d))) ≫
        (etaleReductionExtendScalarsIsoApp ℓ E.val n X
          (integralTateTwistBoundedConstructible ℓ E.val X.hom d)).hom⟦(2 * d : ℤ)⟧' ≫
        (etaleReductionSmoothOrientationIso ℓ E f d n).hom) :
    (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
        ((finiteEtaleReading ℓ E.val (n + 1) X).map
          (canonicalFiniteIntegralOrientationIso ℓ E f d (n + 1)).hom) ≫
      (etaleReductionExtendScalarsIsoApp ℓ E.val n X
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _))).hom =
    (etaleReductionExtendScalarsIsoApp ℓ E.val n X
        ((shiftFunctor _ (2 * d : ℤ)).obj
          (integralTateTwistBoundedConstructible ℓ E.val X.hom d))).hom ≫
      (finiteEtaleReading ℓ E.val n X).map
        (canonicalFiniteIntegralOrientationIso ℓ E f d n).hom := by
  -- the lemmas are restated in the elaboration of this statement, see `exact_mod_proofs`
  have e₁ : (finiteEtaleReading ℓ E.val (n + 1) X).map
      (canonicalFiniteIntegralOrientationIso ℓ E f d (n + 1)).hom =
        (finiteEtaleReading ℓ E.val (n + 1) X).map
          (boundedConstructibleIntegersModPowReductionShiftIso ℓ E.val (n + 1) X.left
            (integralTateTwistBoundedConstructible ℓ E.val X.hom d) (2 * d : ℤ)).hom ≫
        ((finiteEtaleReading ℓ E.val (n + 1) X).commShiftIso (2 * d : ℤ)).hom.app
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val (n + 1)).obj
            (integralTateTwistBoundedConstructible ℓ E.val X.hom d)) ≫
        (etaleReductionSmoothOrientationIso ℓ E f d (n + 1)).hom := by
    exact_mod_proofs (canonicalFiniteIntegralOrientationIso_map_hom ℓ E f d (n + 1))
  have e₀ : (finiteEtaleReading ℓ E.val n X).map
      (canonicalFiniteIntegralOrientationIso ℓ E f d n).hom =
        (finiteEtaleReading ℓ E.val n X).map
          (boundedConstructibleIntegersModPowReductionShiftIso ℓ E.val n X.left
            (integralTateTwistBoundedConstructible ℓ E.val X.hom d) (2 * d : ℤ)).hom ≫
        ((finiteEtaleReading ℓ E.val n X).commShiftIso (2 * d : ℤ)).hom.app
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val n).obj
            (integralTateTwistBoundedConstructible ℓ E.val X.hom d)) ≫
        (etaleReductionSmoothOrientationIso ℓ E f d n).hom := by
    exact_mod_proofs (canonicalFiniteIntegralOrientationIso_map_hom ℓ E f d n)
  have hs : (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
        ((finiteEtaleReading ℓ E.val (n + 1) X).map
          (boundedConstructibleIntegersModPowReductionShiftIso ℓ E.val (n + 1) X.left
            (integralTateTwistBoundedConstructible ℓ E.val X.hom d) (2 * d : ℤ)).hom ≫
        ((finiteEtaleReading ℓ E.val (n + 1) X).commShiftIso (2 * d : ℤ)).hom.app
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val (n + 1)).obj
            (integralTateTwistBoundedConstructible ℓ E.val X.hom d))) ≫
      ((integersModPowDerivedExtendScalars ℓ E.val n X.left).commShiftIso (2 * d : ℤ)).hom.app
        ((finiteEtaleReading ℓ E.val (n + 1) X).obj
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val (n + 1)).obj
            (integralTateTwistBoundedConstructible ℓ E.val X.hom d))) ≫
      (etaleReductionExtendScalarsIsoApp ℓ E.val n X
        (integralTateTwistBoundedConstructible ℓ E.val X.hom d)).hom⟦(2 * d : ℤ)⟧' =
    (etaleReductionExtendScalarsIsoApp ℓ E.val n X
        ((shiftFunctor _ (2 * d : ℤ)).obj
          (integralTateTwistBoundedConstructible ℓ E.val X.hom d))).hom ≫
      (finiteEtaleReading ℓ E.val n X).map
        (boundedConstructibleIntegersModPowReductionShiftIso ℓ E.val n X.left
          (integralTateTwistBoundedConstructible ℓ E.val X.hom d) (2 * d : ℤ)).hom ≫
      ((finiteEtaleReading ℓ E.val n X).commShiftIso (2 * d : ℤ)).hom.app
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val n).obj
          (integralTateTwistBoundedConstructible ℓ E.val X.hom d)) := by
    exact_mod_proofs (map_reductionShift_comp_etaleReductionExtendScalarsIsoApp ℓ E.val n X
      (integralTateTwistBoundedConstructible ℓ E.val X.hom d) (2 * d : ℤ))
  exact (integersModPowDerivedExtendScalars ℓ E.val n X.left).map_comp_eq_comp_of_eq_comp_comp e₁ e₀
    hs h

end AlgebraicGeometry.ProEtale.CondensedRing
namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (E : PadicAlgCl.FiniteIntermediateField ℓ) (f : X ⟶ Y) (d : ℕ)
  [SmoothOfRelativeDimension d f.left]

/-- The étale reading of the reduction modulo `ℓᵐ` of the integral relative dualizing complex is
the relative dualizing complex with `𝒪_E ⧸ ℓᵐ`-coefficients:
`ρ_m(red_m(Rf^! 𝒪_{E,Y})) ≅ Rf^!(ρ_m(red_m 𝒪_{E,Y})) ≅ Rf^! Λ_Y = ω_f`, through
`etaleReductionUpperShriekIso` and `etaleReductionUnitIso`. -/
noncomputable def etaleReductionRelativeDualizingComplexIso (m : ℕ) :
    haveI := HasCompactification.of_over f
    (etaleReduction ℓ E.val m X).obj
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _)) ≅
      Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val m) f.left :=
  haveI := HasCompactification.of_over f
  (etaleReductionUpperShriekIso ℓ E.val m f).app (𝟙_ _) ≪≫
    (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val m) f.left).mapIso
      (etaleReductionUnitIso ℓ E.val m Y)

/-- The identification `Ψ ω_f ≅ ω'_f` of the relative dualizing complexes with `𝒪_E ⧸ ℓⁿ⁺¹`- and
`𝒪_E ⧸ ℓⁿ`-coefficients induced by the étale change of level `β` of the reductions of
`Rf^! 𝒪_{E,Y}`, through `etaleReductionRelativeDualizingComplexIso`. -/
noncomputable def etaleReductionRelativeDualizingComplexExtendScalarsIso (n : ℕ) :
    haveI := HasCompactification.of_over f
    (integersModPowDerivedExtendScalars ℓ E.val n X.left).obj
        (Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val (n + 1)) f.left) ≅
      Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val n) f.left :=
  ((integersModPowDerivedExtendScalars ℓ E.val n X.left).mapIso
      (etaleReductionRelativeDualizingComplexIso ℓ E f (n + 1))).symm ≪≫
    etaleReductionExtendScalarsIsoApp ℓ E.val n X
      ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _)) ≪≫
    etaleReductionRelativeDualizingComplexIso ℓ E f n

/-- **The reductions of the integral Tate twist are compatible with the change of level**: through
the reductions `ι_m : ρ_m(red_m 𝒪_{E,X}(d)) ≅ Λ_m,X(d)` (`etaleReductionIntegralTateTwistIso`),
the change of level `β` of `𝒪_{E,X}(d)`, shifted by `2d`, is the identification
`Ψ(Λ_{n+1,X}(d)[2d]) ≅ Λ_{n,X}(d)[2d]` of the Tate shift datum of the reduction
(`Etale.integersModPowReductionTateShiftData`). -/
def EtaleReductionTateTwistCompatible (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℕ) : Prop :=
  haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
      ((shiftFunctor _ (2 * d : ℤ)).map
        (etaleReductionIntegralTateTwistIso ℓ E.val (n + 1) X d).hom) ≫
    ((Etale.integersModPowReductionTateShiftData ℓ E.val n).iso X.left d).hom =
  ((integersModPowDerivedExtendScalars ℓ E.val n X.left).commShiftIso (2 * d : ℤ)).hom.app
      ((finiteEtaleReading ℓ E.val (n + 1) X).obj
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val (n + 1)).obj
          (integralTateTwistBoundedConstructible ℓ E.val X.hom d))) ≫
    (etaleReductionExtendScalarsIsoApp ℓ E.val n X
      (integralTateTwistBoundedConstructible ℓ E.val X.hom d)).hom⟦(2 * d : ℤ)⟧' ≫
    (shiftFunctor _ (2 * d : ℤ)).map (etaleReductionIntegralTateTwistIso ℓ E.val n X d).hom

/-- **The étale orientations are compatible with the change of level**: the orientations
`θ : ω_f ≅ Λ_X(d)[2d]` (`Etale.dualizingComplexTwistShiftIso`) with `𝒪_E ⧸ ℓⁿ⁺¹`- and
`𝒪_E ⧸ ℓⁿ`-coefficients correspond under `Ψ`, for the identification `Ψ ω_f ≅ ω'_f` induced by the
change of level `β` (`etaleReductionRelativeDualizingComplexExtendScalarsIso`) and the Tate
shift datum of the reduction. -/
def EtaleDualizingComplexTwistShiftCompatible (n : ℕ) : Prop :=
  haveI := HasCompactification.of_over f
  haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) Y.left :=
    HasInvertibleExponent.of_hom Y.hom
  haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) Y.left :=
    HasInvertibleExponent.of_hom Y.hom
  (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
      (Etale.dualizingComplexTwistShiftIso (integersModPowCoeff.{u} ℓ E.val (n + 1)) f.left d
        Y.hom).hom ≫
    ((Etale.reductionSupportedCoefficientChange
      (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
      (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
      (Etale.integersModPowReductionTateShiftData ℓ E.val n)).twistShiftConstantComplexIso
        X.left d).hom =
  (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n).hom ≫
    (Etale.dualizingComplexTwistShiftIso (integersModPowCoeff.{u} ℓ E.val n) f.left d
      Y.hom).hom

/-- **The étale orientations commute with the change of level**, given two inputs. Let
`Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺¹} 𝒪_E ⧸ ℓⁿ` act on the shifted twists through the Tate shift datum `τ` of the
reduction (`Etale.integersModPowReductionTateShiftData`). If
* (twists) through the reductions `ι_m = etaleReductionIntegralTateTwistIso` of the integral Tate
  twist `T = 𝒪_{E,X}(d)`, the change of level `β_T` shifted by `2d` is
  `τ : Ψ(Λ_X(d)[2d]) ≅ Λ'_X(d)[2d]`, and
* (orientations) the orientations `θ : ω_f ≅ Λ_X(d)[2d]` (`Etale.dualizingComplexTwistShiftIso`)
  are compatible with `Ψ` for the identification `Ψ ω_f ≅ ω'_f` induced by `β`
  (`etaleReductionRelativeDualizingComplexExtendScalarsIso`), as in
  `Etale.map_dualizingComplexTwistShiftIso_reduction`,

then `Ψ(O_{n+1}) ≫ β_W = (Ψ(ρ T)⟦2d⟧ ≅ Ψ(ρ T⟦2d⟧)) ≫ β_T⟦2d⟧ ≫ O_n` for the étale orientations
`O_m` (`etaleReductionSmoothOrientationIso`). -/
theorem map_etaleReductionSmoothOrientationIso_comp_etaleReductionExtendScalarsIsoApp (n : ℕ)
    (hT : EtaleReductionTateTwistCompatible ℓ E d X n)
    (hθ : EtaleDualizingComplexTwistShiftCompatible ℓ E f d n) :
    (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          (etaleReductionSmoothOrientationIso ℓ E f d (n + 1)).hom ≫
        (etaleReductionExtendScalarsIsoApp ℓ E.val n X
          ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _))).hom =
      ((integersModPowDerivedExtendScalars ℓ E.val n X.left).commShiftIso (2 * d : ℤ)).hom.app
          ((finiteEtaleReading ℓ E.val (n + 1) X).obj
            ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val (n + 1)).obj
              (integralTateTwistBoundedConstructible ℓ E.val X.hom d))) ≫
        (etaleReductionExtendScalarsIsoApp ℓ E.val n X
          (integralTateTwistBoundedConstructible ℓ E.val X.hom d)).hom⟦(2 * d : ℤ)⟧' ≫
        (etaleReductionSmoothOrientationIso ℓ E f d n).hom := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have hA := (integersModPowDerivedExtendScalars ℓ E.val n X.left).map_mapIso_trans_symm_comp
    (shiftFunctor _ (2 * d : ℤ)) (shiftFunctor _ (2 * d : ℤ))
    (etaleReductionIntegralTateTwistIso ℓ E.val (n + 1) X d) (λ_ _)
    (etaleReductionIntegralTateTwistIso ℓ E.val n X d) (λ_ _)
    ((Etale.integersModPowReductionTateShiftData ℓ E.val n).iso X.left d) hT
  exact (integersModPowDerivedExtendScalars ℓ E.val n X.left).map_trans_symm_symm_comp _ _
    (etaleReductionRelativeDualizingComplexIso ℓ E f (n + 1)) _ _
    (etaleReductionRelativeDualizingComplexIso ℓ E f n) _ _ _ _ hA hθ

/-- **The canonical finite orientations are compatible with the change of level** as soon as, for
every `n ≥ 1`, the reductions of the integral Tate twist
(`EtaleReductionTateTwistCompatible`) and the étale orientations
(`EtaleDualizingComplexTwistShiftCompatible`) are compatible with the change of level
`𝒪_E ⧸ ℓⁿ⁺¹ ⟶ 𝒪_E ⧸ ℓⁿ`. -/
theorem canonicalIntegralOrientationCompatible_of_etaleReduction
    (hT : ∀ n : ℕ, EtaleReductionTateTwistCompatible ℓ E d X (n + 1))
    (hθ : ∀ n : ℕ, EtaleDualizingComplexTwistShiftCompatible ℓ E f d (n + 1)) :
    CanonicalIntegralOrientationCompatible ℓ E f d :=
  canonicalIntegralOrientationCompatible_of_etaleReading ℓ E f d fun n ↦
    map_canonicalFiniteIntegralOrientationIso_comp_etaleReductionExtendScalarsIsoApp ℓ E f d
      (n + 1) (map_etaleReductionSmoothOrientationIso_comp_etaleReductionExtendScalarsIsoApp ℓ E f d
        (n + 1) (hT n) (hθ n))

section Orientation

attribute [local instance] HasCompactification.of_over

omit [NeZero (ℓ : k)] in
/-- **The étale orientations are compatible with the change of level** as soon as the three
inputs of `Etale.map_dualizingComplexTwistShiftIso_reduction` hold for the reduction
`𝒪_E ⧸ ℓⁿ⁺¹ ⟶ 𝒪_E ⧸ ℓⁿ` with its Tate shift datum `τ` and the identification
`vω : Ψ ω_f ≅ ω'_f` induced by `β` (`etaleReductionRelativeDualizingComplexExtendScalarsIso`):
the frame classes of the diagonal are preserved (`hframe`), the composition isomorphisms
`RΔ^! ω_{p₁} ≅ Λ_X` correspond (`hε`), and the section invariant construction at the diagonal is
preserved (`hL`). -/
theorem etaleDualizingComplexTwistShiftCompatible_of_reduction (n : ℕ)
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback f.left f.left)]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) (pullback f.left f.left)]
    (hframe : ∀ F : (pullback.diagonal f.left).EtaleFrame d, IsOpenImmersion F.e →
      (Etale.reductionSupportedCoefficientChange
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
          (Etale.integersModPowReductionTateShiftData ℓ E.val n)).mapSupportedClass _
        ((Etale.reductionSupportedCoefficientChange
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
          (Etale.integersModPowReductionTateShiftData ℓ E.val n)).tateShiftIso F.U d)
        (Etale.frameClass (integersModPowCoeff.{u} ℓ E.val (n + 1)) F) =
          Etale.frameClass (integersModPowCoeff.{u} ℓ E.val n) F)
    (hε : (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
            (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback.fst f.left f.left)
            (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom ≫
        (Etale.derivedExtendScalarsConstantComplexIso
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom =
      ((Etale.derivedExtendScalarsUpperShriekMap
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
          (pullback.diagonal f.left)).app
          (Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val (n + 1))
            (pullback.fst f.left f.left)) ≫
          (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n)
            (pullback.diagonal f.left)).map
            (Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
              (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
              (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
              (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n)).hom) ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val n) (pullback.fst f.left f.left)
          (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom)
    (hL : (Etale.reductionSupportedCoefficientChange
        (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
        (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
        (Etale.integersModPowReductionTateShiftData ℓ E.val n)).PreservesSectionInvariantIso
      (pullback.diagonal f.left)) :
    EtaleDualizingComplexTwistShiftCompatible ℓ E f d n := by
  have : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  have : QuasiCompact f.left :=
    HasCompactification.quasiCompact_of_locallyOfFiniteType f.left Y.hom
  exact Etale.map_dualizingComplexTwistShiftIso_reduction
    (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
    (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left
    (Etale.integersModPowReductionTateShiftData ℓ E.val n) d Y.hom
    (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n) hframe hε hL


omit [NeZero (ℓ : k)] in
/-- **The étale orientations are compatible with the change of level** as soon as the reduction
`𝒪_E ⧸ ℓⁿ⁺¹ ⟶ 𝒪_E ⧸ ℓⁿ` with its Tate shift datum preserves the Kummer boundaries (hence the
frame classes of the diagonal, `SupportedCoefficientChange.PreservesKummerBoundaries`), the
composition isomorphisms `RΔ^! ω_{p₁} ≅ Λ_X` correspond (`hε`) and the section invariant
construction at the diagonal is preserved (`hL`). -/
theorem etaleDualizingComplexTwistShiftCompatible_of_preservesKummerBoundaries (n : ℕ)
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback f.left f.left)]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) (pullback f.left f.left)]
    (hΦ : (Etale.reductionSupportedCoefficientChange
      (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
      (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
      (Etale.integersModPowReductionTateShiftData ℓ E.val n)).PreservesKummerBoundaries)
    (hε : (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
            (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback.fst f.left f.left)
            (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom ≫
        (Etale.derivedExtendScalarsConstantComplexIso
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom =
      ((Etale.derivedExtendScalarsUpperShriekMap
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
          (pullback.diagonal f.left)).app
          (Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val (n + 1))
            (pullback.fst f.left f.left)) ≫
          (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n)
            (pullback.diagonal f.left)).map
            (Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
              (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
              (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
              (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n)).hom) ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val n) (pullback.fst f.left f.left)
          (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom)
    (hL : (Etale.reductionSupportedCoefficientChange
        (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
        (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
        (Etale.integersModPowReductionTateShiftData ℓ E.val n)).PreservesSectionInvariantIso
      (pullback.diagonal f.left)) :
    EtaleDualizingComplexTwistShiftCompatible ℓ E f d n :=
  etaleDualizingComplexTwistShiftCompatible_of_reduction ℓ E f d n
    (fun F _ ↦ hΦ.mapSupportedClass_frameClass F) hε hL
end Orientation

end AlgebraicGeometry.ProEtale.CondensedRing
