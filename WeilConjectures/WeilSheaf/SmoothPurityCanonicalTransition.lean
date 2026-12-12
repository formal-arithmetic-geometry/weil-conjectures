/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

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
    (β : Ψ.obj r₁ ≅ r₀) (c : Ψ.obj a₁ ⟶ a₀) (hA : Ψ.map A₁.hom ≫ τ.hom = c ≫ A₀.hom)
    (hθ : Ψ.map θ₁.hom ≫ τ.hom = ((Ψ.mapIso B₁).symm ≪≫ β ≪≫ B₀).hom ≫ θ₀.hom) :
    Ψ.map (A₁ ≪≫ θ₁.symm ≪≫ B₁.symm).hom ≫ β.hom = c ≫ (A₀ ≪≫ θ₀.symm ≪≫ B₀.symm).hom := by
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

/-- **The compatibility of the canonical finite orientations with the change of level, read on
the étale site.** If, through the isomorphisms `β : Ψ(ρ(red_{m+1} -)) ≅ ρ(red_m -)`, the étale
change of level `Ψ` of the étale reading of `γ_{m+1}` is the étale reading of `γ_m` for every
`m ≥ 1`, then the canonical finite orientations commute with the reduction transitions. -/
theorem canonicalIntegralOrientationCompatible_of_etaleReading
    (h : ∀ n : ℕ, (integersModPowDerivedExtendScalars ℓ E.1 (n + 1) X.left).map
          ((finiteEtaleReading ℓ E.1 (n + 1 + 1) X).map
            (canonicalFiniteIntegralOrientationIso ℓ E f d (n + 1 + 1)).hom) ≫
        (etaleReductionExtendScalarsIsoApp ℓ E.1 (n + 1) X
          ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.1 f).obj (𝟙_ _))).hom =
      (etaleReductionExtendScalarsIsoApp ℓ E.1 (n + 1) X
          ((shiftFunctor _ (2 * d : ℤ)).obj
            (integralTateTwistBoundedConstructible ℓ E.1 X.hom d))).hom ≫
        (finiteEtaleReading ℓ E.1 (n + 1) X).map
          (canonicalFiniteIntegralOrientationIso ℓ E f d (n + 1)).hom) :
    CanonicalIntegralOrientationCompatible ℓ E f d := fun n ↦
  map_comp_reductionTransition_of_etaleReading ℓ E.1 (n + 1) X _ _ (h n)

/-- **The étale identity for the canonical finite orientations, up to the shifts.** Write `O_m`
for the étale orientations (`etaleReductionSmoothOrientationIso`) and `T = 𝒪_{E,X}(d)`. If
`Ψ(O_{m+1}) ≫ β_W = (Ψ(ρ T)⟦2d⟧ ≅ Ψ(ρ T⟦2d⟧)) ≫ β_T⟦2d⟧ ≫ O_m`, then
`Ψ(ρ(γ_{m+1})) ≫ β_W = β_K ≫ ρ(γ_m)` for `K = T[2d]`: the shifts are moved out of the reductions,
the étale readings and `Ψ` compatibly with `β`
(`map_reductionShift_comp_etaleReductionExtendScalarsIsoApp`). -/
theorem map_canonicalFiniteIntegralOrientationIso_comp_etaleReductionExtendScalarsIsoApp
    (n : ℕ)
    (h : (integersModPowDerivedExtendScalars ℓ E.1 n X.left).map
          (etaleReductionSmoothOrientationIso ℓ E f d (n + 1)).hom ≫
        (etaleReductionExtendScalarsIsoApp ℓ E.1 n X
          ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.1 f).obj (𝟙_ _))).hom =
      ((integersModPowDerivedExtendScalars ℓ E.1 n X.left).commShiftIso (2 * d : ℤ)).hom.app
          ((finiteEtaleReading ℓ E.1 (n + 1) X).obj
            ((boundedConstructibleIntegersModPowReduction X.left ℓ E.1 (n + 1)).obj
              (integralTateTwistBoundedConstructible ℓ E.1 X.hom d))) ≫
        (etaleReductionExtendScalarsIsoApp ℓ E.1 n X
          (integralTateTwistBoundedConstructible ℓ E.1 X.hom d)).hom⟦(2 * d : ℤ)⟧' ≫
        (etaleReductionSmoothOrientationIso ℓ E f d n).hom) :
    (integersModPowDerivedExtendScalars ℓ E.1 n X.left).map
        ((finiteEtaleReading ℓ E.1 (n + 1) X).map
          (canonicalFiniteIntegralOrientationIso ℓ E f d (n + 1)).hom) ≫
      (etaleReductionExtendScalarsIsoApp ℓ E.1 n X
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.1 f).obj (𝟙_ _))).hom =
    (etaleReductionExtendScalarsIsoApp ℓ E.1 n X
        ((shiftFunctor _ (2 * d : ℤ)).obj
          (integralTateTwistBoundedConstructible ℓ E.1 X.hom d))).hom ≫
      (finiteEtaleReading ℓ E.1 n X).map
        (canonicalFiniteIntegralOrientationIso ℓ E f d n).hom := by
  -- the lemmas are restated in the elaboration of this statement, see `exact_mod_proofs`
  have e₁ : (finiteEtaleReading ℓ E.1 (n + 1) X).map
      (canonicalFiniteIntegralOrientationIso ℓ E f d (n + 1)).hom =
        (finiteEtaleReading ℓ E.1 (n + 1) X).map
          (boundedConstructibleIntegersModPowReductionShiftIso ℓ E.1 (n + 1) X.left
            (integralTateTwistBoundedConstructible ℓ E.1 X.hom d) (2 * d : ℤ)).hom ≫
        ((finiteEtaleReading ℓ E.1 (n + 1) X).commShiftIso (2 * d : ℤ)).hom.app
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E.1 (n + 1)).obj
            (integralTateTwistBoundedConstructible ℓ E.1 X.hom d)) ≫
        (etaleReductionSmoothOrientationIso ℓ E f d (n + 1)).hom := by
    exact_mod_proofs (canonicalFiniteIntegralOrientationIso_map_hom ℓ E f d (n + 1))
  have e₀ : (finiteEtaleReading ℓ E.1 n X).map
      (canonicalFiniteIntegralOrientationIso ℓ E f d n).hom =
        (finiteEtaleReading ℓ E.1 n X).map
          (boundedConstructibleIntegersModPowReductionShiftIso ℓ E.1 n X.left
            (integralTateTwistBoundedConstructible ℓ E.1 X.hom d) (2 * d : ℤ)).hom ≫
        ((finiteEtaleReading ℓ E.1 n X).commShiftIso (2 * d : ℤ)).hom.app
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E.1 n).obj
            (integralTateTwistBoundedConstructible ℓ E.1 X.hom d)) ≫
        (etaleReductionSmoothOrientationIso ℓ E f d n).hom := by
    exact_mod_proofs (canonicalFiniteIntegralOrientationIso_map_hom ℓ E f d n)
  have hs : (integersModPowDerivedExtendScalars ℓ E.1 n X.left).map
        ((finiteEtaleReading ℓ E.1 (n + 1) X).map
          (boundedConstructibleIntegersModPowReductionShiftIso ℓ E.1 (n + 1) X.left
            (integralTateTwistBoundedConstructible ℓ E.1 X.hom d) (2 * d : ℤ)).hom ≫
        ((finiteEtaleReading ℓ E.1 (n + 1) X).commShiftIso (2 * d : ℤ)).hom.app
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E.1 (n + 1)).obj
            (integralTateTwistBoundedConstructible ℓ E.1 X.hom d))) ≫
      ((integersModPowDerivedExtendScalars ℓ E.1 n X.left).commShiftIso (2 * d : ℤ)).hom.app
        ((finiteEtaleReading ℓ E.1 (n + 1) X).obj
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E.1 (n + 1)).obj
            (integralTateTwistBoundedConstructible ℓ E.1 X.hom d))) ≫
      (etaleReductionExtendScalarsIsoApp ℓ E.1 n X
        (integralTateTwistBoundedConstructible ℓ E.1 X.hom d)).hom⟦(2 * d : ℤ)⟧' =
    (etaleReductionExtendScalarsIsoApp ℓ E.1 n X
        ((shiftFunctor _ (2 * d : ℤ)).obj
          (integralTateTwistBoundedConstructible ℓ E.1 X.hom d))).hom ≫
      (finiteEtaleReading ℓ E.1 n X).map
        (boundedConstructibleIntegersModPowReductionShiftIso ℓ E.1 n X.left
          (integralTateTwistBoundedConstructible ℓ E.1 X.hom d) (2 * d : ℤ)).hom ≫
      ((finiteEtaleReading ℓ E.1 n X).commShiftIso (2 * d : ℤ)).hom.app
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E.1 n).obj
          (integralTateTwistBoundedConstructible ℓ E.1 X.hom d)) := by
    exact_mod_proofs (map_reductionShift_comp_etaleReductionExtendScalarsIsoApp ℓ E.1 n X
      (integralTateTwistBoundedConstructible ℓ E.1 X.hom d) (2 * d : ℤ))
  exact (integersModPowDerivedExtendScalars ℓ E.1 n X.left).map_comp_eq_comp_of_eq_comp_comp e₁ e₀
    hs h

end AlgebraicGeometry.ProEtale.CondensedRing
