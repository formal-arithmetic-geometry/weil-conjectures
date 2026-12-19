/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryChernRealization
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassCoefficientPullbackEvaluation

/-!
# Level `n` cycle classes of tower classes of closed subschemes

Let `f : X ⟶ W` carry a coefficient pullback `θ`, and let `δ : f_* O_X ⟶ L_W[2]` be a tower class
whose composite with the unit `O_W ⟶ f_* O_X` of `θ` is the first Chern class of a line bundle
`L`. Then its level `n` cycle class, the level `n` unit `Λ_W ⟶ Rf_* Lf^* Λ_W ≅ Rf_* Λ_X` followed
by the level `n` evaluation of `δ`, is the comparison from étale to pro-étale coefficients of any
étale arrow `Λ ⟶ μ_{ℓ^{n+1}} ⊗ Λ[2]` whose class is the Kummer boundary of `L`.

## Main statements

* `AlgebraicGeometry.ProEtale.DiagonalTrace.levelCycleClass_eq_finiteOrdinaryCoordinateArrow`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.DiagonalTrace

open SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- **The level `n` cycle class of a tower class is the comparison of an étale Kummer class.**
If the composite of `δ : f_* O_X ⟶ L_W[2]` with the unit of a coefficient pullback `θ` is the first
Chern class of `L`, for Chern data with the finite Kummer normalization, then the level `n` unit of
`Lf^* ⊣ Rf_*` at `Λ_W`, followed by `Rf_* Lf^* Λ_W ≅ Rf_* Λ_X` and the level `n` evaluation of
`δ`, is the comparison of every étale arrow `Λ ⟶ μ_{ℓ^{n+1}} ⊗ Λ[2]` with the Kummer class of
`L`. -/
theorem levelCycleClass_eq_finiteOrdinaryCoordinateArrow {b : SpTowerShriek.Base l E}
    {X W : Scheme.{u}} {f : X ⟶ W} {g : SpTowerShriek.Geometry l E b f}
    (θ : CoefficientPullback l E b f g) (cW : Chern l E W) (hc : FiniteChernNormalization l E cW)
    (L : W.Pic) (δ : (SpTowerShriek.push l E b g).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) (hδ : unitArrow l E θ ≫ δ = firstChern l E cW L)
    (n : ℕ) [Finite (SpTowerShriek.R l E n)]
    {hW : IsUnit ((l ^ (n + 1) : ℕ) : Γ(W, ⊤))}
    (cc : SpTowerP1.CoefficientCoordinates l E n W hW)
    (a : Etale.ordinaryFiniteUnit (FiniteRing l E n) W ⟶
      (Etale.ordinaryFiniteLine (FiniteRing l E n) (l ^ (n + 1))
        (ULift.ext (coefficient_annihilates l E n)) W)⟦(2 : ℤ)⟧)
    (hclass : Etale.ordinaryFiniteClass (FiniteRing l E n) W
      (Scheme.finiteEtaleTateLine W (l ^ (n + 1)) (FiniteRing l E n)
        (ULift.ext (coefficient_annihilates l E n))) 2 a =
      Sheaf.H.map (Etale.ordinaryFiniteRootMap (FiniteRing l E n) (l ^ (n + 1))
        (ULift.ext (coefficient_annihilates l E n)) W) 2
          (W.kummerδ₁ (l ^ (n + 1)) hW (Scheme.Pic.toCohomologicalPicardGroup W L))) :
    ((SpTowerShriek.ev l E W n).mapDerivedCategorySingleFunctor 0).inv.app _ ≫
        (Scheme.proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
          f).mapDerivedCategoryRightDerivedAdjunction.unit.app
          ((SpTowerShriek.Ev l E W n).obj (unit W (Arings l E W))) ≫
        (Scheme.proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f).rightDerivedFunctor.map
          (levelUnitPullIso l E f n).hom ≫
        (g.pushEvaluation n).inv.app (unit X (Arings l E X)) ≫
        (SpTowerShriek.Ev l E W n).map δ ≫
        ((SpTowerShriek.Ev l E W n).commShiftIso (2 : ℤ)).hom.app (line l E cW) ≫
        (((SpTowerShriek.ev l E W n).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map (lineEvaluation l E cW n).hom)⟦(2 : ℤ)⟧' =
      finiteOrdinaryCoordinateArrow l E n W cc a := by
  rw [← evaluatedChern_eq_finiteOrdinaryCoordinateArrow l E W cW hc L n cc a hclass,
    ← map_unitArrow_comp_pushEvaluation_hom_app_assoc l E θ n, Iso.hom_inv_id_app_assoc,
    evaluatedChern, mapSingleArrow, ← hδ]
  simp only [Functor.map_comp, Category.assoc]
  rfl

end AlgebraicGeometry.ProEtale.DiagonalTrace
