/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalKernelWTheta
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTensorTwistComparisonCurried

/-!
# The coordinate identification of the twisted target on `W` as a shifted single identification

Let `a : W ⟶ Y`, `q : Y ⟶ S` and `K = a^* q^* Λ(1)[2]`. The identification
`θ : C K ≅ L_{W,n}[2]` of `comparisonTateTwoCoordinateIso` is `comparisonShiftSingleIso` for the
identification `K ≅ Λ_W(1)[2] ≅ (μ_{ℓ^{n+1}} ⊗ Λ)[2]` with the finite étale Tate line on `W` and
the coefficient coordinates of `W`
(`comparisonTateTwoCoordinateIso_eq_comparisonShiftSingleIso`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {D₁ D₂ D₃ : Type*} [Category* D₁] [Category* D₂] [Category* D₃]

/-- Let `C : D₁ ⥤ D₂` commute with endofunctors `S₁`, `S₂` through `cs`. Then the identification
`C K ≅ S₂ (G M)` given by `t : K ≅ S₁ T`, `u : T ≅ L` and `G j₀`, `G j₁` after `α : C L ≅ G N` is the
one given by `t ≪≫ S₁ u`, `α` and `G (j₀ ≪≫ j₁)`. -/
lemma mapIso_trans_commShift_trans_mapIso_eq (C : D₁ ⥤ D₂) (S1 : D₁ ⥤ D₁) (S2 : D₂ ⥤ D₂)
    (G : D₃ ⥤ D₂) (cs : S1 ⋙ C ≅ C ⋙ S2) {K T L : D₁} {N N' M : D₃}
    (t : K ≅ S1.obj T) (u : T ≅ L) (α : C.obj L ≅ G.obj N) (j₀ : N ≅ N') (j₁ : N' ≅ M) :
    C.mapIso t ≪≫ cs.app T ≪≫ S2.mapIso ((C.mapIso u ≪≫ α ≪≫ G.mapIso j₀) ≪≫ G.mapIso j₁) =
      C.mapIso (t ≪≫ S1.mapIso u) ≪≫ cs.app L ≪≫ S2.mapIso (α ≪≫ G.mapIso (j₀ ≪≫ j₁)) := by
  have h := cs.hom.naturality u.hom
  simp only [Functor.comp_map] at h
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc,
    reassoc_of% h]

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses DiagonalTrace

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} 𝚲

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)]

/-- **The coordinate identification of the twisted target as a shifted single identification.**
`comparisonTateTwoCoordinateIso` is `comparisonShiftSingleIso` for the identification
`La^* Lq^* Λ(1)[2] ≅ Λ_W(1)[2] ≅ (μ_{ℓ^{n+1}} ⊗ Λ)[2]` and the coefficient coordinates of `W`. -/
theorem comparisonTateTwoCoordinateIso_eq_comparisonShiftSingleIso {W Y S : Scheme.{u}}
    [HasInvertibleExponent 𝚲 W] [HasInvertibleExponent 𝚲 Y] [HasInvertibleExponent 𝚲 S]
    (a : W ⟶ Y) (q : Y ⟶ S) (cW : Chern l E W) {hW : IsUnit ((l ^ (n + 1) : ℕ) : Γ(W, ⊤))}
    (ccW : SpTowerP1.CoefficientCoordinates l E n W hW) :
    comparisonTateTwoCoordinateIso l E n a q cW ccW =
      comparisonShiftSingleIso l E n _
        (W.finiteEtaleTateLine (l ^ (n + 1)) 𝚲 (CharP.cast_eq_zero 𝚲 (l ^ (n + 1))))
        (((L(Etale.upperStar 𝐌ₙ a)).mapIso (Etale.leftDerivedUpperStarTateTwoIso 𝚲 q) ≪≫
            Etale.leftDerivedUpperStarTateTwoIso 𝚲 a) ≪≫
          (shiftFunctor _ (2 : ℤ)).mapIso
            (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1))))
        (ccW.line ≪≫ (lineEvaluation l E cW n).symm) :=
  Functor.mapIso_trans_commShift_trans_mapIso_eq
    (finiteCoefficientIntrinsicDerivedComparison W (SpTowerShriek.R l E n))
    (shiftFunctor _ (2 : ℤ)) (shiftFunctor _ (2 : ℤ)) (DerivedCategory.singleFunctor _ 0)
    ((finiteCoefficientIntrinsicComparison W
      (SpTowerShriek.R l E n)).mapDerivedCategory.commShiftIso (2 : ℤ))
    ((L(Etale.upperStar 𝐌ₙ a)).mapIso (Etale.leftDerivedUpperStarTateTwoIso 𝚲 q) ≪≫
      Etale.leftDerivedUpperStarTateTwoIso 𝚲 a)
    (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1)))
    (((finiteCoefficientIntrinsicComparison W
      (SpTowerShriek.R l E n)).mapDerivedCategorySingleFunctor 0).app _)
    ccW.line (lineEvaluation l E cW n).symm


end AlgebraicGeometry.ProEtale.SpTowerCalculus
