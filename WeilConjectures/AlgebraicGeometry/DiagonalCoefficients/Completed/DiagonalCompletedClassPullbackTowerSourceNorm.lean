/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackTowerOrdinary
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackTowerScalar
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackTowerReduction

/-! # Normalization of the reduced pullback of an integral sheaf

The reduction of a map `b : f^* M ⟶ M'` of integral sheaves through the comparison
`DiagonalReductionPresentation.comparison` of reduction towers is normalized by `b`: its
adjoint transpose, precomposed with the quotient maps, is the transpose of `b` followed by the
quotient maps on `W'` (`comparison_reduction_normalization`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale

/-- The reduction of a map `b : f^* M ⟶ M'` through the comparison of reduction towers induced by
`diagonalScalarPullIso` is normalized by `b` on every level. -/
theorem comparison_reduction_normalization (l : ℕ) [Fact l.Prime] {W W' : Scheme.{u}}
    (f : W' ⟶ W) [DiagonalTraceLocalizations l W] [DiagonalTraceLocalizations l W']
    (O : DiagonalReductionPresentation l (diagonalScalarExtension l W))
    (O' : DiagonalReductionPresentation l (diagonalScalarExtension l W'))
    (M : DiagonalAb W) (M' : DiagonalAb W') (b : (upperStar Ab.{u + 1} f).obj M ⟶ M') (n : ℕ) :
    (diagonalScalarAdjunction l W).unit.app M ≫
        (diagonalForget l W).map ((O.π n).app M ≫
          ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).homEquiv
            _ _) (((DiagonalReductionPresentation.comparison (diagonalAbPull f)
              (DiagonalTrace.diagonalRlimPull l f) O O'
              (diagonalScalarPullIso l f)).hom.app M).app (op n) ≫
              (O'.E.map b).app (op n))) =
      ((upperStarLowerStarAdjunction Ab.{u + 1} f).homEquiv _ _) b ≫
        (lowerStar Ab.{u + 1} f).map
          ((diagonalScalarAdjunction l W').unit.app M' ≫
            (diagonalForget l W').map ((O'.π n).app M')) := by
  let P := upperStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f
  let adjP := upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f
  have h1 := adjP.unit.naturality ((O.π n).app M)
  have h2 := DiagonalReductionPresentation.comparison_spec (diagonalAbPull f)
    (DiagonalTrace.diagonalRlimPull l f) O O'
    (diagonalScalarPullIso l f) n M
  have h3 := (O'.π n).naturality b
  have h4 := (diagonalScalarAdjunction l W').unit.naturality b
  have h5 := diagonalScalarPullIso_unit l f M
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj,
    evaluation_obj_map] at h1 h3 h4
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc]
  erw [reassoc_of% h1]
  rw [← Functor.map_comp (lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f)]
  erw [reassoc_of% h2]
  erw [← h3]
  rw [Functor.map_comp (lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f),
    ← Category.assoc (adjP.unit.app _), Functor.map_comp (diagonalForget l W), ← Category.assoc]
  erw [h5]
  erw [Category.assoc]
  congr 1
  have hfl {X Z : DiagonalMod l W'} (x : X ⟶ Z) :
      (diagonalForget l W).map
        ((lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).map x) =
      (lowerStar Ab.{u + 1} f).map ((diagonalForget l W').map x) := rfl
  rw [hfl, ← Functor.map_comp]
  erw [← Functor.map_comp]
  congr 1
  rw [Functor.map_comp, ← Category.assoc, ← h4, Category.assoc]

end AlgebraicGeometry.ProEtale
