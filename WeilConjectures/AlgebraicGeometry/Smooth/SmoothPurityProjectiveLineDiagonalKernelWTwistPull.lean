/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTensorTwistComparisonCurried
public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLinePullbackShift
public import WeilConjectures.AlgebraicGeometry.SpTowerP1.TowerP1CoefficientCoordinates
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassDiagonal
public import WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerClassCoefficientsChar
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityLineComparisonPullCoordinates

/-!
# The pulled-back Tate line as a shifted single identification

Let `a : X ⟶ Y`, `q : Y ⟶ S` and `L_Y = μ_{ℓ^{n+1}} ⊗ Λ` the finite étale Tate line on `Y`,
identified with the level `n` Tate line by coefficient coordinates of `Y`. Then
`comparisonShiftSingleIso` for the identification `La^* Lq^* Λ(1)[2] ≅ (a^* L_Y)[2]` and
`levelLineComparisonPullIso` is `comparisonShiftSingleIso` for
`La^* Lq^* Λ(1)[2] ≅ Λ_X(1)[2] ≅ L_X[2]` and the coefficient coordinates of `X`
(`comparisonShiftSingleIso_levelLineComparisonPullIso_eq`). These are the data of the twist
comparison `projectiveLinePullbackLevelTensorTwistComparison` and of
`comparisonTateTwoCoordinateIso` respectively.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

-- The pullback of the Tate line is stated for a general coefficient ring.
attribute [local instance 2000] CommRing.toRing

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} 𝚲

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)]

/-- **The pulled-back Tate line as a shifted single identification.** Let `L_Y` be the finite étale
Tate line on `Y`, identified with the level `n` Tate line by the coefficient coordinates of `Y`.
`comparisonShiftSingleIso` for the identification `La^* Lq^* Λ(1)[2] ≅ (a^* L_Y)[2]` pulled back
from `Lq^* Λ(1)[2] ≅ L_Y[2]` and `levelLineComparisonPullIso` is `comparisonShiftSingleIso` for
`La^* Lq^* Λ(1)[2] ≅ Λ_X(1)[2] ≅ L_X[2]` and the coefficient coordinates of `X`. -/
theorem comparisonShiftSingleIso_levelLineComparisonPullIso_eq {X Y S : Scheme.{u}}
    [HasInvertibleExponent 𝚲 X] [HasInvertibleExponent 𝚲 Y] [HasInvertibleExponent 𝚲 S]
    (a : X ⟶ Y) (q : Y ⟶ S) {b : SpTowerShriek.Base l E} (g : SpTowerShriek.Geometry l E b a)
    {cY : Chern l E Y} {cX : Chern l E X} (p : LinePullback l E a g cY cX)
    {hY : IsUnit ((l ^ (n + 1) : ℕ) : Γ(Y, ⊤))} (ccY : SpTowerP1.CoefficientCoordinates l E n Y hY)
    {hX : IsUnit ((l ^ (n + 1) : ℕ) : Γ(X, ⊤))}
    (ccX : SpTowerP1.CoefficientCoordinates l E n X hX) :
    comparisonShiftSingleIso l E n _ _
        (Etale.leftDerivedUpperStarMapShiftSingleIso 𝐌ₙ a
          (Etale.leftDerivedUpperStarTateTwoIso 𝚲 q ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso
            (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1)))))
        (levelLineComparisonPullIso l E g p n _ (ccY.line ≪≫ (lineEvaluation l E cY n).symm)) =
      comparisonShiftSingleIso l E n _
        (X.finiteEtaleTateLine (l ^ (n + 1)) 𝚲 (CharP.cast_eq_zero 𝚲 (l ^ (n + 1))))
        (((L(Etale.upperStar 𝐌ₙ a)).mapIso (Etale.leftDerivedUpperStarTateTwoIso 𝚲 q) ≪≫
            Etale.leftDerivedUpperStarTateTwoIso 𝚲 a) ≪≫
          (shiftFunctor _ (2 : ℤ)).mapIso
            (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1))))
        (ccX.line ≪≫ (lineEvaluation l E cX n).symm) := by
  obtain ⟨τ, hτ, hε⟩ := Etale.exists_upperStarFiniteEtaleTateLineIso_shift 𝚲 (l ^ (n + 1)) a q hY
  rw [levelLineComparisonPullIso_eq_coefficientCoordinates l E g p n ccY ccX τ hτ,
    comparisonShiftSingleIso_trans_mapIso, hε]

end AlgebraicGeometry.ProEtale.SpTowerCalculus
