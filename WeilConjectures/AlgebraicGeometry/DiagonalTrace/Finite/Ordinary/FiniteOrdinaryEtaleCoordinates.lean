/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryClassRealization
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ChernClassFiniteComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerClassCoefficientsChar

/-!
# Coefficient coordinates of the comparison of étale and pro-étale constant coefficients

Let `Λ = O_E/ℓ^{n+1}` and let `C` be the comparison from étale to pro-étale constant coefficients
(`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparison`). Coefficient
coordinates `cc` on a scheme `T` identify the comparison of the constant sheaf and of the finite
Tate line `μ_{ℓ^{n+1}} ⊗ Λ` with the level `n` unit and Tate line of towers. This file reads them
as identifications of `C` of the monoidal unit and of the Tate object `Λ(1)`.

## Main definitions

* `AlgebraicGeometry.ProEtale.DiagonalTrace.levelUnitCoordinateIso`: `C(𝟙) ≅ Λ_T[0]` (level `n`).
* `AlgebraicGeometry.ProEtale.DiagonalTrace.levelTateCoordinateIso`: `C(Λ(1)) ≅ L_T[0]`, where
  `L_T` is the level `n` Tate line.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale.DiagonalTrace

open Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] (T : Scheme.{u})
  {hT : IsUnit ((l ^ (n + 1) : ℕ) : Γ(T, ⊤))} (cc : SpTowerP1.CoefficientCoordinates l E n T hT)

/-- The identification `C(𝟙) ≅ Λ_T[0]` of the comparison of the monoidal unit with the level `n`
coefficient sheaf given by coefficient coordinates. -/
def levelUnitCoordinateIso :
    (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).obj
        (𝟙_ (FiniteCoefficientEtaleDerivedCategory T 𝚲)) ≅
      finiteKummerUnit l E T n :=
  (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).mapIso
      (Etale.singleFunctorObjUnitIso (ModuleCat.{u + 1} 𝚲) T).symm ≪≫
    ((finiteCoefficientIntrinsicComparison T
      (SpTowerShriek.R l E n)).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso cc.unit

variable [NeZero (ringChar 𝚲)] [HasInvertibleExponent 𝚲 T]

/-- The identification `C(Λ(1)) ≅ L_T[0]` of the comparison of the Tate object with the level `n`
Tate line given by coefficient coordinates, through `Λ(1) ≅ μ_{ℓ^{n+1}} ⊗ Λ`. -/
def levelTateCoordinateIso :
    (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).obj
        (Etale.tateObject 𝚲 T 1) ≅
      (DerivedCategory.singleFunctor _ 0).obj (SpTowerClasses.finiteLine l E T n) :=
  (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).mapIso
      (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1))) ≪≫
    ((finiteCoefficientIntrinsicComparison T
      (SpTowerShriek.R l E n)).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso cc.line

end AlgebraicGeometry.ProEtale.DiagonalTrace
