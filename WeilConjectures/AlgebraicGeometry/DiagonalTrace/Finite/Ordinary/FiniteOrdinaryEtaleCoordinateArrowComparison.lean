/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleCoordinateArrow

/-!
# Étale arrows in coefficient coordinates

Let `Λ = O_E/ℓ^{n+1}`, let `C` be the comparison from étale to pro-étale constant coefficients
(`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparison`) and let `cc` be
coefficient coordinates on a scheme `T`. This file reads the image under `C` of an étale arrow
`x : 𝟙 ⟶ Λ(1)[2]`, in the coordinates `levelUnitCoordinateIso` and `levelTateCoordinateIso`, as
the coordinate arrow `finiteOrdinaryCoordinateArrow` of `x` read from `Λ[0]` and into
`(μ_{ℓ^{n+1}} ⊗ Λ)[2]`.

## Main results

* `DiagonalTrace.levelUnitCoordinateIso_inv_comp_map_comp_levelTateCoordinateIso`:
  the coordinates of `C(x)` are `finiteOrdinaryCoordinateArrow` of `x`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale.DiagonalTrace

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

variable (n : ℕ) (T : Scheme.{u}) {hT : IsUnit ((l ^ (n + 1) : ℕ) : Γ(T, ⊤))}

variable [Finite (SpTowerShriek.R l E n)] (cc : SpTowerP1.CoefficientCoordinates l E n T hT)
  [NeZero (ringChar 𝚲)] [HasInvertibleExponent 𝚲 T]

/-- In the coefficient coordinates `levelUnitCoordinateIso` and `levelTateCoordinateIso`, the
comparison `C(x)` of an étale arrow `x : 𝟙 ⟶ Λ(1)[2]` is the coordinate arrow
`finiteOrdinaryCoordinateArrow` of `x` read from `Λ[0]` and into `(μ_{ℓ^{n+1}} ⊗ Λ)[2]`. -/
theorem levelUnitCoordinateIso_inv_comp_map_comp_levelTateCoordinateIso
    (x : 𝟙_ (FiniteCoefficientEtaleDerivedCategory T 𝚲) ⟶
      (Etale.tateObject 𝚲 T 1)⟦(2 : ℤ)⟧) :
    (levelUnitCoordinateIso l E n T cc).inv ≫
        (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).map x ≫
        (((finiteCoefficientIntrinsicComparison T
          (SpTowerShriek.R l E n)).mapDerivedCategory).commShiftIso (2 : ℤ)).hom.app _ ≫
        (levelTateCoordinateIso l E n T cc).hom⟦(2 : ℤ)⟧' =
      finiteOrdinaryCoordinateArrow l E n T cc
        ((Etale.singleFunctorObjUnitIso (ModuleCat.{u + 1} 𝚲) T).hom ≫ x ≫
          (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1))).hom⟦(2 : ℤ)⟧') :=
  SpTowerClasses.mapIso_inv_comp_map_comp_commShiftIso_comp_mapIso_hom
    (comparisonUpperStar (ModuleCat.{u + 1} 𝚲) T)
    (finiteCoefficientIntrinsicRealization T (SpTowerShriek.R l E n))
    (Etale.singleFunctorObjUnitIso (ModuleCat.{u + 1} 𝚲) T)
    (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1))) cc.unit cc.line 2 x

end AlgebraicGeometry.ProEtale.DiagonalTrace
