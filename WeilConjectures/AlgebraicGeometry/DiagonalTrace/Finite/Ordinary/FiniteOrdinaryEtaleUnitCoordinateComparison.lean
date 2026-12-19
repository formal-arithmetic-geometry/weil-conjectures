/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleUnitPullback

/-!
# The étale unit comparison in coefficient coordinates

Coefficient coordinates on `X` and `Y` identify `C(𝟙)` with the level `n` coefficient sheaves `Λ_X`
and `Λ_Y` placed in degree zero (`AlgebraicGeometry.ProEtale.DiagonalTrace.levelUnitCoordinateIso`).
Through these identifications and the commutation `Lf^* C ≅ C Lf^*` of the comparison `C` with the
derived pullbacks, the unit comparison `η : Lf^* 𝟙 ⟶ 𝟙` of the monoidal étale derived pullback is
the canonical identification `Lf^* Λ_Y ≅ Λ_X`
(`AlgebraicGeometry.ProEtale.SpTowerClasses.levelUnitPullIso`).

## Main statements

* `DiagonalTrace.map_levelUnitCoordinateIso_inv_comp_η_comp_levelUnitCoordinateIso`:
  the unit comparison of the étale derived pullback is the canonical identification
  `Lf^* Λ_Y ≅ Λ_X`.

## Implementation details

The statement is assembled from the abstract diagram chases and the computation in sheaves of
`DiagonalTrace.map_unit_inv_comp_pullbackIso_inv_app_comp_map_η_comp_unit_hom`.
It is kept in its own file because checking the assembled proof term is expensive.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.DiagonalTrace

open Scheme WeilConjectures

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)]

attribute [local instance] AlgebraicGeometry.Etale.leftDerivedUpperStarMonoidal in
/-- **The étale unit comparison in coefficient coordinates.** Through the identifications
`C(𝟙) ≅ Λ[0]` given by coefficient coordinates and the commutation `Lf^* C ≅ C Lf^*` of the
comparison `C` with the derived pullbacks, the unit comparison `Lf^* 𝟙 ⟶ 𝟙` of the monoidal
étale derived pullback is the canonical identification `Lf^* Λ_Y ≅ Λ_X` of level `n` coefficient
sheaves (`AlgebraicGeometry.ProEtale.SpTowerClasses.levelUnitPullIso`). -/
theorem map_levelUnitCoordinateIso_inv_comp_η_comp_levelUnitCoordinateIso
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {hX : IsUnit ((l ^ (n + 1) : ℕ) : Γ(X, ⊤))}
    (ccX : SpTowerP1.CoefficientCoordinates l E n X hX)
    {hY : IsUnit ((l ^ (n + 1) : ℕ) : Γ(Y, ⊤))}
    (ccY : SpTowerP1.CoefficientCoordinates l E n Y hY) :
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).map
        (levelUnitCoordinateIso l E n Y ccY).inv ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app
        (𝟙_ _) ≫
      (finiteCoefficientIntrinsicDerivedComparison X (SpTowerShriek.R l E n)).map
        (Functor.OplaxMonoidal.η (L(Etale.upperStar (ModuleCat.{u + 1} 𝚲) f))) ≫
      (levelUnitCoordinateIso l E n X ccX).hom =
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).map
        (((SpTowerShriek.ev l E Y n).mapDerivedCategorySingleFunctor 0).inv.app _) ≫
      (SpTowerClasses.levelUnitPullIso l E f n).hom ≫
      ((SpTowerShriek.ev l E X n).mapDerivedCategorySingleFunctor 0).hom.app _ := by
  refine Eq.trans (Functor.map_singleIso_inv_comp_inv_app_comp_map_comp_singleIso_hom _ _ _
    (finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f)
    (Functor.derivedPastedSquareIso_hom_app_singleFunctor _ _ _ _ _ _ _) _ _ ccY.unit ccX.unit _ _
    ?_ (map_unit_inv_comp_pullbackIso_inv_app_comp_map_η_comp_unit_hom l E n f ccX ccY))
    (Functor.map_inv_app_comp_singleIso_hom_comp_hom_app _).symm
  transport_exact Etale.map_singleFunctorObjUnitIso_hom_comp_η_comp_inv (ModuleCat.{u + 1} 𝚲) f

end AlgebraicGeometry.ProEtale.DiagonalTrace
