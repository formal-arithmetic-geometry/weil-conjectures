/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalizationTriangle
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.OpenClosedPieces

/-!
# The open–closed triangle of the pieces

Let `j : U ⟶ X` be a quasi-compact open immersion and `x : T ⟶ X` a closed immersion with
complementary images. For `K ∈ D(X_ét, Λ)` the open piece `K^U = j_! Lj^* K` and the closed piece
`K^Z = Rx_* Lx^* K` (`AlgebraicGeometry.Etale.openPiece`, `AlgebraicGeometry.Etale.closedPiece`)
sit in the open–closed triangle
```
K^U --ε--> K --η--> K^Z --> K^U⟦1⟧
```
of the counit `ε` of `j_! ⊣ Lj^*` (`AlgebraicGeometry.Etale.openPieceCounit`) and the unit `η` of
`Lx^* ⊣ Rx_*` (`AlgebraicGeometry.Etale.closedPieceUnit`). For an endomorphism `h` and
`ψ : Lh^* K ⟶ K`, the open and closed piece coefficients `ψ_U`, `ψ_Z` are compatible with `ε` and
`η`.

## Main statements

- `AlgebraicGeometry.Etale.exists_distTriang_openPieceCounit_closedPieceUnit`: the open–closed
  triangle.
- `AlgebraicGeometry.Etale.leftDerivedUpperStar_map_openPieceCounit_comp`,
  `AlgebraicGeometry.Etale.leftDerivedUpperStar_map_closedPieceUnit_comp`: the compatibility of
  the piece coefficients with `ε` and `η`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ]

section Triangle

variable {X U T : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (x : T ⟶ X)

/-- The counit `ε : K^U = j_! Lj^* K ⟶ K` of the adjunction `j_! ⊣ Lj^*`. -/
noncomputable def openPieceCounit
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    openPiece Λ j K ⟶ K :=
  (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app K

/-- The unit `η : K ⟶ K^Z = Rx_* Lx^* K` of the adjunction `Lx^* ⊣ Rx_*`. -/
noncomputable def closedPieceUnit
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    K ⟶ closedPiece Λ x K :=
  (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) x).unit.app K

/-- **The open–closed triangle** `j_! Lj^* K ⟶ K ⟶ Rx_* Lx^* K ⟶` for a quasi-compact open
immersion `j` and a closed immersion `x` with complementary images. -/
theorem exists_distTriang_openPieceCounit_closedPieceUnit [Finite Λ] [QuasiCompact j]
    [IsClosedImmersion x] (hjx : Set.range x.base = (Set.range j.base)ᶜ)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ∃ δ, Triangle.mk (openPieceCounit j K) (closedPieceUnit x K) δ ∈ distTriang _ := by
  sorry

variable {j x} {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- **The open piece coefficient is compatible with the counit**: for a cartesian square
`h_U ≫ j = j ≫ h` and `ψ : Lh^* K ⟶ K`, `ψ ∘ Lh^* ε = ε ∘ ψ_U`. -/
theorem leftDerivedUpperStar_map_openPieceCounit_comp {h : X ⟶ X} {hU : U ⟶ U}
    (sq : IsPullback hU j j h) (ψ : (L((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    (L((h)^*[ModuleCat.{u + 1} Λ])).map (openPieceCounit j K) ≫ ψ =
      openPieceCoeff sq ψ ≫ openPieceCounit j K := by
  sorry

/-- **The closed piece coefficient is compatible with the unit**: for `x ≫ h = x` and
`ψ : Lh^* K ⟶ K`, `ψ_Z ∘ Lh^* η = η ∘ ψ`. -/
theorem leftDerivedUpperStar_map_closedPieceUnit_comp {h : X ⟶ X} (hx : x ≫ h = x)
    (ψ : (L((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    (L((h)^*[ModuleCat.{u + 1} Λ])).map (closedPieceUnit x K) ≫ closedPieceCoeff hx ψ =
      ψ ≫ closedPieceUnit x K := by
  sorry

end Triangle

end AlgebraicGeometry.Etale
