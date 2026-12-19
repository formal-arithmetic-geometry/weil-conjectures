/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryBoundaryOfScalarClass
import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.FiniteQuotientDerivedDetection

/-!
# The level `n` first Chern class is the comparison of an étale Kummer class

Let `c` be Chern data on a scheme `T` satisfying the finite Kummer normalization
(`AlgebraicGeometry.ProEtale.SpTowerClasses.FiniteChernNormalization`), and let `L` be a line
bundle on `T`. Then the level `n` evaluation of the tower first Chern class of `L` is the
comparison, from étale to pro-étale coefficients, of any étale arrow
`Λ ⟶ μ_{ℓ^{n+1}} ⊗ Λ[2]` whose class is the Kummer boundary of `L`.

## Main statements

* `AlgebraicGeometry.ProEtale.DiagonalTrace.evaluatedChern_eq_finiteOrdinaryCoordinateArrow`

## Implementation details

`AlgebraicGeometry.ProEtale.DiagonalTrace.finiteKummerBoundary_evaluatedChern` is a separate
declaration so that the kernel unfolds the normalization only once.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.DiagonalTrace

open SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- Two arrows satisfying a boundary equality with the same `q`, `r` and boundary agree after
precomposition with `q`. -/
theorem finiteBoundaryEquality_comp_eq {D : Type*} [Category D] {X X' Y Y' : D}
    (q : X ⟶ X') (r : Y ⟶ Y') {a₁ a₂ : X' ⟶ Y'} {b : X ⟶ Y}
    (h₁ : finiteBoundaryEquality q r a₁ b) (h₂ : finiteBoundaryEquality q r a₂ b) :
    q ≫ a₁ = q ≫ a₂ := by
  obtain ⟨a₁', b₁, ha₁, hb₁, h₁⟩ := h₁
  obtain ⟨a₂', b₂, ha₂, hb₂, h₂⟩ := h₂
  obtain rfl := eq_of_heq ha₁
  obtain rfl := eq_of_heq ha₂
  obtain rfl := eq_of_heq hb₁
  obtain rfl := eq_of_heq hb₂
  rw [h₁, h₂]

/-- The finite Kummer normalization, read as the shared finite Kummer boundary equation for
the level `n` first Chern class. -/
theorem finiteKummerBoundary_evaluatedChern (T : Scheme.{u})
    (c : Chern l E T) (hc : FiniteChernNormalization l E c) (L : T.Pic)
    (n : ℕ) [Finite (SpTowerShriek.R l E n)] :
    FiniteKummerBoundary l E T n c.kummer L (evaluatedChern l E c L n) :=
  hc L n

/-- **The level `n` first Chern class is the comparison of an étale Kummer class.** For Chern
data `c` with the finite Kummer normalization, the level `n` first Chern class of a line bundle
`L` is the comparison, in the normalized coordinates `cc`, of every étale arrow
`Λ ⟶ μ_{ℓ^{n+1}} ⊗ Λ[2]` whose class is the Kummer boundary of `L`. -/
theorem evaluatedChern_eq_finiteOrdinaryCoordinateArrow (T : Scheme.{u})
    (c : Chern l E T) (hc : FiniteChernNormalization l E c) (L : T.Pic)
    (n : ℕ) [Finite (SpTowerShriek.R l E n)]
    {hT : IsUnit ((l ^ (n + 1) : ℕ) : Γ(T, ⊤))}
    (cc : SpTowerP1.CoefficientCoordinates l E n T hT)
    (a : Etale.ordinaryFiniteUnit (FiniteRing l E n) T ⟶
      (Etale.ordinaryFiniteLine (FiniteRing l E n) (l ^ (n + 1))
        (ULift.ext (coefficient_annihilates l E n)) T)⟦(2 : ℤ)⟧)
    (hclass : Etale.ordinaryFiniteClass (FiniteRing l E n) T
      (Scheme.finiteEtaleTateLine T (l ^ (n + 1)) (FiniteRing l E n)
        (ULift.ext (coefficient_annihilates l E n))) 2 a =
      Sheaf.H.map (Etale.ordinaryFiniteRootMap (FiniteRing l E n) (l ^ (n + 1))
        (ULift.ext (coefficient_annihilates l E n)) T) 2
          (T.kummerδ₁ (l ^ (n + 1)) hT (Scheme.Pic.toCohomologicalPicardGroup T L))) :
    evaluatedChern l E c L n = finiteOrdinaryCoordinateArrow l E n T cc a :=
  finiteQuotient_detects_derived_arrows l E T n (finiteLine l E T n)
    (finiteBoundaryEquality_comp_eq _ _ (finiteKummerBoundary_evaluatedChern l E T c hc L n)
      (finiteOrdinary_boundary_of_scalar_class l E T c.kummer n cc L a hclass))

end AlgebraicGeometry.ProEtale.DiagonalTrace
