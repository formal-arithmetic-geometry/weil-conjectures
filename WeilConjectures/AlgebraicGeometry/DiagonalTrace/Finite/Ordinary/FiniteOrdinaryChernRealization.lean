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
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.DiagonalTrace

open SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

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
    evaluatedChern l E c L n = finiteOrdinaryCoordinateArrow l E n T cc a := by
  obtain ⟨a₁, β₁, ha₁, hβ₁, h₁⟩ := hc L n
  obtain ⟨a₂, β₂, ha₂, hβ₂, h₂⟩ :=
    finiteOrdinary_boundary_of_scalar_class l E T c.kummer n cc L a hclass
  have hβ : β₁ = β₂ := eq_of_heq (hβ₁.trans hβ₂.symm)
  have ha₁' := eq_of_heq ha₁
  have ha₂' := eq_of_heq ha₂
  subst hβ ha₁' ha₂'
  exact finiteQuotient_detects_derived_arrows l E T n (finiteLine l E T n) (h₁.trans h₂.symm)

end AlgebraicGeometry.ProEtale.DiagonalTrace
