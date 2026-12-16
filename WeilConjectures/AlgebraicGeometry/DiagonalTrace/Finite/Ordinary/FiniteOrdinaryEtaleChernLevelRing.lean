/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleCoordinateArrow

/-!
# The first Chern class with level coefficients

Let `Λ = O_E/ℓ^{n+1}`. This file specializes
`AlgebraicGeometry.Etale.singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_of_charP`
to `Λ`: read from `Λ[0]` and into `(μ_{ℓ^{n+1}} ⊗ Λ)[2]`, the first Chern class is the canonical
derived Chern arrow.

## Main results

* `DiagonalTrace.singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_levelRing`:
  the first Chern class with coefficients `Λ`, read from `Λ[0]` and into `(μ_{ℓ^{n+1}} ⊗ Λ)[2]`, is
  the canonical derived Chern arrow.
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

/-- The first Chern class with coefficients `Λ = O_E/ℓ^{n+1}`, read from `Λ[0]` and into
`(μ_{ℓ^{n+1}} ⊗ Λ)[2]`, is the canonical derived Chern arrow
`AlgebraicGeometry.Etale.ordinaryFiniteFirstChern`. -/
theorem singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_levelRing
    [NeZero (ringChar 𝚲)] [HasInvertibleExponent 𝚲 T] [CompactSpace T]
    [QuasiSeparatedSpace T] (L : T.Pic) :
    (Etale.singleFunctorObjUnitIso (ModuleCat.{u + 1} 𝚲) T).hom ≫ Etale.chernClass 𝚲 T L ≫
        (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1))).hom⟦(2 : ℤ)⟧' =
      Etale.ordinaryFiniteFirstChern (SpTowerClasses.FiniteRing l E n) (l ^ (n + 1))
        (ULift.ext (SpTowerClasses.coefficient_annihilates l E n)) T hT L :=
  Etale.singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_of_charP _ T _ hT L

end AlgebraicGeometry.ProEtale.DiagonalTrace
