/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineTransportOrdinary

/-!
# The pullback of the Tate object as a twist transport

Let `Λ` be a commutative ring of characteristic `n ≠ 0`. The identification
`Lf^* Λ_Y(1) ≅ Λ_X(1)` of the Tate twist datum (`AlgebraicGeometry.Etale.hasTateTwist`), read
through `Λ(1) ≅ μₙ ⊗ Λ` (`AlgebraicGeometry.Etale.tateObjectOneIsoFiniteEtaleTateLine`), is the
line comparison of a twist transport (`AlgebraicGeometry.Etale.OrdinaryFiniteTwistTransport`): it
sends `ζ ⊗ a` to `f^* ζ ⊗ a`.

## Main statements

- `AlgebraicGeometry.Etale.exists_ordinaryFiniteTwistTransport_tateObjectOneIso`
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

/- The statement is elaborated with the instances cached in `DerivedCategoryModule`, as are the
ordinary finite derived functors, so that the kernel does not compare instances which differ
only inside proofs. -/
attribute [local instance 100000] DerivedCategoryModule.hasSheafify
  DerivedCategoryModule.isGrothendieckAbelian

/-- There is a twist transport whose line comparisons are the identifications
`Lf^* Λ_Y(1) ≅ Λ_X(1)` of the Tate twist datum, read through `Λ(1) ≅ μₙ ⊗ Λ`. -/
theorem exists_ordinaryFiniteTwistTransport_tateObjectOneIso (Λ : Type (u + 1)) [CommRing Λ]
    [Finite Λ] [NeZero (ringChar Λ)] :
    ∃ t : OrdinaryFiniteTwistTransport Λ (ringChar Λ) ringChar.Nat.cast_ringChar,
      ∀ {X Y : Scheme.{u}} [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] (f : X ⟶ Y)
        (hY : IsUnit ((ringChar Λ : ℕ) : Γ(Y, ⊤))),
        (ordinaryFinitePullback Λ f).map
            (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv ≫
          (leftDerivedUpperStarTateObjectIso f 1).hom =
        (ordinaryFiniteSinglePullbackIso Λ f).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map (t.line f hY).hom ≫
          (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv :=
  ⟨finiteEtaleTateLineTwistTransport Λ, fun f hY ↦
    ordinaryFinitePullback_map_tateObjectOneIso_inv_comp Λ f hY⟩

end AlgebraicGeometry.Etale
