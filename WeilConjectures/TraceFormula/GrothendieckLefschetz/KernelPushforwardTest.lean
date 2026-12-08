/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforward

/-!
# The test map of the kernel class

For a cohomological correspondence `c = (C, c₁, c₂, u)` on `K ∈ Dctf(X, Λ)` with support
`c : C ⟶ X ×_s X`, the test map of the kernel class in shriek form `Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` is
`Rp₁_!(Rc_! Λ_C ⊗ Lp₂^* K) ≅ Rc₁_! Lc₂^* K --Rc₁_! u--> Rc₁_! Rc₁^! K ⟶ K`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTest_kernelShriek`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

/-- **The test map of the kernel class**: the test map of the kernel class in shriek form of a
correspondence is the coefficient read through `Rp₁_!(Rc_! Λ_C ⊗ Lp₂^* K) ≅ Rc₁_! Lc₂^* K`,
followed by the counit of `Rc₁_! ⊣ Rc₁^!`. -/
theorem kernelTest_kernelShriek (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    kernelTest a K (c.kernelShriek hK) =
      c.kernelTestIso.hom ≫ (R(c.c₁)_![ModuleCat.{u + 1} Λ]).map c.coeff ≫
        (rightDerivedUpperShriekAdjunction Λ c.c₁).counit.app K := by
  sorry

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
