/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelTest

/-!
# The test map of the kernel class in shriek form

Morphisms into `K ⊠ 𝔻_X K`, for `K ∈ Dctf(X, Λ)`, are determined by their test maps
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTest_injective`), since the
Künneth–Verdier isomorphism is the transpose of the pairing
(`AlgebraicGeometry.Etale.whiskerLeft_kunnethVerdierIso_hom_comp_counit`).

Let `c = (C, c₁, c₂, u)` be a cohomological correspondence on `K ∈ Dctf(X, Λ)` with support
`c : C ⟶ P = X ×_s X`. The test map `Rp₁_!(Rc_! Λ_C ⊗ Lp₂^* K) ⟶ K` of the kernel class in shriek
form `Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` is the coefficient `u : Lc₂^* K ⟶ Rc₁^! K`, read through
`Rp₁_!(Rc_! Λ_C ⊗ Lp₂^* K) ≅ Rc₁_! Lc₂^* K` and followed by the counit of `Rc₁_! ⊣ Rc₁^!`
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

/-- Morphisms to `K ⊠ 𝔻_X K` are determined by their test maps, for `K ∈ Dctf(X, Λ)`. -/
lemma kernelTest_injective (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {y y' : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))}
    (h : kernelTest a K y = kernelTest a K y') : y = y' := by
  sorry

/-- The test map of a composite `z ≫ y` is `Rp₁_!(z ⊗ Lp₂^* K)` followed by the test map of
`y`. -/
lemma kernelTest_comp
    {Z Z' : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (z : Z' ⟶ Z)
    (y : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    kernelTest a K (z ≫ y) =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map z).app _) ≫
        kernelTest a K y := by
  sorry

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
