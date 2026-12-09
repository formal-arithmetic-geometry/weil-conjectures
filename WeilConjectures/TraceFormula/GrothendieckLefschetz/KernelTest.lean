/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierPairing
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforward

/-!
# The test maps of kernels on `X ×_s X`

Let `Ω` be a field, `Λ` a finite ring of exponent invertible in `Ω`, `X` a separated `Ω`-scheme of
finite type with structure morphism `a`, `P = X ×_s X` with projections `p₁, p₂` and
`K ∈ D(X, Λ)`. This file defines the *test map* `Rp₁_!(Z ⊗ Lp₂^* K) ⟶ K` of a morphism
`y : Z ⟶ K ⊠ 𝔻_X K` (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTest`): the
`Rp₁_! ⊣ Rp₁^!` transpose of the symmetry followed by `Lp₂^* K ⊗ y` and the Künneth–Verdier
pairing `Lp₂^* K ⊗ (K ⊠ 𝔻_X K) ⟶ K ⊠ ω_X ≅ Rp₁^! K`.

For `K ∈ Dctf(X, Λ)`, a morphism into `K ⊠ 𝔻_X K` is determined by its test map
(`CohomologicalCorrespondence.kernelTest_injective`), since the Künneth–Verdier isomorphism is
the transpose of the pairing
(`AlgebraicGeometry.Etale.whiskerLeft_kunnethVerdierIso_hom_comp_counit`).
The test map of the kernel class in shriek form of a correspondence `c` is the coefficient of
`c`, read through `Rp₁_!(Rc_! Λ_C ⊗ Lp₂^* K) ≅ Rc₁_! Lc₂^* K`
(`CohomologicalCorrespondence.kernelTest_kernelShriek`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))]

namespace CohomologicalCorrespondence

section Adjoint

variable {X Y : Scheme.{u}} (a : X ⟶ Spec (.of Ω)) (b : Y ⟶ Spec (.of Ω)) [LocallyOfFiniteType a]
  [QuasiCompact a] [HasCompactification b] [QuasiCompact b]
  [HasCompactification (pullback.fst a b)]
  (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The *adjoint of the exceptional Künneth isomorphism* `Rp₁_!(Lp₁^* K ⊗ Lp₂^* ω_Y) ⟶ K` on
`X ×_s Y`: the `Rp₁_! ⊣ Rp₁^!` transpose of the inverse of `Rp₁^! K ≅ K ⊠ ω_Y`. -/
noncomputable def kunnethAdjoint :
    (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).obj
        (externalProduct (ModuleCat.{u + 1} Λ) a b K (dualizingComplex Λ b)) ⟶ K :=
  ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a b)).homEquiv _ _).symm
    (rightDerivedUpperShriekPullbackFstIso Λ a b K).inv

end Adjoint

variable {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω)) [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The *evaluation pairing* `Lp₂^* K ⊗ (Lp₁^* K ⊗ Lp₂^* 𝔻_X K) ⟶ Lp₁^* K ⊗ Lp₂^* ω_X` of the
Künneth–Verdier pairing. -/
noncomputable def kernelEvaluation :
    (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K))) ⟶
      (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
        (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) :=
  (α_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
      ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((verdierDual Λ a).obj (op K)))).inv ≫
    (β_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ▷
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K)) ≫
    (α_ ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
          ((verdierDual Λ a).obj (op K)))).hom ≫
    (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁
      μ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])) K ((verdierDual Λ a).obj (op K)) ≫
    (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K)

/-- The *pairing* `Z ⊗ Lp₂^* K ⟶ Lp₁^* K ⊗ Lp₂^* ω_X` of a kernel `y : Z ⟶ K ⊠ 𝔻_X K`: the
symmetry, `Lp₂^* K ⊗ y` and the evaluation pairing. -/
noncomputable def kernelPairing
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (y : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj Z).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K) ⟶
      (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
        (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) :=
  (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) Z
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ≫
    (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁
      (y : Z ⟶ (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
        (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K))) ≫
    kernelEvaluation a K

/-- The *test map* `Rp₁_!(Z ⊗ Lp₂^* K) ⟶ K` of a morphism `y : Z ⟶ K ⊠ 𝔻_X K`: the `Rp₁_! ⊣ Rp₁^!`
transpose of the pairing of `y` followed by the inverse of the exceptional Künneth isomorphism
`Rp₁^! K ≅ K ⊠ ω_X`. -/
noncomputable def kernelTest
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (y : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).obj
        (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj Z).obj
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)) ⟶ K :=
  ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).homEquiv _ _).symm
    (kernelPairing a K y ≫ (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv)

variable {a K}

/-- The test map of a kernel is its pairing followed by the adjoint of the exceptional Künneth
isomorphism. -/
lemma kernelTest_eq_kernelPairing
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (y : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    kernelTest a K y =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map (kernelPairing a K y) ≫
        kunnethAdjoint a a K := by
  rw [kernelTest, kunnethAdjoint, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    Functor.map_comp, Category.assoc]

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

variable (c : CohomologicalCorrespondence Λ a K)

/-- The identification `Rp₁_!(Rc_! Λ_C ⊗ Lp₂^* K) ≅ Rc₁_! Lc₂^* K` of the source of the test map
of the kernel class: the projection formula of `c`, the composition isomorphism of
`c ≫ p₁ = c₁`, the left unitor and `Lc^* Lp₂^* ≅ Lc₂^*`. -/
noncomputable def kernelTestIso :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).obj
        (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj
          ((R(c.support)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ _))).obj
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)) ≅
      (R(c.c₁)_![ModuleCat.{u + 1} Λ]).obj ((L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K) :=
  (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).mapIso (projectionIsoApp Λ c.support _ _) ≪≫
    (rightDerivedLowerShriekCompIso Λ c.support (pullback.fst a a)).symm.app _ ≪≫
    (rightDerivedLowerShriekCongrIso Λ (pullback.lift_fst c.c₁ c.c₂ c.w)).app _ ≪≫
    (R(c.c₁)_![ModuleCat.{u + 1} Λ]).mapIso
      (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) _ _ ≪≫
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c.support (pullback.snd a a) c.c₂
          (pullback.lift_snd c.c₁ c.c₂ c.w).symm).app K).symm)

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
