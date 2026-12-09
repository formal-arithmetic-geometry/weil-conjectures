/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.External
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClassPushforward

/-!
# The kernel pushforward and the kernel class in shriek form, finite coefficients

Let `Ω` be a field, `Λ` a finite ring of exponent invertible in `Ω`, `X` and `T` separated
`Ω`-schemes of finite type with structure morphisms `a` and `a_T`, `f : T ⟶ X` a proper morphism
over `Ω`, `q = f × f : T ×_s T ⟶ X ×_s X` and `M ∈ D(T, Λ)`. This file defines

* the *Verdier-dual pushforward* `χ_f : Rf_* 𝔻_T M ⟶ 𝔻_X (Rf_* M)`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.verdierDualPushforwardMap`), the
  tensor–Hom transpose of `Rf_* M ⊗ Rf_* 𝔻_T M ⟶ Rf_* (M ⊗ 𝔻_T M) ⟶ Rf_* ω_T ⟶ ω_X`;
* the *Künneth map* `Π_f : Rf_* N₁ ⊠ Rf_* N₂ ⟶ Rq_* (N₁ ⊠ N₂)`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.prodMapKunnethMap`), an isomorphism by
  the ordinary external Künneth formula;
* the *kernel pushforward* `ρ_f = (1 ⊠ χ_f) ∘ Π_f⁻¹ : Rq_* (M ⊠ 𝔻_T M) ⟶ Rf_* M ⊠ 𝔻_X (Rf_* M)`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPushforward`);
* the *kernel class in shriek form* `θ_c : Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` of a correspondence, the
  `Rc_! ⊣ Rc^!` transpose of the mate of the coefficient followed by the external duality
  isomorphism (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelShriek`). The kernel
  class is the transpose of `θ_c` followed by the evaluation kernel
  (`CohomologicalCorrespondence.kernelClass_eq_homEquiv`).

## Implementation details

`CohomologicalCorrespondence.evaluationKernelProd` is `evaluationKernel` with the diagonal spelled
`productDiagonal a`, as in the kernel class and the kernel exchange, so that the objects match
syntactically.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

/-- The evaluation kernel `e_K : K ⊠ 𝔻_X K ⟶ RΔ_* ω_X`, with the diagonal `Δ = productDiagonal a`
of target `pullback a a`. -/
noncomputable def evaluationKernelProd {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω))
    [HasCompactification a]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K)) ⟶
      (R((productDiagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) :=
  evaluationKernel a K

/-! ### The kernel class in shriek form -/

section KernelShriek

variable [HasInvertibleExponent Λ (Spec (.of Ω))] {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)}
  [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

/-- The *kernel class in shriek form* `Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` of a correspondence on
`K ∈ Dctf(X, Λ)`: the `Rc_! ⊣ Rc^!` transpose of the mate of the coefficient followed by the
external duality isomorphism `𝓗_c(K) ≅ Rc^! (K ⊠ 𝔻_X K)`. -/
noncomputable def kernelShriek (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    (R(c.support)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ _) ⟶
      externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K)) :=
  ((rightDerivedUpperShriekAdjunction Λ c.support).homEquiv _ _).symm
    (c.mate ≫ (c.verdierDualityIso hK).hom)

/-- The kernel class is the `Rc_! ⊣ Rc^!` transpose of the kernel class in shriek form followed
by the evaluation kernel. -/
lemma kernelClass_eq_homEquiv (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.kernelClass hK =
      (rightDerivedUpperShriekAdjunction Λ c.support).homEquiv _ _
        (c.kernelShriek hK ≫ evaluationKernelProd a K) := by
  rw [Adjunction.homEquiv_naturality_right, kernelShriek, Equiv.apply_symm_apply, kernelClass,
    Category.assoc, evaluationKernelProd]

end KernelShriek

/-! ### The kernel pushforward -/

section Pushforward

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The *Verdier-dual pushforward* `χ_f : Rf_* 𝔻_T M ⟶ 𝔻_X (Rf_* M)` of a proper `f`: the
tensor–Hom transpose of the cup product, the evaluation and the trace,
`Rf_* M ⊗ Rf_* 𝔻_T M ⟶ Rf_* (M ⊗ 𝔻_T M) ⟶ Rf_* ω_T ⟶ ω_X`. -/
noncomputable def verdierDualPushforwardMap :
    (R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M)) ⟶
      (verdierDual Λ a).obj (op ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) :=
  (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
      ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)).homEquiv _ _
    (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M ((verdierDual Λ aT).obj (op M)) ≫
      (R((f)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ aT M) ≫
      dualizingComplexTrace Λ f a hf)

variable (N₁ N₂ : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The *Künneth map* `Π_f : Rf_* N₁ ⊠ Rf_* N₂ ⟶ Rq_* (N₁ ⊠ N₂)` of the product map
`q = f × f`. -/
noncomputable def prodMapKunnethMap :
    externalProduct (ModuleCat.{u + 1} Λ) a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj N₁)
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj N₂) ⟶
      (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).obj
        (externalProduct (ModuleCat.{u + 1} Λ) aT aT N₁ N₂) :=
  kunnethMapOfSquares (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.fst aT aT)
    (pullback.snd aT aT) (pullback.fst a a) (pullback.snd a a) f f (by simp) (by simp) N₁ N₂

/-- The Künneth map of the product map `f × f` is an isomorphism. -/
instance isIso_prodMapKunnethMap [HasInvertibleExponent Λ (Spec (.of Ω))] :
    IsIso (prodMapKunnethMap hf N₁ N₂) := by
  subst hf
  exact isIso_externalProductKunnethMap_of_finite Λ a a f f N₁ N₂

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- The *kernel pushforward*
`ρ_f = (1 ⊠ χ_f) ∘ Π_f⁻¹ : Rq_* (M ⊠ 𝔻_T M) ⟶ Rf_* M ⊠ 𝔻_X (Rf_* M)`. -/
noncomputable def kernelPushforward :
    (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).obj
        (externalProduct (ModuleCat.{u + 1} Λ) aT aT M ((verdierDual Λ aT).obj (op M))) ⟶
      externalProduct (ModuleCat.{u + 1} Λ) a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
        ((verdierDual Λ a).obj (op ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))) :=
  inv (prodMapKunnethMap hf M ((verdierDual Λ aT).obj (op M))) ≫
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualPushforwardMap hf M))

end Pushforward

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
