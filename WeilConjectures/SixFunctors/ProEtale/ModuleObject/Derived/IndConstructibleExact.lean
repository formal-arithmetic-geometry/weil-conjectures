/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Mathlib.CategoryTheory.Abelian.Subcategory
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IndConstructibleGrothendieck

/-!
# The inclusion of ind-constructible sheaves is exact

Kernels and cokernels in `IndCons(X, Λ)` are computed in the category of sheaves of
`Λ`-modules on `X_proét`, so the inclusion `IndCons(X, Λ) ⥤ Mod(X_proét, Λ)` is exact.

## Main results

* `AlgebraicGeometry.ProEtale.IsIndConstructibleHeart.exact_ι`
* `AlgebraicGeometry.ProEtale.CondensedRing.exact_ι_continuousMapRingObj`
* `AlgebraicGeometry.ProEtale.CondensedRing.exact_ι_padicIntegersRingObj`
* `AlgebraicGeometry.ProEtale.CondensedRing.exact_ι_padicAlgClRingObj`
-/

@[expose] public section

universe u' u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

variable {A : Type u'} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  {X : Scheme.{u}} {R : Sheaf (Scheme.ProEt.topology X) A} [MonObj R]

/-- If `IndCons(X, R)` is closed under kernels, cokernels, extensions and direct sums, its
inclusion into the category of sheaves of `R`-modules is exact: it preserves finite limits and
finite colimits. -/
theorem IsIndConstructibleHeart.exact_ι (hR : IsIndConstructibleHeart R) :
    haveI := hR.isClosedUnderKernels
    haveI := hR.isClosedUnderCokernels
    haveI := hR.isClosedUnderFiniteProducts
    PreservesFiniteLimits (IsIndConstructibleModuleObject R).ι ∧
      PreservesFiniteColimits (IsIndConstructibleModuleObject R).ι := by
  have := hR.isClosedUnderKernels
  have := hR.isClosedUnderCokernels
  have := hR.isClosedUnderFiniteProducts
  exact ⟨inferInstance, inferInstance⟩

namespace CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]

/-- For the coefficient ring `E` of a finite extension `E` of `ℚ_ℓ` and a separated finite-type
`k`-scheme `X`: the inclusion of `IndCons(X, E)` into the category of sheaves of `E`-modules on
`X_proét` is exact. -/
theorem exact_ι_continuousMapRingObj (E : Type) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] {X : Scheme.{u}}
    (aX : X ⟶ Spec (.of k)) [LocallyOfFiniteType aX] [QuasiCompact aX] [IsSeparated aX] :
    haveI := (isIndConstructibleHeart_continuousMapRingObj ℓ E aX).isClosedUnderKernels
    haveI := (isIndConstructibleHeart_continuousMapRingObj ℓ E aX).isClosedUnderCokernels
    haveI := (isIndConstructibleHeart_continuousMapRingObj ℓ E aX).isClosedUnderFiniteProducts
    PreservesFiniteLimits (IsIndConstructibleModuleObject
        (condensedRingObj (Profinite.continuousMapRingObj.{u} E) X)).ι ∧
      PreservesFiniteColimits (IsIndConstructibleModuleObject
        (condensedRingObj (Profinite.continuousMapRingObj.{u} E) X)).ι :=
  (isIndConstructibleHeart_continuousMapRingObj ℓ E aX).exact_ι

/-- For the coefficient ring `𝒪_E` of a finite extension `E ⊆ ℚ̄_ℓ` of `ℚ_ℓ` and a separated
finite-type `k`-scheme `X`: the inclusion of `IndCons(X, 𝒪_E)` into the category of sheaves of
`𝒪_E`-modules on `X_proét` is exact. -/
theorem exact_ι_padicIntegersRingObj (E : Type) [Field E]
    [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
    [FiniteDimensional ℚ_[ℓ] E] {X : Scheme.{u}} (aX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType aX] [QuasiCompact aX] [IsSeparated aX] :
    haveI := (isIndConstructibleHeart_padicIntegersRingObj ℓ E aX).isClosedUnderKernels
    haveI := (isIndConstructibleHeart_padicIntegersRingObj ℓ E aX).isClosedUnderCokernels
    haveI := (isIndConstructibleHeart_padicIntegersRingObj ℓ E aX).isClosedUnderFiniteProducts
    PreservesFiniteLimits (IsIndConstructibleModuleObject
        (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E) X)).ι ∧
      PreservesFiniteColimits (IsIndConstructibleModuleObject
        (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E) X)).ι :=
  (isIndConstructibleHeart_padicIntegersRingObj ℓ E aX).exact_ι

/-- For the coefficient ring `ℚ̄_ℓ` and a separated finite-type `k`-scheme `X`: the inclusion of
`IndCons(X, ℚ̄_ℓ)` into the category of sheaves of `ℚ̄_ℓ`-modules on `X_proét` is exact. -/
theorem exact_ι_padicAlgClRingObj {X : Scheme.{u}}
    (aX : X ⟶ Spec (.of k)) [LocallyOfFiniteType aX] [QuasiCompact aX] [IsSeparated aX] :
    haveI := (isIndConstructibleHeart_padicAlgClRingObj ℓ aX).isClosedUnderKernels
    haveI := (isIndConstructibleHeart_padicAlgClRingObj ℓ aX).isClosedUnderCokernels
    haveI := (isIndConstructibleHeart_padicAlgClRingObj ℓ aX).isClosedUnderFiniteProducts
    PreservesFiniteLimits (IsIndConstructibleModuleObject
        (condensedRingObj (Profinite.padicAlgClRingObj.{u} ℓ) X)).ι ∧
      PreservesFiniteColimits (IsIndConstructibleModuleObject
        (condensedRingObj (Profinite.padicAlgClRingObj.{u} ℓ) X)).ι :=
  (isIndConstructibleHeart_padicAlgClRingObj ℓ aX).exact_ι

end CondensedRing

end AlgebraicGeometry.ProEtale
