/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleClosedPushforward
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralUpperStarCompletion

/-!
# Inverse image, tensor product, extension by zero and closed direct image for `𝒪_E`

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ` and `X` a separated `k`-scheme of finite type. The
bounded constructible complexes `Dᵇc(-, 𝒪_E)` are preserved by inverse image, by the
(uncompleted) derived tensor product, by extension by zero along open immersions and by direct
image along closed immersions; and on `Dᵇc` the ordinary inverse image agrees with the completed
inverse image. Bounded constructibility is moreover local for an open–closed decomposition.

## Main results

* `AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj.boundedConstructible_stable`
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

/-- **Inverse image and tensor product for `𝒪_E`.** For a separated `k`-scheme `X` of finite
type, the bounded constructible complexes of `𝒪_E`-sheaves satisfy:
1. the inverse image `Lg^*` along any `g : W ⟶ X` maps `Dᵇc(X, 𝒪_E)` into `Dᵇc(W, 𝒪_E)`;
2. `Dᵇc(X, 𝒪_E)` contains `𝒪_{E,X}` and is stable under the uncompleted derived tensor product;
3. the extension by zero `j_!` along an open immersion `j : U ⟶ X` maps `Dᵇc(U, 𝒪_E)` into
   `Dᵇc(X, 𝒪_E)`;
4. the direct image `Ri_*` along a closed immersion `i : Z ⟶ X` maps `Dᵇc(Z, 𝒪_E)` into
   `Dᵇc(X, 𝒪_E)`;
5. for `g : W ⟶ X` with `W` noetherian and `K ∈ Dᵇc(X, 𝒪_E)`, the ordinary inverse image
   `Lg^* K` agrees with the completed inverse image `R lim_n (Lg^* K ⊗ᴸ 𝒪_E/ℓⁿ)`;
6. for a quasi-compact open immersion `j : U ⟶ X` and a closed immersion `i : Z ⟶ X` onto the
   complement, `K` lies in `Dᵇc(X, 𝒪_E)` as soon as `Lj^* K ∈ Dᵇc(U, 𝒪_E)` and
   `Li^* K ∈ Dᵇc(Z, 𝒪_E)`. -/
theorem boundedConstructible_stable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] :
    (∀ {W : Scheme.{u}} (g : W ⟶ X.left)
      (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left))),
      boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left) K →
        boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) W)
          ((L((g)^*⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj K)) ∧
    (boundedConstructible
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left)).IsMonoidal ∧
    (∀ {U : Over (Spec (.of k))} [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
      [IsSeparated U.hom] (j : U ⟶ X) [IsOpenImmersion j.left]
      (K : Dᵇc(U.left)⟦Profinite.padicIntegersRingObj ℓ E⟧),
      boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left)
        ((D((j.left)_!open⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj K.obj)) ∧
    (∀ {Z : Scheme.{u}} (i : Z ⟶ X.left) [IsClosedImmersion i]
      (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Z))),
      boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Z) B →
        boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left)
          ((R((i)_*⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj B)) ∧
    (∀ {W : Scheme.{u}} [IsNoetherian W] (g : W ⟶ X.left)
      (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left))),
      boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left) K →
        IsHomotopyLimit
          (reductionTowerCone E
            ((L((g)^*⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj K))) ∧
    (∀ {U Z : Scheme.{u}} (j : U ⟶ X.left) (i : Z ⟶ X.left) [IsOpenImmersion j]
      [IsClosedImmersion i] [QuasiCompact j], Set.range i.base = (Set.range j.base)ᶜ →
      ∀ (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left))),
      boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) U)
          ((L((j)^*⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj K) →
        boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Z)
          ((L((i)^*⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj K) →
        boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X.left) K) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  refine ⟨fun g K hK ↦ boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ g K hK,
    isMonoidal_boundedConstructible ℓ E X,
    fun j _ K ↦ boundedConstructible_openImmersionLowerShriek_obj _ ℓ j K,
    fun i _ B hB ↦ boundedConstructible_rightDerivedLowerStar_of_isClosedImmersion _ i hB,
    fun g K hK ↦ (isHomotopyLimit_reductionTowerCone_leftDerivedUpperStar g hK).2,
    fun j i _ _ _ hij K ↦ boundedConstructible_of_openClosed _ j i hij K⟩

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
