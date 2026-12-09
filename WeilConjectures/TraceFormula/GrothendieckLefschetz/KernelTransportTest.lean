/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforward

/-!
# The test map of the kernel pushforward

Let `f : T ⟶ X` be a proper morphism of separated `Ω`-schemes of finite type, `q = f × f` and
`M ∈ D(T, Λ)`. For `y : W ⟶ M ⊠ 𝔻_T M`, the test map of `ρ_f ∘ Rq_* y` is the transport along `f`
of the test map of `y`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTest_map_comp_kernelPushforward`).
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

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  [HasCompactification (pullback.fst aT aT ≫ f)] [QuasiCompact (pullback.fst aT aT ≫ f)]
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- **The test map of the kernel pushforward**: for `y : W ⟶ M ⊠ 𝔻_T M`, the test map of
`ρ_f ∘ Rq_* y` is the transport along `f` of the test map of `y`. -/
theorem kernelTest_map_comp_kernelPushforward
    {W : DerivedCategory (Sheaf (pullback aT aT).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (y : W ⟶ externalProduct (ModuleCat.{u + 1} Λ) aT aT M ((verdierDual Λ aT).obj (op M))) :
    kernelTest a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
        ((R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map y ≫ kernelPushforward hf M) =
      kernelTransport hf M (kernelTest aT M y) := by
  sorry

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
