/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforwardTransportAux

/-!
# The evaluation part of the test map of the kernel pushforward

For a proper `f : T ⟶ X` over `s = Spec Ω`, `M ∈ D(T, Λ)` and `K = Rf_* M`, the pairing of the
kernel `1 ⊠ χ_f : K ⊠ Rf_* 𝔻_T M ⟶ K ⊠ 𝔻_X K` is the pairing part of the kernel pushforward
followed by the trace `τ_f`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPairing_verdierDualPushforwardMap`),
and the pairing part of the kernel pushforward followed by the Künneth map `Π_f` is the projection
formula of `q = f × f` followed by `Rq_!` of the transported pairing of `M`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPushforwardEvaluation_comp_prodMapKunnethMap`).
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

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The pairing of `1 ⊠ χ_f` is the pairing part of the kernel pushforward followed by the
trace `τ_f`. -/
theorem kernelPairing_verdierDualPushforwardMap :
    kernelPairing a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
        (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualPushforwardMap hf M))) =
      kernelPushforwardEvaluation (a := a) M ≫
        (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf) := by
  sorry

/-- **The evaluation part**: the pairing part of the kernel pushforward followed by the Künneth
map `Π_f` is the projection formula of `q = f × f` followed by `Rq_!` of the transported pairing
of `M`. -/
theorem kernelPushforwardEvaluation_comp_prodMapKunnethMap :
    kernelPushforwardEvaluation (a := a) M ≫ prodMapKunnethMap hf M (dualizingComplex Λ aT) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
          (prodMap a aT hf)).inv.app _ =
      ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map
          (prodMapKunnethMap hf M ((verdierDual Λ aT).obj (op M)))).app _ ≫
        ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
            (prodMap a aT hf)).inv.app _)).app _ ≫
        (projectionIsoApp Λ (prodMap a aT hf) _ _).hom ≫
        (R(prodMap a aT hf)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ]).obj _).map
              (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf)
                (pullback.snd aT aT) (pullback.snd a a) f (by simp) M) ≫
            kernelPairing aT M (𝟙 _)) := by
  sorry

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
