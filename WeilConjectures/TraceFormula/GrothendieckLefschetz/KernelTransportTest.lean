/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforwardPairing
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforward
import WeilConjectures.Tactic.TransportExact

/-!
# The test map of the kernel pushforward

Let `f : T ⟶ X` be a proper morphism of separated `Ω`-schemes of finite type, `q = f × f` and
`M ∈ D(T, Λ)`. For `y : W ⟶ M ⊠ 𝔻_T M`, the test map of `ρ_f ∘ Rq_* y` is the transport along `f`
of the test map of `y`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTest_map_comp_kernelPushforward`).

## Implementation details

The statement is deduced from `CategoryTheory.Functor.map_pairing_comp_eq_transport`, with the
pairing of `1 ⊠ χ_f` (`CohomologicalCorrespondence.kernelPairing_verdierDualPushforwardMap`),
the exceptional Künneth isomorphism and the trace
(`CohomologicalCorrespondence.map_trace_comp_kunnethAdjoint`) and the evaluation part
(`CohomologicalCorrespondence.kernelPushforwardEvaluation_comp_prodMapKunnethMap`). Its
hypotheses are left as goals, so that the kernel checks each of them separately.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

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
  have h := Functor.map_pairing_comp_eq_transport (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ])
    (R(prodMap a aT hf)_![ModuleCat.{u + 1} Λ]) (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ]))
    (R(pullback.fst aT aT)_![ModuleCat.{u + 1} Λ]) (R(f)_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekSquareIso Λ (prodMap_fst hf)).hom
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (prodMap a aT hf))
    (-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ])
    ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd aT aT)
      (pullback.snd a a) f (prodMap_snd hf) M)
    (fun W ↦ (projectionIsoApp Λ (prodMap a aT hf) W _).hom)
    ?hPF y
    (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) (prodMap a aT hf)).app _).app _)
    ?hpm
    (prodMapKunnethMap hf M ((verdierDual Λ aT).obj (op M)))
    (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualPushforwardMap hf M)))
    (kernelPairing a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) ?hkP
    (kernelPushforwardEvaluation M)
    ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf))
    ?hB
    (kunnethAdjoint a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    (prodMapKunnethMap hf M (dualizingComplex Λ aT))
    (kunnethAdjoint aT aT M)
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M)
    (kernelPairing aT M) ?hkPT ?hC ?hD
  case hPF => exact fun z ↦ projectionIsoApp_hom_naturality_left Λ (prodMap a aT hf) z _
  case hpm =>
    transport_exact
      (projectionIsoApp_hom_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_app
        (prodMap a aT hf)
        (externalProduct (ModuleCat.{u + 1} Λ) aT aT M ((verdierDual Λ aT).obj (op M)))
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)))
  case hkP => exact fun z x ↦ kernelPairing_comp z x
  case hB => exact kernelPairing_verdierDualPushforwardMap hf M
  case hkPT => exact fun z x ↦ kernelPairing_comp z x
  case hC => exact map_trace_comp_kunnethAdjoint hf M
  case hD => exact kernelPushforwardEvaluation_comp_prodMapKunnethMap hf M
  rw [kernelTest_eq_kernelPairing, kernelTest_eq_kernelPairing]
  unfold kernelTransport kernelPushforward
  transport_exact h

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
