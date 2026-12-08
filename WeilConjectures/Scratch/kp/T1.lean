module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairing

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

example : IsProper (pullback.snd a a) := inferInstance
example : IsProper (pullback.fst a a) := inferInstance

theorem pairingTranspose_kernelPoint (c : CohomologicalCorrespondence Λ a K) [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    pairingTranspose ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ)
        (prodMapStructure a)).hom ≫ c.kernelPoint hK) =
      (pairingIdent a K).hom ≫ (L((a)^*[ModuleCat.{u + 1} Λ])).map c.lowerShriekOperator ≫
        (L((a)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app K) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app K := by
  rw [pairingTranspose, kernelPoint, verdierDualityIso, derivedHomRightDerivedUpperShriekExternalProductIso, lowerShriekOperator, mate]
  trace_state
  sorry
