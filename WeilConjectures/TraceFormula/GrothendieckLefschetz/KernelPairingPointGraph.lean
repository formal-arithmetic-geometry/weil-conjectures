/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairingPointGraphAssembly
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairingPointGraphKernel
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairingPointGraphEvaluation
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairingPointGraphBridge

/-!
# The kernel point of a graph on the point, read through the Künneth–Verdier pairing
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

theorem pairingTranspose_kernelPoint_pointGraph
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    (hL : constructibleFiniteTor (ModuleCat.{u + 1} Λ) (Spec (.of Ω))
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    (ψ : (L((𝟙 (Spec (.of Ω)))^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ⟶
      (R(a)_![ModuleCat.{u + 1} Λ]).obj K) :
    pairingTranspose hK ((L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).map
        ((graphOfLeftDerived (a := 𝟙 (Spec (.of Ω))) (𝟙 _) (Category.comp_id _) ψ).kernelPoint
          hL) ≫
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a)).homEquiv
          _ _).symm (kunnethPushforwardMap a K)) =
      (pairingIdent a K).hom ≫
        (L((a)^*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) _).inv.app _ ≫ ψ) ≫
        (L((a)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app K) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app K := by
  rw [pairingTranspose_eq, map_kernelPoint_pointGraph_comp_homEquiv_symm]
  refine (homEquiv_symm_pairing_kernel_eq (hsP := ?hsP) (hsS := ?hsS)
    (F := R(pullback.fst a a)_![ModuleCat.{u + 1} Λ])
    (F₁ := L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ]))
    (F₂ := L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ]))
    (G := L((a)^*[ModuleCat.{u + 1} Λ])) (H := R(a)_![ModuleCat.{u + 1} Λ])
    (hF₁ := ?hF₁) (hG := ?hG)
    (π := projectionIsoApp Λ (pullback.fst a a)) (hπl := ?hπl) (hπr := ?hπr) (hπa := ?hπa)
    (hπu := ?hπu) (πa := projectionIsoApp Λ a)
    (bc := rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a a).flip)
    (hbc := ?hbc)
    (sq := fun B ↦ (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ)
        (IsPullback.of_hasPullback a a).flip.toCommSq).app B) (hT3 := ?hT3)
    (ε₀ := (rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _))
    (R := R(pullback.fst a a)^![Λ]) (adj := rightDerivedUpperShriekAdjunction Λ (pullback.fst a a))
    (FstInv := fun M ↦ (rightDerivedUpperShriekPullbackFstIso Λ a a M).inv) (hR4 := ?hR4)
    _ _ _ _ (verdierDualEvaluation Λ a K)).trans ?_
  case hsP => exact fun X Y ↦ (_root_.DerivedCategory.symmetricCategory _).symmetry X Y
  case hsS => exact fun X Y ↦ (_root_.DerivedCategory.symmetricCategory _).symmetry X Y
  all_goals sorry

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
