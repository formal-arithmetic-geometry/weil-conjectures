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

theorem pairingTranspose_kernelPoint (c : CohomologicalCorrespondence Λ a K) [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    pairingTranspose ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ)
        (prodMapStructure a)).hom ≫ c.kernelPoint hK) =
      (pairingIdent a K).hom ≫ (L((a)^*[ModuleCat.{u + 1} Λ])).map c.lowerShriekOperator ≫
        (L((a)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app K) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app K := by
  sorry

theorem pairingTranspose_kernelPoint_pointGraph
    (hL : constructibleFiniteTor (ModuleCat.{u + 1} Λ) (Spec (.of Ω))
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    (ψ : (L((𝟙 (Spec (.of Ω)))^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ⟶
      (R(a)_![ModuleCat.{u + 1} Λ]).obj K) :
    pairingTranspose ((L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).map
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
  sorry

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale

namespace AlgebraicGeometry.Etale.CohomologicalCorrespondence

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
variable [HasInvertibleExponent Λ (Spec (.of Ω))]

lemma pairingTranspose_injective (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {f g : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))}
    (h : pairingTranspose f = pairingTranspose g) : f = g := by
  sorry

open CategoryTheory in
example (c : CohomologicalCorrespondence Λ a K) [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a)).unit.app _ ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (prodMapStructure a)).hom ≫
            c.kernelPoint hK) =
      c.pushforwardToPoint.kernelPoint
          (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK) ≫
        kunnethPushforwardMap a K := by
  rw [← Adjunction.homEquiv_unit, ← Equiv.apply_symm_apply
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a)).homEquiv _ _)
    (kunnethPushforwardMap a K), ← Adjunction.homEquiv_naturality_left]
  congr 1
  refine pairingTranspose_injective hK ?_
  rw [pairingTranspose_kernelPoint, pairingTranspose_kernelPoint_pointGraph, Iso.inv_hom_id_app_assoc]

end AlgebraicGeometry.Etale.CohomologicalCorrespondence
