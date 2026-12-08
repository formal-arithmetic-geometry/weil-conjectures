/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethVerdierPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.VerdierDualEvaluation

/-!
# The Künneth–Verdier pairings and proper pushforward to the point
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable (a K) in
/-- **The Künneth–Verdier pairings and proper pushforward to the point**: the Künneth–Verdier
pairing `Lp₂^* K ⊗ (K ⊠ 𝔻_X K) ⟶ Rp₁^! K` of `X`, read through the transpose
`L(a × a)^* (Ra_! K ⊠ 𝔻_s Ra_! K) ⟶ K ⊠ 𝔻_X K` of the Künneth map to the point and the base
change counit `L(a × a)^* Lπ₂^* Ra_! K ⟶ Lp₂^* K`, transposed along
`L(a × a)^* ⊣ R(a × a)_*` and followed by the exceptional pushforward map
`R(a × a)_* Rp₁^! K ⟶ Rπ₁^! Ra_! K`, is the Künneth–Verdier pairing of the point for `Ra_! K`. -/
theorem homEquiv_kunnethVerdierPairing_comp_exceptionalPushforwardMap' :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a)).homEquiv _ _
        (((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) (prodMapStructure a)).app
            _).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).map
            (sndBaseChangeCounit a K)).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).obj _).map
            (((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
              (prodMapStructure a)).homEquiv _ _).symm (kunnethPushforwardMap a K)) ≫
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
            (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K) ≫
          (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv) ≫
        exceptionalPushforwardMap a K =
      (α_ ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
        ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
        ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
          ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
            (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))).inv ≫
        (β_ ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))).hom ▷
          (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
              (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
        (α_ ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
              (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))).hom ≫
        (L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
          μ (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ]))
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
            ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
        (L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
          (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).map
            (verdierDualEvaluation Λ (𝟙 (Spec (.of Ω))) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) ≫
        (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).inv := by
  sorry

variable (a K) in
/-- **The Künneth–Verdier isomorphism and proper pushforward to the point**: the Künneth map to
the point, followed by `R(a × a)_*` of the Künneth–Verdier isomorphism
`K ⊠ 𝔻_X K ≅ RHom(Lp₂^* K, Rp₁^! K)` of `X` and the pushforward map of internal homs, is the
Künneth–Verdier isomorphism of the point for `Ra_! K`. -/
theorem kunnethPushforwardMap_comp_derivedHomPushforwardMap'
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    kunnethPushforwardMap a K ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map (kunnethVerdierIso Λ a a hK hK).hom ≫
        derivedHomPushforwardMap a K =
      (kunnethVerdierIso Λ (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))
        (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK)
        (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK)).hom := by
  rw [derivedHomPushforwardMap]
  exact Adjunction.comp_map_comp_homEquiv_pushforwardPairing _ _ _ _
    (fun X _ _ f ↦ leftDerivedUpperStarTensorIso_hom_naturality_right _ X f) _ _ _ _ _ _ _ _ _
    (whiskerLeft_kunnethVerdierIso_hom_comp_counit a a hK hK)
    (whiskerLeft_kunnethVerdierIso_hom_comp_counit _ _ _ _)
    (homEquiv_kunnethVerdierPairing_comp_exceptionalPushforwardMap' a K)

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
