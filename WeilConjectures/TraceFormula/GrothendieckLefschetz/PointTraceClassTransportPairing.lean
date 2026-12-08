/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag
import WeilConjectures.CategoryTheory.Monoidal.Closed.ExternalHom
import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierUnit
import WeilConjectures.Tactic.ExactByKernel

/-!
# The Künneth–Verdier isomorphism on the point as a transpose

For `K ∈ Dctf(s, Λ)` on the point `s = Spec Ω`, the inverse of the Künneth–Verdier isomorphism
`κ : K ⊠ 𝔻K ≅ RHom(Lp₂^* K, Rp₁^! K)` followed by the pairing
`Lp₂^* K ⊗ (Lp₁^* K ⊗ Lp₂^* 𝔻K) ⟶ Lp₁^* K ⊗ Lp₂^* ω ≅ Rp₁^! K` is the evaluation
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraph_kunnethVerdierIso_inv_pairing`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

-- Some imported files declare private instances (for instance on the additivity of `g_*`) which
-- shadow the standard ones; the statements of this file use the standard instances, as do the
-- definitions of the trace class.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

set_option hygiene false in
/-- The point `s = Spec Ω`. -/
local notation "𝔰" => Spec (CommRingCat.of Ω)

set_option hygiene false in
/-- The first projection `p₁ : s ×_s s ⟶ s`. -/
local notation "p₁𝔰" => pullback.fst (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The second projection `p₂ : s ×_s s ⟶ s`. -/
local notation "p₂𝔰" => pullback.snd (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The Verdier dual `𝔻K` of `K` on the point. -/
local notation "𝔇" K => (verdierDual Λ (𝟙 (Spec (CommRingCat.of Ω)))).obj (op K)

set_option hygiene false in
/-- The object `Lp₂^* K` of `D(s ×_s s)`. -/
local notation "𝔄" => (L((pullback.snd (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj K

set_option hygiene false in
/-- The object `Rp₁^! K` of `D(s ×_s s)`. -/
local notation "𝔅" => (R(pullback.fst (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))))^![Λ]).obj K

set_option hygiene false in
/-- The object `RHom(Lp₂^* K, Rp₁^! K)` of `D(s ×_s s)`. -/
local notation "𝔥" => (RHom(pullback (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))))[ModuleCat.{u + 1} Λ].obj (op 𝔄)).obj 𝔅

set_option hygiene false in
/-- The object `Lp₁^* K ⊗ Lp₂^* 𝔻K` of `D(s ×_s s)`. -/
local notation "𝔓" => (L((pullback.fst (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj K ⊗
    (L((pullback.snd (𝟙 (Spec (CommRingCat.of Ω)))
      (𝟙 (Spec (CommRingCat.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
        ((verdierDual Λ (𝟙 (Spec (CommRingCat.of Ω)))).obj (op K))

/-- The abstract form of `pointGraph_kunnethVerdierIso_inv_pairing`: if `κ` is the composite of
`M ≅ RHom(𝟙, M)`, the external Hom map, `RHom(𝟙 ⊠ N ≅ Q N, 1)` and `RHom(1, a)`, then `κ⁻¹`
followed by the pairing of `CategoryTheory.curry_eq_externalHomMap_comp` is the evaluation.

The internal hom `H`, the tensor product `T`, the dual `D` of `K`, the evaluation `ev` and the
tensor–hom adjunction `adj` are variables, so that the lemma can be instantiated in the spelling
of the derived categories of étale sheaves without definitional unfolding. -/
private lemma whiskerLeft_inv_comp_pairing_heq_counit {C₁ C : Type*} [Category C₁]
    [MonoidalCategory C₁] [MonoidalClosed C₁] [Category C] [MonoidalCategory C]
    [hβ : BraidedCategory C] [MonoidalClosed C] (P Q : C₁ ⥤ C) [P.Monoidal] [Q.LaxMonoidal]
    (H : Cᵒᵖ ⥤ C ⥤ C) (T : C ⥤ C ⥤ C) (hH : H = MonoidalClosed.internalHom)
    (hT : T = curriedTensor C) (K ω D : C₁) (hD : D = (ihom K).obj ω)
    (ev : K ⊗ D ⟶ ω) (hev : HEq ev ((ihom.ev K).app ω)) {B : C}
    (a : P.obj K ⊗ Q.obj ω ⟶ B)
    (κ : P.obj K ⊗ Q.obj D ≅ (H.obj (Opposite.op (Q.obj K))).obj B)
    (adj : T.obj (Q.obj K) ⊣ H.obj (Opposite.op (Q.obj K)))
    (hadj : HEq adj (ihom.adjunction (Q.obj K)))
    (x₁ : P.obj K ⊗ Q.obj D ⟶ P.obj ((ihom (𝟙_ C₁)).obj K) ⊗ Q.obj D)
    (x₂ : P.obj ((ihom (𝟙_ C₁)).obj K) ⊗ Q.obj D ⟶
      (H.obj (Opposite.op (P.obj (𝟙_ C₁) ⊗ Q.obj K))).obj (P.obj K ⊗ Q.obj ω))
    (x₃ : (H.obj (Opposite.op (P.obj (𝟙_ C₁) ⊗ Q.obj K))).obj (P.obj K ⊗ Q.obj ω) ⟶
      (H.obj (Opposite.op (Q.obj K))).obj (P.obj K ⊗ Q.obj ω))
    (x₄ : (H.obj (Opposite.op (Q.obj K))).obj (P.obj K ⊗ Q.obj ω) ⟶
      (H.obj (Opposite.op (Q.obj K))).obj B)
    (hκ : κ.hom = x₁ ≫ x₂ ≫ x₃ ≫ x₄)
    (h₁ : HEq x₁ (P.map (MonoidalClosed.unitNatIso.hom.app K) ▷ Q.obj D))
    (h₂ : HEq x₂ (MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) K K ω))
    (h₃ : HEq x₃ ((H.map (CategoryTheory.unitExternalMap P Q K).op).app (P.obj K ⊗ Q.obj ω)))
    (h₄ : HEq x₄ ((ihom (Q.obj K)).map a)) :
    HEq (Q.obj K ◁ κ.inv ≫ (α_ _ _ _).inv ≫ (β_ (Q.obj K) (P.obj K)).hom ▷ Q.obj D ≫
      (α_ _ _ _).hom ≫ P.obj K ◁ μ Q K D ≫ P.obj K ◁ Q.map ev ≫ a) (adj.counit.app B) := by
  subst hH hT hD
  obtain rfl : ev = (ihom.ev K).app ω := eq_of_heq hev
  obtain rfl : adj = ihom.adjunction (Q.obj K) := eq_of_heq hadj
  obtain rfl : x₁ = P.map (MonoidalClosed.unitNatIso.hom.app K) ▷ _ := eq_of_heq h₁
  obtain rfl : x₂ = MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) K K ω := eq_of_heq h₂
  obtain rfl : x₃ = (MonoidalClosed.pre (CategoryTheory.unitExternalMap P Q K)).app _ :=
    (eq_of_heq h₃).trans rfl
  obtain rfl : x₄ = (ihom (Q.obj K)).map a := eq_of_heq h₄
  have h₂' : MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) K K ω =
      CategoryTheory.externalHomMap P Q (𝟙_ C₁) K K ω := by
    rw [CategoryTheory.externalHomMap, CategoryTheory.externalHomPairing,
      MonoidalClosed.externalIhomMap, tensorHom_comp_tensorHom]
  have hc := CategoryTheory.curry_eq_externalHomMap_comp P Q K K ω a
  rw [← h₂'] at hc
  simp only [Category.assoc] at hc
  have hc' := hc.trans hκ.symm
  rw [MonoidalClosed.curry_eq_iff, MonoidalClosed.uncurry_eq] at hc'
  refine heq_of_eq ((congrArg (fun t ↦ Q.obj K ◁ κ.inv ≫ t) hc').trans ?_)
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

namespace CohomologicalCorrespondence

section Point

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- `externalProductMapIso_derivedHomUnitIso_hom` on the point. -/
private lemma pointExternalProductMapIso_derivedHomUnitIso_heq :
    HEq (externalProductMapIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰)
      ((derivedHomUnitIso Λ 𝔰).app K).symm (Iso.refl (𝔇 K))).hom
    ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).map (MonoidalClosed.unitNatIso.hom.app K) ▷
      (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K)) := by
  exact_by_kernel heq_of_eq (externalProductMapIso_derivedHomUnitIso_hom (𝟙 𝔰) (𝟙 𝔰) K (𝔇 K))

/-- `derivedHom_map_externalProductUnitLeftIso_hom` on the point. -/
private lemma pointDerivedHom_map_externalProductUnitLeftIso_heq :
    HEq ((((RHom(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ]).mapIso
        (externalProductUnitLeftIso Λ (𝟙 𝔰) (𝟙 𝔰) K).symm.op).app
          ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
            (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰)))).hom)
      (((RHom(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ]).map
        (CategoryTheory.unitExternalMap (L((p₁𝔰)^*[ModuleCat.{u + 1} Λ]))
          (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])) K).op).app
          ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
            (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰)))) := by
  exact_by_kernel heq_of_eq (derivedHom_map_externalProductUnitLeftIso_hom (𝟙 𝔰) (𝟙 𝔰) K
    ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
      (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))))

variable [HasInvertibleExponent Λ 𝔰]

/-- `RHom(1, α⁻¹)` is `ihom` applied to `α⁻¹`. -/
private lemma pointDerivedHom_obj_mapIso_heq :
    HEq (((RHom(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ]).obj (op 𝔄)).mapIso
      (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).symm).hom
    ((ihom 𝔄).map (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).inv) := by
  exact_by_kernel HEq.refl (((RHom(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ]).obj
    (op 𝔄)).mapIso (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).symm).hom

/-- The external Hom isomorphism on the point is the external internal-hom map. -/
private lemma pointExternalHomIso_heq (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) 𝔰 K) :
    HEq (externalHomIso Λ (𝟙 𝔰) (𝟙 𝔰) (constructibleFiniteTor_unit Λ (X := 𝔰)) hK hK
      (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) (𝟙 𝔰) (constructibleFiniteTor_unit Λ))).hom
      (MonoidalClosed.externalIhomMap (L((p₁𝔰)^*[ModuleCat.{u + 1} Λ]))
        (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])) (𝟙_ _) K K (dualizingComplex Λ (𝟙 𝔰))) := by
  exact_by_kernel HEq.refl (externalHomIso Λ (𝟙 𝔰) (𝟙 𝔰) (constructibleFiniteTor_unit Λ (X := 𝔰))
    hK hK (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) (𝟙 𝔰)
      (constructibleFiniteTor_unit Λ))).hom

/-- The Künneth–Verdier isomorphism on the point, as the composite of its four factors. -/
private lemma pointKunnethVerdierIso_hom_eq
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) 𝔰 K) :
    (kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).hom =
      (externalProductMapIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰)
        ((derivedHomUnitIso Λ 𝔰).app K).symm (Iso.refl (𝔇 K))).hom ≫
      (externalHomIso Λ (𝟙 𝔰) (𝟙 𝔰) (constructibleFiniteTor_unit Λ (X := 𝔰)) hK hK
        (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) (𝟙 𝔰)
          (constructibleFiniteTor_unit Λ))).hom ≫
      (((RHom(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ]).mapIso
        (externalProductUnitLeftIso Λ (𝟙 𝔰) (𝟙 𝔰) K).symm.op).app
          ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
            (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰)))).hom ≫
      (((RHom(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ]).obj (op 𝔄)).mapIso
        (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).symm).hom := by
  exact_by_kernel Eq.refl (kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).hom

/-- The inverse of the Künneth–Verdier isomorphism followed by the pairing
`Lp₂^* K ⊗ (Lp₁^* K ⊗ Lp₂^* 𝔻K) ⟶ Lp₁^* K ⊗ Lp₂^* ω ≅ Rp₁^! K` is the evaluation of
`RHom(Lp₂^* K, Rp₁^! K)`. -/
lemma pointGraph_kunnethVerdierIso_inv_pairing
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) 𝔰 K) :
    𝔄 ◁ ((kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).inv : 𝔥 ⟶ 𝔓) ≫
      ((α_ ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
            ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K))).inv ≫
          (β_ ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
            ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ▷
              (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K) ≫
          (α_ ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
            ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K))).hom ≫
          (L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ◁
            μ (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])) K (𝔇 K) ≫
          (L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ◁
            (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ (𝟙 𝔰) K) ≫
          (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).inv) =
      ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄).counit.app 𝔅 : 𝔄 ⊗ 𝔥 ⟶ 𝔅) := by
  exact_by_kernel eq_of_heq <| whiskerLeft_inv_comp_pairing_heq_counit
    (hβ := _root_.DerivedCategory.braidedCategory' _)
    (L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])) (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ]))
    (RHom(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ])
    (derivedTensor (ModuleCat.{u + 1} Λ) (pullback (𝟙 𝔰) (𝟙 𝔰))) rfl rfl
    K (dualizingComplex Λ (𝟙 𝔰)) (𝔇 K) (verdierDual_obj_eq (𝟙 𝔰) K)
    (verdierDualEvaluation Λ (𝟙 𝔰) K)
    (verdierDualEvaluation_heq (𝟙 𝔰) K) (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).inv
    (kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK) (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄)
    (derivedTensorHomAdjunction_heq 𝔄)
    (externalProductMapIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) ((derivedHomUnitIso Λ 𝔰).app K).symm
      (Iso.refl (𝔇 K))).hom
    (externalHomIso Λ (𝟙 𝔰) (𝟙 𝔰) (constructibleFiniteTor_unit Λ (X := 𝔰)) hK hK
      (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) (𝟙 𝔰) (constructibleFiniteTor_unit Λ))).hom
    (((RHom(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ]).mapIso
      (externalProductUnitLeftIso Λ (𝟙 𝔰) (𝟙 𝔰) K).symm.op).app
        ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
          (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰)))).hom
    (((RHom(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ]).obj (op 𝔄)).mapIso
      (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).symm).hom
    (pointKunnethVerdierIso_hom_eq hK) pointExternalProductMapIso_derivedHomUnitIso_heq
    (pointExternalHomIso_heq hK)
    pointDerivedHom_map_externalProductUnitLeftIso_heq pointDerivedHom_obj_mapIso_heq

end Point

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
