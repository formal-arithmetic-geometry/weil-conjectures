/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassTransportSteps
import WeilConjectures.Mathlib.CategoryTheory.Category.Basic
import WeilConjectures.CategoryTheory.Monoidal.Closed.CurryInternalHom
import WeilConjectures.Tactic.ExactByKernel
import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierUnit

/-!
# The mate of the coefficient on the point through the external duality isomorphism

For the graph correspondence `(𝟙, 𝟙)` on the point `s = Spec Ω` with coefficient `ψ`, the mate
of the coefficient followed by the external duality isomorphism and `Rδ^! ≅ Lδ^*` is the
transpose of the coefficient read through `Lδ^* Lp₂^* ≅ L(𝟙)^*` and `R(𝟙)^! ≅ Rδ^! Rp₁^!`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraphDiagonalCoeff`), followed by
`RHom(Lδ^* Lp₂^* K, Rδ^! Rp₁^! K) ≅ Rδ^! RHom(Lp₂^* K, Rp₁^! K)`, the inverse of the
Künneth–Verdier isomorphism and `Rδ^! ≅ Lδ^*`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraph_mate_comp_verdierDualityIso_hom`).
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
/-- The diagonal `δ : s ⟶ s ×_s s` of the point. -/
local notation "δ𝔰" => pullback.diagonal (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The derived pullback `Lδ^*` along the diagonal of the point, with source `D(s ×_s s)`. -/
local notation "𝔏δ" => L(upperStar (Y := pullback (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω)))) (ModuleCat.{u + 1} Λ)
    (pullback.diagonal (𝟙 (Spec (CommRingCat.of Ω)))))

set_option hygiene false in
/-- The first projection `p₁ : s ×_s s ⟶ s`. -/
local notation "p₁𝔰" => pullback.fst (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The second projection `p₂ : s ×_s s ⟶ s`. -/
local notation "p₂𝔰" => pullback.snd (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The external product `K ⊠ 𝔻K` on `s ×_s s`. -/
local notation "𝔈" K => externalProduct (ModuleCat.{u + 1} Λ) (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))) K ((verdierDual Λ (𝟙 (Spec (CommRingCat.of Ω)))).obj (op K))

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

/-- The composition isomorphism `L(g₁₂)^* ≅ L(g₂)^* ⋙ L(g₁)^*` does not depend on the choice of
the composite `g₁₂`, up to `eqToHom`. -/
lemma leftDerivedUpperStarComp_inv_app_comp_eqToHom {Λ : Type (u + 1)} [CommRing Λ]
    {T S R : Scheme.{u}} (g₁ : T ⟶ S) (g₂ : S ⟶ R) (g₁₂ g₁₂' : T ⟶ R) (h : g₁₂ = g₁ ≫ g₂)
    (h' : g₁₂' = g₁ ≫ g₂)
    (M : _root_.DerivedCategory (Sheaf R.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (e : (L((g₁₂)^*[ModuleCat.{u + 1} Λ])).obj M = (L((g₁₂')^*[ModuleCat.{u + 1} Λ])).obj M) :
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g₁ g₂ g₁₂ h).app M).inv ≫ eqToHom e =
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g₁ g₂ g₁₂' h').inv.app M := by
  obtain rfl := h.trans h'.symm
  rw [eqToHom_refl, Category.comp_id, Iso.app_inv]

namespace CohomologicalCorrespondence

section Point

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- The coefficient of the graph correspondence `(𝟙, 𝟙)` on the point, read through the
identifications entering its external duality isomorphism, is
`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraphDiagonalCoeff`. -/
private lemma pointGraph_coeff_transport_eq_pointGraphDiagonalCoeff
    (ψ : L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    ((leftDerivedUpperStarComp _ (pointGraph ψ).support p₂𝔰).app K).inv ≫
      (eqToIso (by rw [pullback.lift_snd]) :
        (L(((pointGraph ψ).support ≫ p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ≅
          (L(((pointGraph ψ).c₂)^*[ModuleCat.{u + 1} Λ])).obj K).hom ≫ (pointGraph ψ).coeff ≫
      ((rightDerivedUpperShriekIsoOfEq (Λ := Λ)
        (pullback.lift_fst (pointGraph ψ).c₁ (pointGraph ψ).c₂ (pointGraph ψ).w).symm).app K).hom ≫
      ((rightDerivedUpperShriekCompIso Λ (pointGraph ψ).support p₁𝔰).app K).hom =
      pointGraphDiagonalCoeff ψ := by
  rw [eqToIso.hom, ← Category.assoc, leftDerivedUpperStarComp_inv_app_comp_eqToHom _ _ _
    (pointGraph ψ).c₂ _ (pullback.lift_snd _ _ _).symm]
  exact_by_kernel (Eq.refl (pointGraphDiagonalCoeff ψ))

/-- `CategoryTheory.MonoidalClosed.curry'_comp_internalHom_mapIso` for functors `T`, `H` equal to
the tensor product and the internal hom, a morphism `m` equal to the transpose `curry' f` and an
adjunction `adj` equal to `ihom.adjunction A₂`, so that it can be instantiated in the spelling of
the derived categories of étale sheaves. -/
private lemma curry'_comp_mapIso_aux {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]
    [MonoidalClosed 𝒞] (T : 𝒞 ⥤ 𝒞 ⥤ 𝒞) (hT : T = curriedTensor 𝒞) (H : 𝒞ᵒᵖ ⥤ 𝒞 ⥤ 𝒞)
    (hH : H = MonoidalClosed.internalHom) {A₀ A₁ A₂ B₀ B₁ B₂ Z : 𝒞} (f : A₀ ⟶ B₀)
    (m : 𝟙_ 𝒞 ⟶ (H.obj (op A₀)).obj B₀) (hm : HEq m (MonoidalClosed.curry' f)) (e₁ : A₁ ≅ A₀)
    (e₂ : B₀ ≅ B₁) (e₃ : A₁ ≅ A₂) (e₄ : B₁ ≅ B₂) (t : (H.obj (op A₂)).obj B₂ ⟶ Z) (k : A₂ ⟶ B₂)
    (hk : e₃.inv ≫ e₁.hom ≫ f ≫ e₂.hom ≫ e₄.hom = k) (adj : T.obj A₂ ⊣ H.obj (op A₂))
    (hadj : HEq adj (ihom.adjunction A₂)) (w : (T.obj A₂).obj (𝟙_ 𝒞) ⟶ B₂)
    (hw : HEq w ((ρ_ A₂).hom ≫ k)) :
    m ≫ ((H.mapIso e₁.op).app B₀).hom ≫ ((H.obj (op A₁)).mapIso e₂).hom ≫
      ((H.mapIso e₃.symm.op).app B₁).hom ≫ ((H.obj (op A₂)).mapIso e₄).hom ≫ t =
    adj.homEquiv _ _ w ≫ t := by
  subst hT hH
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hadj
  obtain rfl := eq_of_heq hw
  exact MonoidalClosed.curry'_comp_internalHom_mapIso f e₁ e₂ e₃ e₄ t k hk

variable [HasInvertibleExponent Λ 𝔰]

/-- The mate of the coefficient of the graph correspondence `(𝟙, 𝟙)` on the point followed by the
external duality isomorphism and `Rδ^! ≅ Lδ^*` is the transpose of
`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraphDiagonalCoeff` followed by
`RHom(Lδ^* Lp₂^* K, Rδ^! Rp₁^! K) ≅ Rδ^! RHom(Lp₂^* K, Rp₁^! K)`, the inverse of the
Künneth–Verdier isomorphism and `Rδ^! ≅ Lδ^*`. -/
lemma pointGraph_mate_comp_verdierDualityIso_hom
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) 𝔰 K)
    (ψ : L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (((pointGraph ψ).mate ≫ ((pointGraph ψ).verdierDualityIso hK).hom) ≫
        (pointDiagonalUpperShriekIso Λ Ω).hom.app (𝔈 K) : 𝟙_ _ ⟶ (𝔏δ).obj 𝔓) =
      (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) ((𝔏δ).obj 𝔄)).homEquiv _ _
          ((ρ_ _).hom ≫ pointGraphDiagonalCoeff ψ) ≫
        (rightDerivedUpperShriekDerivedHomIso Λ δ𝔰 𝔄 𝔅).inv ≫
        (R(δ𝔰)^![Λ]).map (kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).inv ≫
        ((pointDiagonalUpperShriekIso Λ Ω).hom.app (𝔈 K) : _ ⟶ (𝔏δ).obj 𝔓) := by
  rw [verdierDualityIso, derivedHomRightDerivedUpperShriekExternalProductIso]
  simp only [Iso.trans_hom, Category.assoc]
  refine Eq.trans (curry'_comp_mapIso_aux -⊗ᴸ-(𝔰)[ModuleCat.{u + 1} Λ] (by rfl)
    RHom(𝔰)[ModuleCat.{u + 1} Λ] (by rfl) (pointGraph ψ).coeff _ HEq.rfl
    (eqToIso (by rw [pullback.lift_snd]) :
        (L(((pointGraph ψ).support ≫ p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ≅
          (L(((pointGraph ψ).c₂)^*[ModuleCat.{u + 1} Λ])).obj K)
    ((rightDerivedUpperShriekIsoOfEq (Λ := Λ)
      (pullback.lift_fst (pointGraph ψ).c₁ (pointGraph ψ).c₂ (pointGraph ψ).w).symm).app K)
    ((leftDerivedUpperStarComp _ (pointGraph ψ).support p₂𝔰).app K)
    ((rightDerivedUpperShriekCompIso Λ (pointGraph ψ).support p₁𝔰).app K)
    ((rightDerivedUpperShriekDerivedHomIso Λ (pointGraph ψ).support 𝔄 𝔅).symm.hom ≫
      ((R((pointGraph ψ).support)^![Λ]).mapIso
        (kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).symm).hom ≫
      (pointDiagonalUpperShriekIso Λ Ω).hom.app (𝔈 K))
    (pointGraphDiagonalCoeff ψ) (pointGraph_coeff_transport_eq_pointGraphDiagonalCoeff ψ)
    (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) ((𝔏δ).obj 𝔄))
    (derivedTensorHomAdjunction_heq _) _ HEq.rfl) ?_
  refine comp_congr rfl (comp_congr ?_ (comp_congr ?_ rfl))
  · exact_by_kernel Iso.symm_hom (rightDerivedUpperShriekDerivedHomIso Λ δ𝔰 𝔄 𝔅)
  · exact_by_kernel Functor.mapIso_hom (R(δ𝔰)^![Λ]) (kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).symm

end Point

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
