/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethVerdierPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelHomUncurry
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.SectionTraceComp
public import WeilConjectures.CategoryTheory.Adjunction.PushforwardKernelHead
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekIsoOfIsoUnit
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarCompCoherence
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarIdCoherence
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoAssoc
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassTransportMate
import WeilConjectures.Tactic.TransportExact

/-!
# The kernel map pushed forward to the point: reduction to a scheme-level core

Let `q = a × a : X ×_s X ⟶ s ×_s s`. The pushforward map of internal homs
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.derivedHomPushforwardMap`) is the transpose
of a pushforward pairing (`CategoryTheory.Adjunction.pushforwardPairing`). Uncurrying a section
pushed forward along `q` and followed by this transpose gives the transpose along
`Lq^* ⊣ Rq_*` of the uncurried section, followed by the exceptional pushforward map
(`CategoryTheory.Adjunction.map_unit_comp_map_comp_homEquiv_pushforwardPairing_comp_counit`,
`CategoryTheory.Adjunction.unit_comp_map_comp_homEquiv_pushforwardPairing_eq`).

The remaining comparison of traces of coefficients is stated generically over schemes
(`AlgebraicGeometry.Etale.homEquiv_sectionTrace_comp_exceptionalPushforwardMap`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open Category

/-- **The transpose of a pushed-forward section through the pushforward pairing**: for
`Lq ⊣ Rq`, tensor products `T_S`, `T_P` with a comparison `tc` natural in the second variable,
`β : Lq A ⟶ B`, `B ⊗ - ⊣ R_B`, `A ⊗ - ⊣ R_A` and `ξ : Rq N ⟶ M`, the uncurried form of
`e ⟶ Rq Lq e ⟶ Rq e' --Rq θ--> Rq R_B N ⟶ R_A M` (the last map being the transpose of the
pushforward pairing of `ξ`) is `A ⊗ e ⟶ A ⟶ Rq Lq A ⟶ Rq B ⟶ Rq N ⟶ M`, as soon as the
uncurried form of `θ` is `B ⊗ e' ⟶ B --t--> N` and the unit constraints are compatible. -/
lemma map_unit_comp_map_comp_homEquiv_pushforwardPairing_comp_counit {𝒮 𝒟 : Type*}
    [Category 𝒮] [Category 𝒟] {Lq : 𝒮 ⥤ 𝒟} {Rq : 𝒟 ⥤ 𝒮} (adj : Lq ⊣ Rq)
    (TS : 𝒮 ⥤ 𝒮 ⥤ 𝒮) (TP : 𝒟 ⥤ 𝒟 ⥤ 𝒟)
    (tc : ∀ X Y : 𝒮, Lq.obj ((TS.obj X).obj Y) ⟶ (TP.obj (Lq.obj X)).obj (Lq.obj Y))
    (tc_nat : ∀ (X : 𝒮) {Y Y' : 𝒮} (f : Y ⟶ Y'),
      Lq.map ((TS.obj X).map f) ≫ tc X Y' = tc X Y ≫ (TP.obj _).map (Lq.map f))
    {A : 𝒮} {B : 𝒟} (β : Lq.obj A ⟶ B) {RB : 𝒟 ⥤ 𝒟} (adjB : TP.obj B ⊣ RB) {N : 𝒟} {M : 𝒮}
    (ξ : Rq.obj N ⟶ M) {RA : 𝒮 ⥤ 𝒮} (adjA : TS.obj A ⊣ RA) {eS : 𝒮} {eP : 𝒟}
    (ε : Lq.obj eS ⟶ eP) (θ : eP ⟶ RB.obj N) (ρS : (TS.obj A).obj eS ⟶ A)
    (ρP : (TP.obj B).obj eP ⟶ B) (t : B ⟶ N)
    (hunit : tc A eS ≫ (TP.map β).app _ ≫ (TP.obj B).map ε ≫ ρP = Lq.map ρS ≫ β)
    (hθ : (TP.obj B).map θ ≫ adjB.counit.app N = ρP ≫ t) :
    (TS.obj A).map (adj.unit.app eS ≫ Rq.map (ε ≫ θ) ≫
        adjA.homEquiv _ _ (pushforwardPairing adj TS TP tc β adjB ξ)) ≫ adjA.counit.app M =
      ρS ≫ adj.homEquiv _ _ (β ≫ t) ≫ ξ := by
  have key : Lq.map (adj.unit.app eS ≫ Rq.map (ε ≫ θ)) ≫ adj.counit.app _ = ε ≫ θ := by
    simp
  have e1 {Y : 𝒮} (x : eS ⟶ Y) (P : (TS.obj A).obj Y ⟶ M) :
      (TS.obj A).map (x ≫ adjA.homEquiv _ _ P) ≫ adjA.counit.app M = (TS.obj A).map x ≫ P := by
    simp [homEquiv_unit]
  rw [← assoc, e1, pushforwardPairing, ← assoc, ← homEquiv_naturality_left, ← assoc ρS,
    ← homEquiv_naturality_left]
  congr 2
  rw [reassoc_of% (tc_nat A _), (TP.map β).naturality_assoc, ← Functor.map_comp_assoc, key,
    Functor.map_comp, assoc, hθ, reassoc_of% hunit]


/-- If the uncurried forms of `θ : e' ⟶ R_B N` and `θ' : e ⟶ R_A M` are `t` and `t'` (up to the
unit constraints), and `t'` is the transpose of `β ≫ t` followed by `ξ`, then `θ'` is
`e ⟶ Rq Lq e ⟶ Rq e' --Rq θ--> Rq R_B N ⟶ R_A M`. -/
lemma unit_comp_map_comp_homEquiv_pushforwardPairing_eq {𝒮 𝒟 : Type*}
    [Category 𝒮] [Category 𝒟] {Lq : 𝒮 ⥤ 𝒟} {Rq : 𝒟 ⥤ 𝒮} (adj : Lq ⊣ Rq)
    (TS : 𝒮 ⥤ 𝒮 ⥤ 𝒮) (TP : 𝒟 ⥤ 𝒟 ⥤ 𝒟)
    (tc : ∀ X Y : 𝒮, Lq.obj ((TS.obj X).obj Y) ⟶ (TP.obj (Lq.obj X)).obj (Lq.obj Y))
    (tc_nat : ∀ (X : 𝒮) {Y Y' : 𝒮} (f : Y ⟶ Y'),
      Lq.map ((TS.obj X).map f) ≫ tc X Y' = tc X Y ≫ (TP.obj _).map (Lq.map f))
    {A : 𝒮} {B : 𝒟} (β : Lq.obj A ⟶ B) {RB : 𝒟 ⥤ 𝒟} (adjB : TP.obj B ⊣ RB) {N : 𝒟} {M : 𝒮}
    (ξ : Rq.obj N ⟶ M) {RA : 𝒮 ⥤ 𝒮} (adjA : TS.obj A ⊣ RA) {eS : 𝒮} {eP : 𝒟}
    (ε : Lq.obj eS ⟶ eP) (θ : eP ⟶ RB.obj N) (θ' : eS ⟶ RA.obj M) (ρS : (TS.obj A).obj eS ⟶ A)
    (ρP : (TP.obj B).obj eP ⟶ B) (t : B ⟶ N) (t' : A ⟶ M)
    (hunit : tc A eS ≫ (TP.map β).app _ ≫ (TP.obj B).map ε ≫ ρP = Lq.map ρS ≫ β)
    (hθ : (TP.obj B).map θ ≫ adjB.counit.app N = ρP ≫ t)
    (hθ' : (TS.obj A).map θ' ≫ adjA.counit.app M = ρS ≫ t')
    (h : adj.homEquiv _ _ (β ≫ t) ≫ ξ = t') :
    adj.unit.app eS ≫ Rq.map (ε ≫ θ) ≫
        adjA.homEquiv _ _ (pushforwardPairing adj TS TP tc β adjB ξ) = θ' := by
  apply (adjA.homEquiv _ _).symm.injective
  rw [homEquiv_counit, homEquiv_counit,
    map_unit_comp_map_comp_homEquiv_pushforwardPairing_comp_counit adj TS TP tc tc_nat β adjB ξ
      adjA ε θ ρS ρP t hunit hθ, hθ', h]

end CategoryTheory.Adjunction


universe u
open CategoryTheory Limits MonoidalCategory Opposite
open scoped CategoryTheory.Functor
namespace AlgebraicGeometry.Etale
open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory


attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

section Generic

variable {C P S s X : Scheme.{u}} (c : C ⟶ P) (q : P ⟶ S) (π₁ π₂ : S ⟶ s) (p₁ p₂ : P ⟶ X)
  (a : X ⟶ s) (δ : s ⟶ S) (c₁ c₂ : C ⟶ X) (c₁' c₂' : s ⟶ s)

private lemma pushforward_kernel_geometry (hq₁ : q ≫ π₁ = p₁ ≫ a)
    (hδ₁ : δ ≫ π₁ = 𝟙 s) (hδ₂ : δ ≫ π₂ = 𝟙 s)
    (hcq : ((c ≫ p₂) ≫ a) ≫ δ = c ≫ q) :
    ((c ≫ p₂) ≫ a = (((c ≫ p₂) ≫ a) ≫ δ) ≫ π₂) ∧
    ((c ≫ p₂) ≫ a = c ≫ q ≫ π₂) ∧
    ((c ≫ q) ≫ π₁ = (c ≫ p₁) ≫ a) ∧
    ((((c ≫ p₂) ≫ a) ≫ δ) ≫ π₁ = (c ≫ p₂) ≫ a) := by
  have hb : (c ≫ p₂) ≫ a = (((c ≫ p₂) ≫ a) ≫ δ) ≫ π₂ := by
    rw [Category.assoc ((c ≫ p₂) ≫ a) δ π₂, hδ₂, Category.comp_id]
  have hcqb : (c ≫ p₂) ≫ a = c ≫ q ≫ π₂ := by
    rw [hb, hcq, Category.assoc]
  have h₁₂ : (c ≫ q) ≫ π₁ = (c ≫ p₁) ≫ a := by
    rw [Category.assoc c q π₁, hq₁, ← Category.assoc c p₁ a]
  have hbδ : (((c ≫ p₂) ≫ a) ≫ δ) ≫ π₁ = (c ≫ p₂) ≫ a := by
    rw [Category.assoc ((c ≫ p₂) ≫ a) δ π₁, hδ₁, Category.comp_id]
  exact ⟨hb, hcqb, h₁₂, hbδ⟩

omit [Finite Λ] in
private lemma lowerShriekCongrIso_square (hcq : ((c ≫ p₂) ≫ a) ≫ δ = c ≫ q)
    (h₁₂ : (c ≫ q) ≫ π₁ = (c ≫ p₁) ≫ a)
    (hbδ : (((c ≫ p₂) ≫ a) ≫ δ) ≫ π₁ = (c ≫ p₂) ≫ a)
    (hw : (c ≫ p₁) ≫ a = (c ≫ p₂) ≫ a)
    [HasCompactification ((((c ≫ p₂) ≫ a) ≫ δ) ≫ π₁)]
    [HasCompactification ((c ≫ q) ≫ π₁)]
    [HasCompactification ((c ≫ p₂) ≫ a)]
    [HasCompactification ((c ≫ p₁) ≫ a)]
    (Y : DerivedCategory (Sheaf C.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCongrIso Λ (congrArg (fun f => f ≫ π₁) hcq)).hom.app Y ≫
      (rightDerivedLowerShriekCongrIso Λ h₁₂).hom.app Y =
    (rightDerivedLowerShriekCongrIso Λ hbδ).hom.app Y ≫
      (rightDerivedLowerShriekCongrIso Λ hw.symm).hom.app Y := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, rightDerivedLowerShriekCongrIso_hom_comp_hom,
    rightDerivedLowerShriekCongrIso_hom_comp_hom]

private lemma lowerShriekOperatorMk_expand
    (hw : (c ≫ p₁) ≫ a = (c ≫ p₂) ≫ a)
    [HasCompactification a] [HasCompactification (c ≫ p₁)]
    [HasCompactification ((c ≫ p₁) ≫ a)]
    [IsProper (c ≫ p₂)] [QuasiCompact ((c ≫ p₁) ≫ a)]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (u : (L(((c ≫ p₂))^*[ModuleCat.{u + 1} Λ])).obj K ⟶
      (R(c ≫ p₁)^![Λ]).obj K)
    (T : (R(a)_![ModuleCat.{u + 1} Λ]).obj K ⟶ (R(a)_![ModuleCat.{u + 1} Λ]).obj K)
    (hT : T = lowerShriekOperatorMk (c ≫ p₁) (c ≫ p₂) hw u) :
    T = (correspondencePullback (c ≫ p₁) (c ≫ p₂) hw).app K ≫
      (R((c ≫ p₁) ≫ a)_![ModuleCat.{u + 1} Λ]).map u ≫
      (rightDerivedLowerShriekCompIso Λ (c ≫ p₁) a).hom.app _ ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekAdjunction Λ (c ≫ p₁)).counit.app K) := by
  rw [hT]
  rfl

/-- **The core of the maps-into-`P` step, generically over schemes**: for
`c : C ⟶ P`, `q : P ⟶ S`, `π₁ π₂ : S ⟶ s`, `p₁ p₂ : P ⟶ X`, `a : X ⟶ s`, `δ : s ⟶ S` with the
relations of `X ×_s X`, `s ×_s s` and the support of a correspondence, the transpose along
`Lq^* ⊣ Rq_*` of the base change counit `β` followed by the trace of the coefficient `u` along `c`,
followed by the exceptional pushforward map `ξ`, is the trace along `δ` of the coefficient
`L(𝟙)^* Ra_! K ≅ Ra_! K --T--> Ra_! K ≅ R(𝟙)^! Ra_! K` of the pushforward correspondence,
`T = lowerShriekOperatorMk c₁ c₂ hw u`. This is
`CategoryTheory.Adjunction.pushforward_kernel_core_abstract`, fed with the composition of units
(`AlgebraicGeometry.Etale.unit_comp_inv_app_comp_map_unit_comp_inv_app`) and counits
(`AlgebraicGeometry.Etale.map_map_comp_counit_comp_counit`) and the coherence of the
composition isomorphisms of `L(-)^*` and `R(-)_!`, all transported with `transport_exact`. -/
theorem homEquiv_sectionTrace_comp_exceptionalPushforwardMap (hq₁ : q ≫ π₁ = p₁ ≫ a)
    (hq₂ : q ≫ π₂ = p₂ ≫ a) (hc₁ : c ≫ p₁ = c₁)
    (hc₂ : c ≫ p₂ = c₂) (hw : c₁ ≫ a = c₂ ≫ a) (hδ₁ : δ ≫ π₁ = c₁') (hδ₂ : δ ≫ π₂ = c₂')
    (hc₁' : c₁' = 𝟙 s) (hc₂' : c₂' = 𝟙 s) (hcq : (c₂ ≫ a) ≫ δ = c ≫ q)
    [hc : IsProper c] [hq : IsProper q] [hδ : IsProper δ] [ha : IsProper a] [hc₂p : IsProper c₂]
    [hπp : IsProper π₁] [hp₁p : IsProper p₁] [hπ₁ : HasCompactification π₁]
    [hp₁ : HasCompactification p₁] [hc₁c : HasCompactification c₁]
    [hc₁'c : HasCompactification c₁']
    [hqπ : HasCompactification (q ≫ π₁)] [hqπ' : QuasiCompact (q ≫ π₁)]
    [hpa : HasCompactification (p₁ ≫ a)] [hpa' : QuasiCompact (p₁ ≫ a)]
    [hcp : HasCompactification (c ≫ p₁)] [hcp' : QuasiCompact (c ≫ p₁)]
    [hδπ : HasCompactification (δ ≫ π₁)] [hδπ' : QuasiCompact (δ ≫ π₁)]
    [hca : HasCompactification (c₁ ≫ a)] [hca' : QuasiCompact (c₁ ≫ a)] [ha' : QuasiCompact a]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (u : (L((c₂)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ (R(c₁)^![Λ]).obj K)
    (u' : (L((c₂')^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ⟶
      (R(c₁')^![Λ]).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    (T : (R(a)_![ModuleCat.{u + 1} Λ]).obj K ⟶ (R(a)_![ModuleCat.{u + 1} Λ]).obj K)
    (hT : T = lowerShriekOperatorMk c₁ c₂ hw u)
    (hu' : HEq u' (((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) s).hom.app _ ≫ T) ≫
      (rightDerivedUpperShriekIdIso Λ s).inv.app ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))
    (β : (L((q)^*[ModuleCat.{u + 1} Λ])).obj
        ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) ⟶
      (L((p₂)^*[ModuleCat.{u + 1} Λ])).obj K)
    (hβ : β = (L((q)^*[ModuleCat.{u + 1} Λ])).map ((L((π₂)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app K)) ≫
          tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) q p₂ π₂ a hq₂ K)
    (ξ : (R((q)_*[ModuleCat.{u + 1} Λ])).obj ((R(p₁)^![Λ]).obj K) ⟶
      (R(π₁)^![Λ]).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    (hξ : ξ = (rightDerivedUpperShriekAdjunction Λ π₁).homEquiv _ _
          ((R(π₁)_![ModuleCat.{u + 1} Λ]).map
              ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) q).inv.app
                _) ≫
            (rightDerivedLowerShriekCompIso Λ q π₁).inv.app _ ≫
            (rightDerivedLowerShriekCongrIso Λ hq₁).hom.app _ ≫
            (rightDerivedLowerShriekCompIso Λ p₁ a).hom.app _ ≫
            (R(a)_![ModuleCat.{u + 1} Λ]).map
              ((rightDerivedUpperShriekAdjunction Λ p₁).counit.app K))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q).homEquiv _ _
        (β ≫
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c).unit.app
            ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) c).inv.app
            ((L((c)^*[ModuleCat.{u + 1} Λ])).obj ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
          (R(c)_![ModuleCat.{u + 1} Λ]).map
            (((leftDerivedUpperStarComp _ c p₂).app K).inv ≫
            (eqToIso (by rw [hc₂]) :
              (L((c ≫ p₂)^*[ModuleCat.{u + 1} Λ])).obj K ≅
                (L((c₂)^*[ModuleCat.{u + 1} Λ])).obj K).hom ≫ u ≫
            ((rightDerivedUpperShriekIsoOfEq (Λ := Λ) hc₁.symm).app K).hom ≫
            ((rightDerivedUpperShriekCompIso Λ c p₁).app K).hom) ≫
          (rightDerivedUpperShriekAdjunction Λ c).counit.app ((R(p₁)^![Λ]).obj K)) ≫
        ξ =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) δ).unit.app
          ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) δ).inv.app
          ((L((δ)^*[ModuleCat.{u + 1} Λ])).obj
            ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
        (R(δ)_![ModuleCat.{u + 1} Λ]).map
          (((leftDerivedUpperStarComp _ δ π₂).app ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).inv ≫
          (eqToIso (by rw [hδ₂]) :
            (L((δ ≫ π₂)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≅
              (L((c₂')^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).hom ≫
            u' ≫
          ((rightDerivedUpperShriekIsoOfEq (Λ := Λ) hδ₁.symm).app _).hom ≫
          ((rightDerivedUpperShriekCompIso Λ δ π₁).app _).hom) ≫
        (rightDerivedUpperShriekAdjunction Λ δ).counit.app
          ((R(π₁)^![Λ]).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) := by
  subst hc₁' hc₂' hc₁ hc₂
  obtain rfl := eq_of_heq hu'
  have hTc := map_map_comp_counit_comp_counit (Λ := Λ) c p₁ (c ≫ p₁) rfl K
  have hTδ := map_map_comp_counit_comp_counit (Λ := Λ) δ π₁ (𝟙 s) hδ₁.symm
    ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
  have hid := rightDerivedUpperShriekAdjunction_id_counit_app Λ s
    ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
  rw [← rightDerivedUpperShriekIdIso_eq] at hid
  have hU1 := unit_comp_inv_app_comp_map_unit_comp_inv_app (Λ := Λ) c q _ hcq
  have hU2 := unit_comp_inv_app_comp_map_unit_comp_inv_app (Λ := Λ) ((c ≫ p₂) ≫ a) δ _ rfl
  have hU3 := unit_comp_inv_app_comp_map_unit_comp_inv_app (Λ := Λ) (c ≫ p₂) a _ rfl
  obtain ⟨hb, hcqb, h₁₂, hbδ⟩ :=
    pushforward_kernel_geometry c q π₁ π₂ p₁ p₂ a δ hq₁ hδ₁ hδ₂ hcq
  have h₁ : c ≫ p₁ ≫ a = (c ≫ p₁) ≫ a := (Category.assoc _ _ _).symm
  have A1 := leftDerivedUpperStarComp_hom_app_map_leftDerivedUpperStarComp_inv_app
    (ModuleCat.{u + 1} Λ) c q π₂ (((c ≫ p₂) ≫ a) ≫ δ) (q ≫ π₂) ((c ≫ p₂) ≫ a) hcq rfl hb
    ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
  have A2 := leftDerivedUpperStarComp_assoc'_app (ModuleCat.{u + 1} Λ) c p₂ a (c ≫ p₂) (q ≫ π₂)
    ((c ≫ p₂) ≫ a) rfl hq₂ rfl ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
  have A3 := map_leftDerivedUpperStarComp_inv_app_leftDerivedUpperStarComp_inv_app
    (ModuleCat.{u + 1} Λ) ((c ≫ p₂) ≫ a) δ π₂ (((c ≫ p₂) ≫ a) ≫ δ) (𝟙 s) ((c ≫ p₂) ≫ a) rfl
    hδ₂.symm hb ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
  have A4 := leftDerivedUpperStarComp_id_right_hom_app (ModuleCat.{u + 1} Λ) ((c ≫ p₂) ≫ a)
    ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
  have A5 := leftDerivedUpperStarComp_inv_app_comp_eqToHom δ π₂ (δ ≫ π₂) (𝟙 s) rfl hδ₂.symm
    ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) (by rw [hδ₂])
  have B1 := rightDerivedLowerShriekCompIso_congr_assoc_app Λ c q (a'' := π₁) (a' := p₁ ≫ a)
    (a := (c ≫ p₁) ≫ a) h₁ hq₁ h₁₂
  have B2 := rightDerivedLowerShriekCompIso_congr_assoc_app Λ c p₁ (a'' := a) (a' := p₁ ≫ a)
    (a := (c ≫ p₁) ≫ a) h₁ rfl rfl
  have B3 := rightDerivedLowerShriekCompIso_congr_assoc_app Λ ((c ≫ p₂) ≫ a) δ (a'' := π₁)
    (a' := 𝟙 s) (a := (c ≫ p₂) ≫ a) (Category.comp_id _) hδ₁ hbδ
  have B4 := rightDerivedLowerShriekCompIso_id_right_hom_app Λ ((c ≫ p₂) ≫ a)
  have B5 := map_congrIso_hom_app_comp_compIso_inv_app (Λ := Λ) hcq π₁
  have B6 (Y : DerivedCategory (Sheaf C.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :=
    lowerShriekCongrIso_square c q π₁ p₁ p₂ a δ hcq h₁₂ hbδ hw Y
  have hT' := lowerShriekOperatorMk_expand (Λ := Λ) c p₁ p₂ a hw K u T hT
  transport_exact Adjunction.pushforward_kernel_core_abstract
    (rightDerivedUpperShriekAdjunction Λ π₁) (L((π₂)^*[ModuleCat.{u + 1} Λ]))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) q)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) c)
    (rightDerivedUpperShriekAdjunction Λ c)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) δ)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) δ)
    (rightDerivedUpperShriekAdjunction Λ δ)
    (rightDerivedUpperShriekAdjunction Λ p₁) (L((p₂)^*[ModuleCat.{u + 1} Λ]))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a)
    (rightDerivedUpperShriekAdjunction Λ (c ≫ p₁))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (c ≫ p₂))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (c ≫ p₂))
    (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) s) (rightDerivedUpperShriekAdjunction Λ (𝟙 s))
    (rightDerivedUpperShriekIdIso Λ s) (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) s)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) ((c ≫ p₂) ≫ a))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ((c ≫ p₂) ≫ a))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (((c ≫ p₂) ≫ a) ≫ δ))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
      (((c ≫ p₂) ≫ a) ≫ δ))
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c p₂) (rightDerivedUpperShriekCompIso Λ c p₁)
    (rightDerivedLowerShriekCompIso Λ q π₁) (rightDerivedLowerShriekCongrIso Λ hq₁)
    (rightDerivedLowerShriekCompIso Λ p₁ a) (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) q π₂)
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) p₂ a (q ≫ π₂) hq₂)
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) δ π₂)
    (rightDerivedUpperShriekIsoOfEq (Λ := Λ) hδ₁.symm) (rightDerivedUpperShriekCompIso Λ δ π₁)
    (rightDerivedLowerShriekCompIso Λ (c ≫ p₂) a) (rightDerivedLowerShriekCongrIso Λ hw.symm)
    (rightDerivedLowerShriekCompIso Λ (c ≫ p₁) a) (rightDerivedLowerShriekCompIso Λ c p₁)
    (rightDerivedLowerShriekCongrIso Λ (rfl : c ≫ p₁ = c ≫ p₁))
    (rightDerivedLowerShriekCompIso Λ δ π₁) (rightDerivedLowerShriekCongrIso Λ hδ₁.symm)
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c q _ hcq)
    (rightDerivedLowerShriekCongrIso Λ hcq) (rightDerivedLowerShriekCompIso Λ c q)
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) ((c ≫ p₂) ≫ a) δ)
    (rightDerivedLowerShriekCongrIso Λ (rfl : ((c ≫ p₂) ≫ a) ≫ δ = ((c ≫ p₂) ≫ a) ≫ δ))
    (rightDerivedLowerShriekCompIso Λ ((c ≫ p₂) ≫ a) δ)
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (c ≫ p₂) a)
    (rightDerivedLowerShriekCongrIso Λ (rfl : (c ≫ p₂) ≫ a = (c ≫ p₂) ≫ a))
    K (eqToIso rfl) (rightDerivedUpperShriekIsoOfEq (Λ := Λ) (rfl : c ≫ p₁ = c ≫ p₁))
    (eqToIso (by rw [hδ₂]) : (L((δ ≫ π₂)^*[ModuleCat.{u + 1} Λ])).obj
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≅
      (L((𝟙 s)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    u T (correspondencePullback (c ≫ p₁) (c ≫ p₂) hw) β ξ
    hξ (by rw [hβ, tensorBaseChangeCounitApp]) hT' (by rw [correspondencePullback])
    (eqToIso_refl _) rfl (by transport_exact hTc) (by transport_exact hTδ) (by transport_exact hid)
    (fun M ↦ by transport_exact hU1 M) (fun M ↦ by transport_exact hU2 M)
    (fun M ↦ by transport_exact hU3 M)
    (by transport_exact Adjunction.pushforward_kernel_gamma_abstract
          (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) s)
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c q _ hcq)
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) q π₂)
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) p₂ a (q ≫ π₂) hq₂)
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c p₂)
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) ((c ≫ p₂) ≫ a) δ)
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) δ π₂)
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (c ≫ p₂) a)
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (((c ≫ p₂) ≫ a) ≫ δ) π₂ _ hb)
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c (q ≫ π₂) _ hcqb)
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) δ π₂ (𝟙 s) hδ₂.symm)
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) ((c ≫ p₂) ≫ a) (𝟙 s) _
            (Category.comp_id _).symm)
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
          (eqToIso (by rw [hδ₂]) : (L((δ ≫ π₂)^*[ModuleCat.{u + 1} Λ])).obj
              ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≅
            (L((𝟙 s)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          (by transport_exact A1) (by transport_exact A2) (by transport_exact A3)
          (by transport_exact A4) (by transport_exact A5))
    (fun Y ↦ by
      transport_exact Adjunction.pushforward_kernel_psi_abstract
          (rightDerivedLowerShriekCongrIso Λ hcq) (rightDerivedLowerShriekCompIso Λ c q)
          (rightDerivedLowerShriekCompIso Λ q π₁) (rightDerivedLowerShriekCongrIso Λ hq₁)
          (rightDerivedLowerShriekCompIso Λ p₁ a) (rightDerivedLowerShriekCompIso Λ c p₁)
          (rightDerivedLowerShriekCongrIso Λ (rfl : c ≫ p₁ = c ≫ p₁))
          (rightDerivedLowerShriekCongrIso Λ (rfl : ((c ≫ p₂) ≫ a) ≫ δ = ((c ≫ p₂) ≫ a) ≫ δ))
          (rightDerivedLowerShriekCompIso Λ ((c ≫ p₂) ≫ a) δ)
          (rightDerivedLowerShriekCongrIso Λ (rfl : (c ≫ p₂) ≫ a = (c ≫ p₂) ≫ a))
          (rightDerivedLowerShriekCompIso Λ δ π₁) (rightDerivedLowerShriekCongrIso Λ hδ₁.symm)
          (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) s)
          (rightDerivedLowerShriekCongrIso Λ hw.symm) (rightDerivedLowerShriekCompIso Λ (c ≫ p₁) a)
          (rightDerivedLowerShriekCompIso Λ (c ≫ q) π₁) (rightDerivedLowerShriekCongrIso Λ h₁₂)
          (rightDerivedLowerShriekCongrIso Λ h₁) (rightDerivedLowerShriekCompIso Λ c (p₁ ≫ a))
          (rightDerivedLowerShriekCongrIso Λ (rfl : (c ≫ p₁) ≫ a = (c ≫ p₁) ≫ a))
          (rightDerivedLowerShriekCongrIso Λ (rfl : p₁ ≫ a = p₁ ≫ a))
          (rightDerivedLowerShriekCompIso Λ (((c ≫ p₂) ≫ a) ≫ δ) π₁)
          (rightDerivedLowerShriekCongrIso Λ hbδ)
          (rightDerivedLowerShriekCongrIso Λ (Category.comp_id ((c ≫ p₂) ≫ a)))
          (rightDerivedLowerShriekCompIso Λ ((c ≫ p₂) ≫ a) (𝟙 s))
          (rightDerivedLowerShriekCongrIso Λ hδ₁)
          (rightDerivedLowerShriekCongrIso Λ (congrArg (fun f => f ≫ π₁) hcq))
          rfl rfl rfl rfl rfl (rightDerivedLowerShriekCongrIso_symm hδ₁)
          (fun Y ↦ by transport_exact B1 Y) (fun Y ↦ by transport_exact B2 Y)
          (fun Y ↦ by transport_exact B3 Y) (fun Y ↦ by transport_exact B4 Y)
          (fun Y ↦ by transport_exact B5 Y) B6 Y)

end Generic

namespace CohomologicalCorrespondence
variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

set_option hygiene false in
local notation "𝔰" => Spec (CommRingCat.of Ω)
set_option hygiene false in
local notation "π₁" => pullback.fst (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))
set_option hygiene false in
local notation "π₂" => pullback.snd (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))
set_option hygiene false in
local notation "𝔮" => prodMapStructure a
set_option hygiene false in
local notation "K'" => (R(a)_![ModuleCat.{u + 1} Λ]).obj K
set_option hygiene false in
local notation "𝔄'" => (L((π₂)^*[ModuleCat.{u + 1} Λ])).obj K'
set_option hygiene false in
local notation "𝔄" => (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K

omit [Finite Λ] [IsProper a] in
/-- The tensor comparison of `L(a × a)^*` is natural in the second variable. -/
lemma map_whiskerLeft_comp_leftDerivedUpperStarTensorIso_hom
    (M : DerivedCategory (Sheaf (pullback (𝟙 𝔰) (𝟙 𝔰)).smallEtaleTopology
      (ModuleCat.{u + 1} Λ)))
    {Y Y' : DerivedCategory (Sheaf (pullback (𝟙 𝔰) (𝟙 𝔰)).smallEtaleTopology
      (ModuleCat.{u + 1} Λ))} (f : Y ⟶ Y') :
    (L((𝔮)^*[ModuleCat.{u + 1} Λ])).map
        (((-⊗ᴸ-(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ]).obj M).map f) ≫
        (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) 𝔮 M Y').hom =
      (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) 𝔮 M Y).hom ≫
        ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
          ((L((𝔮)^*[ModuleCat.{u + 1} Λ])).map f) :=
  ((leftDerivedUpperStarTensorComparison _ 𝔮).app M).naturality f

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- In a monoidal category, a right unit constraint `tc ≫ X ◁ ε ≫ ρ_X = r` gives the same
constraint after a morphism `β : X ⟶ B`. -/
lemma comp_whiskerRight_comp_whiskerLeft_comp_rightUnitor {C : Type*} [Category C]
    [MonoidalCategory C] {Z X B e : C} (tc : Z ⟶ X ⊗ e) (β : X ⟶ B) (ε : e ⟶ 𝟙_ C) (r : Z ⟶ X)
    (h : tc ≫ X ◁ ε ≫ (ρ_ X).hom = r) :
    tc ≫ β ▷ e ≫ B ◁ ε ≫ (ρ_ B).hom = r ≫ β := by
  rw [← h, ← whisker_exchange_assoc]
  simp

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The unit constraint of `L(a × a)^*` read through `β`. -/
lemma tensorIso_hom_comp_whiskerRight_comp_whiskerLeft_comp_rightUnitor_q :
    (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) 𝔮 𝔄' (𝟙_ _)).hom ≫
        ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map (sndBaseChangeCounit a K)).app _ ≫
        ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj 𝔄).map
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) 𝔮).hom ≫ (ρ_ 𝔄).hom =
      (L((𝔮)^*[ModuleCat.{u + 1} Λ])).map (ρ_ 𝔄').hom ≫ sndBaseChangeCounit a K := by
  transport_exact comp_whiskerRight_comp_whiskerLeft_comp_rightUnitor
    (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) 𝔮 𝔄' (𝟙_ _)).hom (sndBaseChangeCounit a K)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) 𝔮).hom _
    (leftDerivedUpperStarTensorComparison_rightUnitor_hom (ModuleCat.{u + 1} Λ) 𝔮 𝔄')

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
