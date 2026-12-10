/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Units of composite adjunctions read through identifications of adjoints

Let `U ⊣ L` and `S ⊣ R` be adjunctions with an identification `I : S ≅ L` (the shape of
`Lf^* ⊣ Rf_*`, `Rf_! ⊣ Rf^!` and `Rf_! ≅ Rf_*` for a proper morphism `f`). The composite
`M ⟶ L U M ≅ S U M` of the unit and `I⁻¹` behaves like the unit of an adjunction `U ⊣ S`:

* it is compatible with composition, for composition isomorphisms `U_{fg} ≅ U_g ⋙ U_f`,
  `L_f ⋙ L_g ≅ L_{fg}` (conjugate to each other) and `S_{fg} ≅ S_f ⋙ S_g` (compatible with the
  identifications) (`CategoryTheory.Adjunction.unit_comp_inv_app_comp_map_unit_comp_inv_app`);
* it satisfies a triangle identity with the counit of `U ⊣ L`
  (`CategoryTheory.Adjunction.unit_comp_inv_app_comp_map_map_hom_app_comp_counit`).

The counit of a composite adjunction `S_f ⋙ S_g ⊣ R_g ⋙ R_f` read through the comparison of
right adjoints `R_{fg} ≅ R_g ⋙ R_f` is the counit of `S_{fg} ⊣ R_{fg}`
(`CategoryTheory.Adjunction.map_map_rightAdjointUniq_hom_app_comp_counit`). The same holds for
the counit of `S ⋙ T ⊣ H ⋙ R` read through an isomorphism of left adjoints
(`CategoryTheory.Adjunction.map_map_rightAdjointUniq_hom_app_comp_map_counit_comp_counit`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open Category

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]

/-- **Composition of transported units**: for adjunctions `U_f ⊣ L_f`, `U_g ⊣ L_g`,
`U_F ⊣ L_F` with identifications `I_f : S_f ≅ L_f`, `I_g : S_g ≅ L_g`, `I_F : S_F ≅ L_F`,
composition isomorphisms `c_U : U_F ≅ U_g ⋙ U_f`, `c_L : L_f ⋙ L_g ≅ L_F` (conjugate to `c_U`)
and `c_S : S_F ≅ S_f ⋙ S_g` (compatible with the identifications), the composite
`M ⟶ S_g U_g M ⟶ S_g S_f U_f U_g M` of the transported units is the transported unit of `F`
followed by `c_U` and `c_S`. -/
lemma unit_comp_inv_app_comp_map_unit_comp_inv_app {fU : C₂ ⥤ C₁} {fL : C₁ ⥤ C₂}
    (af : fU ⊣ fL) {fS : C₁ ⥤ C₂} (If : fS ≅ fL) {gU : C₃ ⥤ C₂} {gL : C₂ ⥤ C₃} (ag : gU ⊣ gL)
    {gS : C₂ ⥤ C₃} (Ig : gS ≅ gL) {FU : C₃ ⥤ C₁} {FL : C₁ ⥤ C₃} (aF : FU ⊣ FL)
    {FS : C₁ ⥤ C₃} (IF : FS ≅ FL) (cU : FU ≅ gU ⋙ fU) (cL : fL ⋙ gL ≅ FL)
    (hcL : cL.inv = conjugateEquiv aF (ag.comp af) cU.inv) (cS : FS ≅ fS ⋙ gS)
    (hI : ∀ K, cS.hom.app K ≫ Ig.hom.app (fS.obj K) ≫ gL.map (If.hom.app K) =
      IF.hom.app K ≫ cL.inv.app K) (M : C₃) :
    ag.unit.app M ≫ Ig.inv.app _ ≫ gS.map (af.unit.app (gU.obj M) ≫ If.inv.app _) =
      aF.unit.app M ≫ IF.inv.app _ ≫ FS.map (cU.hom.app M) ≫ cS.hom.app _ := by
  have h₁ := unit_conjugateEquiv aF (ag.comp af) cU.inv M
  rw [← hcL, comp_unit_app] at h₁
  have h₂ : IF.inv.app (fU.obj (gU.obj M)) ≫ cS.hom.app _ =
      cL.inv.app _ ≫ gL.map (If.inv.app _) ≫ Ig.inv.app _ := by
    rw [← cancel_epi (IF.hom.app _), Iso.hom_inv_id_app_assoc, ← reassoc_of% (hI _)]
    simp
  have h₃ := IF.inv.naturality (cU.hom.app M)
  have h₄ := cL.inv.naturality (cU.hom.app M)
  simp only [Functor.comp_map] at h₄
  rw [← Ig.inv.naturality, Functor.map_comp, assoc, ← reassoc_of% h₃]
  erw [h₂, reassoc_of% h₄]
  rw [reassoc_of% h₁]
  congr 2
  rw [← gL.map_comp_assoc, ← fL.map_comp, Iso.inv_hom_id_app]
  simp

/-- **Triangle identity for a transported unit**: for `U ⊣ L` and `I : S ≅ L`,
`S N ⟶ L U S N ≅ S U S N ≅ S U L N ⟶ S N` is the identity. -/
lemma unit_comp_inv_app_comp_map_map_hom_app_comp_counit {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂}
    (a : U ⊣ L) {S : C₁ ⥤ C₂} (I : S ≅ L) (N : C₁) :
    a.unit.app (S.obj N) ≫ I.inv.app _ ≫ S.map (U.map (I.hom.app N) ≫ a.counit.app N) =
      𝟙 _ := by
  have h₁ := I.inv.naturality (U.map (I.hom.app N) ≫ a.counit.app N)
  have h₂ := a.unit.naturality (I.hom.app N)
  simp only [Functor.id_map, Functor.comp_map] at h₂
  rw [← h₁, L.map_comp, assoc, ← reassoc_of% h₂]
  erw [right_triangle_components_assoc, Iso.hom_inv_id_app]
  rfl

/-- **The counit of a composite through the comparison of right adjoints**: for adjunctions
`S_f ⊣ R_f`, `S_g ⊣ R_g`, `S_F ⊣ R_F` and `c : S_F ≅ S_f ⋙ S_g`, the counit of the composite
adjunction read through the comparison `R_F ≅ R_g ⋙ R_f` is `c⁻¹` followed by the counit of
`S_F ⊣ R_F`. -/
lemma map_map_rightAdjointUniq_hom_app_comp_counit {fS : C₁ ⥤ C₂} {fR : C₂ ⥤ C₁}
    (bf : fS ⊣ fR) {gS : C₂ ⥤ C₃} {gR : C₃ ⥤ C₂} (bg : gS ⊣ gR) {FS : C₁ ⥤ C₃}
    {FR : C₃ ⥤ C₁} (bF : FS ⊣ FR) (cS : FS ≅ fS ⋙ gS) (N : C₃) :
    gS.map (fS.map (((bF.ofNatIsoLeft cS).rightAdjointUniq (bf.comp bg)).hom.app N) ≫
        bf.counit.app (gR.obj N)) ≫ bg.counit.app N =
      cS.inv.app (FR.obj N) ≫ bF.counit.app N := by
  have h := rightAdjointUniq_hom_app_counit (bF.ofNatIsoLeft cS) (bf.comp bg) N
  rw [comp_counit_app, ofNatIsoLeft_counit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.comp_map] at h
  rw [Functor.map_comp, assoc]
  exact h

/-- **The counit of a composite through an isomorphism of left adjoints**: for adjunctions
`S ⊣ R`, `T_M ⊣ H_M`, `T_{LM} ⊣ H_{LM}` and isomorphisms `b₁ : T_M ≅ T_M'`,
`P : S ⋙ T_M' ≅ T_{LM}' ⋙ S`, `b₂ : T_{LM} ≅ T_{LM}'`, the counit of `S ⋙ T_M ⊣ H_M ⋙ R` read
through the comparison with the right adjoint of `T_{LM} ⋙ S` is `b₁`, `P` and `b₂⁻¹` followed by
the counits of `T_{LM} ⊣ H_{LM}` and `S ⊣ R`. -/
lemma map_map_rightAdjointUniq_hom_app_comp_map_counit_comp_counit {C D : Type*} [Category C]
    [Category D] {S : D ⥤ C} {R : C ⥤ D} (adjS : S ⊣ R) {TM TM' : C ⥤ C} {HM : C ⥤ C}
    (adjM : TM ⊣ HM) {TLM TLM' HLM : D ⥤ D} (adjLM : TLM ⊣ HLM) (b1 : TM ≅ TM')
    (P : S ⋙ TM' ≅ TLM' ⋙ S) (b2 : TLM ≅ TLM') (N : C) :
    TM.map (S.map ((Adjunction.rightAdjointUniq ((adjLM.comp adjS).ofNatIsoLeft
        (Functor.isoWhiskerLeft S b1 ≪≫ P ≪≫ Functor.isoWhiskerRight b2.symm S).symm)
        (adjS.comp adjM)).hom.app N)) ≫ TM.map (adjS.counit.app _) ≫ adjM.counit.app N =
      b1.hom.app _ ≫ P.hom.app _ ≫ S.map (b2.inv.app _) ≫ S.map (adjLM.counit.app _) ≫
        adjS.counit.app N := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit ((adjLM.comp adjS).ofNatIsoLeft
    (Functor.isoWhiskerLeft S b1 ≪≫ P ≪≫ Functor.isoWhiskerRight b2.symm S).symm)
    (adjS.comp adjM) N
  simpa [Adjunction.comp_counit_app, Adjunction.ofNatIsoLeft] using h

end CategoryTheory.Adjunction
