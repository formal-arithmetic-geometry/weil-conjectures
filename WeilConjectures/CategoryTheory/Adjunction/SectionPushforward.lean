/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SectionIntegral

/-!
# Pushforwards of sections along adjunctions and composition of traces

For adjunctions `U ⊣ L`, `S ⊣ R` with an identification `I : S ≅ L` (the shape of `Lf^* ⊣ Rf_*`,
`Rf_! ⊣ Rf^!` and `Rf_! ≅ Rf_*` for a proper morphism `f`), this file shows that

* the pushforward of a section of the form `κ ≫ R t ≫ d` is the integral of `κ` followed by `t`
  (`CategoryTheory.Adjunction.sectionPushforward_comp_map_comp`), and the integral of `α ≫ R f`
  is the integral of `α` followed by `f` (`CategoryTheory.Adjunction.sectionIntegral_comp_map`);
* traces `L ω₁ ≅ S ω₁ ≅ S R ω₂ ⟶ ω₂` compose along composites of such adjunctions
  (`CategoryTheory.Adjunction.map_trace_comp_trace`).
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {C₁ C₂ : Type*} [Category C₁] [Category C₂]

/-- The pushforward of a section of the form `κ ≫ R t ≫ d` is the integral of `κ` followed by
`t`. -/
lemma sectionPushforward_comp_map_comp {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂} (a : U ⊣ L)
    {S : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (b : S ⊣ R) (I : S ≅ L) {e₂ : C₂} {e₁ : C₁}
    (ε : U.obj e₂ ≅ e₁) {ω₂ Q : C₂} {ω₁ : C₁} (d : R.obj ω₂ ≅ ω₁) (κ : e₁ ⟶ R.obj Q)
    (t : Q ⟶ ω₂) :
    sectionPushforward a b I ε d (κ ≫ R.map t ≫ d.hom) = sectionIntegral a b I ε κ ≫ t := by
  have hI := I.inv.naturality κ
  have hc := b.counit.naturality t
  simp only [Functor.comp_map, Functor.id_map] at hc
  have h₁ : L.map d.hom ≫ I.inv.app ω₁ ≫ S.map d.inv = I.inv.app (R.obj ω₂) := by
    rw [I.inv.naturality_assoc, ← S.map_comp, Iso.hom_inv_id, S.map_id, Category.comp_id]
  have h₂ : L.map (R.map t) ≫ I.inv.app (R.obj ω₂) ≫ b.counit.app ω₂ =
      I.inv.app (R.obj Q) ≫ b.counit.app Q ≫ t := by
    rw [I.inv.naturality_assoc, hc]
  simp only [sectionPushforward, sectionIntegral, homEquiv_counit, Functor.map_comp,
    Category.assoc, reassoc_of% h₁, h₂, reassoc_of% hI]

/-- The integral of a section followed by the image under `R` of a morphism `f` is the integral
of the section followed by `f`. -/
lemma sectionIntegral_comp_map {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂} (a : U ⊣ L) {S : C₁ ⥤ C₂}
    {R : C₂ ⥤ C₁} (b : S ⊣ R) (I : S ≅ L) {e₂ : C₂} {e₁ : C₁} (ε : U.obj e₂ ≅ e₁) {ω ω' : C₂}
    (α : e₁ ⟶ R.obj ω) (f : ω ⟶ ω') :
    sectionIntegral a b I ε (α ≫ R.map f) = sectionIntegral a b I ε α ≫ f := by
  simp only [sectionIntegral, Category.assoc, homEquiv_naturality_right_symm]

/-- **Composition of traces**: for identifications `I : S ≅ L` of left adjoints with right
adjoints `L`, compatible with the composition isomorphisms, and isomorphisms `d` of the dualizing
objects compatible with the counits, the trace of `f` followed by the trace of `g` is the trace of
the composite. -/
lemma map_trace_comp_trace {C₃ : Type*} [Category C₃] {fL : C₁ ⥤ C₂} {fS : C₁ ⥤ C₂}
    {fR : C₂ ⥤ C₁} (bf : fS ⊣ fR) (If : fS ≅ fL) {gL : C₂ ⥤ C₃} {gS : C₂ ⥤ C₃}
    {gR : C₃ ⥤ C₂} (bg : gS ⊣ gR) (Ig : gS ≅ gL) {FL : C₁ ⥤ C₃} {FS : C₁ ⥤ C₃}
    {FR : C₃ ⥤ C₁} (bF : FS ⊣ FR) (IF : FS ≅ FL) (cS : fL ⋙ gL ≅ FL) (cL : FS ≅ fS ⋙ gS)
    (hI : ∀ K, cL.hom.app K ≫ Ig.hom.app (fS.obj K) ≫ gL.map (If.hom.app K) =
      IF.hom.app K ≫ cS.inv.app K)
    {ω₁ : C₁} {ω₂ : C₂} {ω₃ : C₃} (df : fR.obj ω₂ ≅ ω₁) (dg : gR.obj ω₃ ≅ ω₂)
    (dF : FR.obj ω₃ ≅ ω₁)
    (hd : cL.hom.app ω₁ ≫ gS.map (fS.map df.inv ≫ bf.counit.app ω₂) ≫ gS.map dg.inv ≫
      bg.counit.app ω₃ = FS.map dF.inv ≫ bF.counit.app ω₃) :
    gL.map (If.inv.app ω₁ ≫ fS.map df.inv ≫ bf.counit.app ω₂) ≫ Ig.inv.app ω₂ ≫
        gS.map dg.inv ≫ bg.counit.app ω₃ =
      cS.hom.app ω₁ ≫ IF.inv.app ω₁ ≫ FS.map dF.inv ≫ bF.counit.app ω₃ := by
  have hI' : gL.map (If.inv.app ω₁) ≫ Ig.inv.app (fS.obj ω₁) =
      cS.hom.app ω₁ ≫ IF.inv.app ω₁ ≫ cL.hom.app ω₁ := by
    rw [← cancel_epi (cS.inv.app ω₁), Iso.inv_hom_id_app_assoc, ← cancel_epi (IF.hom.app ω₁),
      Iso.hom_inv_id_app_assoc, ← reassoc_of% (hI ω₁), ← gL.map_comp_assoc, Iso.hom_inv_id_app,
      Functor.map_id, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]
  have hn := Ig.inv.naturality (fS.map df.inv ≫ bf.counit.app ω₂)
  rw [Functor.map_comp, Category.assoc, reassoc_of% hn, reassoc_of% hI', ← hd]

end CategoryTheory.Adjunction
