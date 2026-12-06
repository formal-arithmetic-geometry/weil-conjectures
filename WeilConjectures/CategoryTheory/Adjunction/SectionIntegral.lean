/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import WeilConjectures.CategoryTheory.Adjunction.ClopenIdempotent
public import WeilConjectures.CategoryTheory.Adjunction.ConjugateCounit

/-!
# Integrals and pushforwards of sections along adjunctions

Let `U ⊣ L` and `S ⊣ R` be adjunctions between categories `C₁` and `C₂` together with an
identification `I : S ≅ L`, the abstract shape of `Lf^* ⊣ Rf_*`, `Rf_! ⊣ Rf^!` and
`Rf_! ≅ Rf_*` for a proper morphism `f` in a six-functor formalism. This file defines

* the *integral* `e₂ ⟶ U-L e₂ ≅ L e₁ ≅ S e₁ --α^♭--> ω` of a section `α : e₁ ⟶ R ω`, for an
  identification `U e₂ ≅ e₁` (`CategoryTheory.Adjunction.sectionIntegral`);
* the *pushforward* `e₂ ⟶ L U e₂ ≅ L e₁ --β--> L ω₁ ≅ S ω₁ ≅ S R ω₂ ⟶ ω₂` of a section
  `β : e₁ ⟶ ω₁`, for identifications `U e₂ ≅ e₁` and `R ω₂ ≅ ω₁`
  (`CategoryTheory.Adjunction.sectionPushforward`);

and proves that the integral of a pushforward is the integral along the composite
(`CategoryTheory.Adjunction.sectionIntegral_sectionPushforward`), the abstract form of the
invariance of integrals of Borel–Moore sections under proper pushforward.

-/

@[expose] public section

namespace CategoryTheory.Adjunction

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]

/-- The adjoint `S X ⟶ Y` of `α : X ⟶ R Y` for `S ⊣ R`, preceded by an identification `L ≅ S`,
is `L α` followed by the identification and the counit. -/
lemma inv_app_comp_homEquiv_symm {S L : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (b : S ⊣ R) (I : S ≅ L)
    {X : C₁} {Y : C₂} (α : X ⟶ R.obj Y) :
    I.inv.app X ≫ (b.homEquiv X Y).symm α = L.map α ≫ I.inv.app (R.obj Y) ≫ b.counit.app Y := by
  rw [homEquiv_counit, ← I.inv.naturality_assoc]

/-- The comparison of right adjoints of `F' ⊣ G` (transported along `e : F ≅ F'`) and `F' ⊣ G'`
is the conjugate of `e⁻¹`. -/
lemma rightAdjointUniq_ofNatIsoLeft {F F' : C₁ ⥤ C₂} {G G' : C₂ ⥤ C₁} (adj : F ⊣ G)
    (e : F ≅ F') (adj₂ : F' ⊣ G') :
    (adj.ofNatIsoLeft e).rightAdjointUniq adj₂ = conjugateIsoEquiv adj adj₂ e.symm := by
  ext x
  apply (adj₂.homEquiv _ _).symm.injective
  simp only [homEquiv_counit, rightAdjointUniq_hom_app_counit, conjugateIsoEquiv_apply_hom,
    conjugateEquiv_counit, Iso.symm_hom, ofNatIsoLeft_counit, NatTrans.comp_app,
    Functor.whiskerLeft_app]

/-- The *integral* `e₂ ⟶ L U e₂ ≅ L e₁ ≅ S e₁ --α^♭--> ω` of a section `α : e₁ ⟶ R ω`: the unit
of `U ⊣ L`, the identification `ε : U e₂ ≅ e₁`, the identification `I : S ≅ L` and the adjoint of
`α` for `S ⊣ R`. -/
def sectionIntegral {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂} (a : U ⊣ L) {S : C₁ ⥤ C₂} {R : C₂ ⥤ C₁}
    (b : S ⊣ R) (I : S ≅ L) {e₂ : C₂} {e₁ : C₁} (ε : U.obj e₂ ≅ e₁) {ω : C₂}
    (α : e₁ ⟶ R.obj ω) : e₂ ⟶ ω :=
  a.unit.app e₂ ≫ L.map ε.hom ≫ I.inv.app e₁ ≫ (b.homEquiv e₁ ω).symm α

/-- The *pushforward* `e₂ ⟶ L U e₂ ≅ L e₁ --β--> L ω₁ ≅ S ω₁ ≅ S R ω₂ ⟶ ω₂` of a section
`β : e₁ ⟶ ω₁`: the unit of `U ⊣ L`, the identification `ε : U e₂ ≅ e₁`, the identification
`I : S ≅ L`, the identification `d : R ω₂ ≅ ω₁` and the counit of `S ⊣ R`. -/
def sectionPushforward {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂} (a : U ⊣ L) {S : C₁ ⥤ C₂} {R : C₂ ⥤ C₁}
    (b : S ⊣ R) (I : S ≅ L) {e₂ : C₂} {e₁ : C₁} (ε : U.obj e₂ ≅ e₁) {ω₂ : C₂} {ω₁ : C₁}
    (d : R.obj ω₂ ≅ ω₁) (β : e₁ ⟶ ω₁) : e₂ ⟶ ω₂ :=
  a.unit.app e₂ ≫ L.map (ε.hom ≫ β) ≫ I.inv.app ω₁ ≫ S.map d.inv ≫ b.counit.app ω₂

/-- The *restriction* `e₁ ≅ U e₂ ≅ R e₂ --R α--> R ω₂ ≅ ω₁` of `α : e₂ ⟶ ω₂` along an
identification `φ : U ≅ R`, for identifications `ε : U e₂ ≅ e₁` and `d : R ω₂ ≅ ω₁`. -/
def sectionRestrict {U R : C₂ ⥤ C₁} (φ : U ≅ R) {e₂ : C₂} {e₁ : C₁} (ε : U.obj e₂ ≅ e₁)
    {ω₂ : C₂} {ω₁ : C₁} (d : R.obj ω₂ ≅ ω₁) (α : e₂ ⟶ ω₂) : e₁ ⟶ ω₁ :=
  ε.inv ≫ φ.hom.app e₂ ≫ R.map α ≫ d.hom

/-- **The integral of a pushforward**: let `f^* ⊣ f_*`, `f_! ⊣ f^!` (and the same for `g` and
`F = f ≫ g`) be adjunctions with identifications `f_! ≅ f_*`. If the composition isomorphisms of
`f^*`, `f_*` and `f_!` are compatible with each other, with the identifications `f_! ≅ f_*` and
with the identifications `ε` of the units, and `d : f^! g^! ω ≅ F^! ω` is the conjugate of the
composition isomorphism of `f_!`, then the integral along `g` of the pushforward along `f` of
`β` is the integral of `β` along `F`. -/
theorem sectionIntegral_sectionPushforward {fU : C₂ ⥤ C₁} {fL : C₁ ⥤ C₂} (af : fU ⊣ fL)
    {fS : C₁ ⥤ C₂} {fR : C₂ ⥤ C₁} (bf : fS ⊣ fR) (If : fS ≅ fL)
    {gU : C₃ ⥤ C₂} {gL : C₂ ⥤ C₃} (ag : gU ⊣ gL) {gS : C₂ ⥤ C₃} {gR : C₃ ⥤ C₂} (bg : gS ⊣ gR)
    (Ig : gS ≅ gL)
    {FU : C₃ ⥤ C₁} {FL : C₁ ⥤ C₃} (aF : FU ⊣ FL) {FS : C₁ ⥤ C₃} {FR : C₃ ⥤ C₁} (bF : FS ⊣ FR)
    (IF : FS ≅ FL)
    (cU : FU ≅ gU ⋙ fU) (cS : fL ⋙ gL ≅ FL)
    (hcS : cS.inv = conjugateEquiv aF (ag.comp af) cU.inv)
    (cL : FS ≅ fS ⋙ gS)
    (hI : ∀ K, cL.hom.app K ≫ Ig.hom.app (fS.obj K) ≫ gL.map (If.hom.app K) =
      IF.hom.app K ≫ cS.inv.app K)
    {e₁ : C₁} {e₂ : C₂} {e₃ : C₃} (εf : fU.obj e₂ ≅ e₁) (εg : gU.obj e₃ ≅ e₂)
    (εF : FU.obj e₃ ≅ e₁) (hε : cU.hom.app e₃ ≫ fU.map εg.hom ≫ εf.hom = εF.hom)
    {ω : C₃} (d : fR.obj (gR.obj ω) ≅ FR.obj ω)
    (hd : d.inv = (conjugateIsoEquiv bF (bf.comp bg) cL.symm).hom.app ω)
    (β : e₁ ⟶ FR.obj ω) :
    sectionIntegral ag bg Ig εg (sectionPushforward af bf If εf d β) =
      sectionIntegral aF bF IF εF β := by
  have hd' := lowerShriekComp_dualizingComplexComp_counit_aux bf bg bF cL d (Iso.refl _)
    (Iso.refl _) (by simpa using hd)
  have key := pushforward_comp_aux af bf If ag bg Ig aF bF IF cU cS hcS cL hI εf.symm εg.symm
    εF.symm (by simpa using hε) d (Iso.refl _) (Iso.refl _) hd' β
  rw [sectionIntegral, sectionIntegral, inv_app_comp_homEquiv_symm, inv_app_comp_homEquiv_symm]
  simp only [Iso.symm_inv, Iso.refl_inv, Functor.map_id, Category.id_comp, sectionPushforward,
    Functor.map_comp, Category.assoc] at key ⊢
  exact key

/-- The pushforward of a restriction: for an identification `φ : U ≅ R` conjugate to
`P : S ≅ O` along `O ⊣ U` and `S ⊣ R`, the pushforward of the restriction of `α : e₂ ⟶ ω₂` is
`α` followed by the section `clopenSection` and the counit of `S ⊣ R`. -/
theorem sectionPushforward_sectionRestrict {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂} (a : U ⊣ L)
    {O : C₁ ⥤ C₂} (ao : O ⊣ U) {S : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (b : S ⊣ R) (P : S ≅ O) (I : S ≅ L)
    (φ : U ≅ R) (hφ : φ.hom = conjugateEquiv ao b P.hom) {e₂ : C₂} {e₁ : C₁}
    (ε : U.obj e₂ ≅ e₁) {ω₂ : C₂} {ω₁ : C₁} (d : R.obj ω₂ ≅ ω₁) (α : e₂ ⟶ ω₂) :
    sectionPushforward a b I ε d (sectionRestrict φ ε d α) =
      α ≫ clopenSection a ao b P I ω₂ ≫ b.counit.app ω₂ := by
  have hφα := φ.hom.naturality α
  have hη := a.unit.naturality α
  have hI := I.inv.naturality d.hom
  simp only [Functor.comp_map, Functor.id_map] at hη hI
  simp only [sectionPushforward, sectionRestrict, clopenSection, ← hφ, Iso.hom_inv_id_assoc,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% hI, ← S.map_comp_assoc, Iso.hom_inv_id, Functor.map_id, Category.id_comp,
    ← L.map_comp_assoc, ← hφα, L.map_comp_assoc, reassoc_of% hη]

/-- The section `clopenSection` followed by the counit is natural. -/
lemma clopenSection_comp_counit_naturality {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂} (a : U ⊣ L)
    {O : C₁ ⥤ C₂} (ao : O ⊣ U) {S : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (b : S ⊣ R) (P : S ≅ O) (I : S ≅ L)
    {K K' : C₂} (f : K ⟶ K') :
    f ≫ clopenSection a ao b P I K' ≫ b.counit.app K' =
      (clopenSection a ao b P I K ≫ b.counit.app K) ≫ f := by
  have h₁ := a.unit.naturality f
  have h₂ := (conjugateEquiv ao b P.hom).naturality f
  have h₃ := I.inv.naturality (R.map f)
  have h₄ := b.counit.naturality f
  simp only [Functor.comp_map, Functor.id_map] at h₁ h₂ h₃ h₄
  simp only [clopenSection, Category.assoc]
  rw [reassoc_of% h₁, ← L.map_comp_assoc, h₂, L.map_comp_assoc, reassoc_of% h₃, h₄]

end CategoryTheory.Adjunction
