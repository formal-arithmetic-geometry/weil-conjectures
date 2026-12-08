/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Tactic.ExactModProofs
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PushforwardComp

/-!
# The kernel point of a correspondence and the Künneth map to the point

Let `Ω` be a field, `Λ` a finite ring, `X` a proper `Ω`-scheme with structure morphism `a`,
`P = X ×_s X` and `c = (C, c₁, c₂, u)` a cohomological correspondence on `K ∈ Dctf(X, Λ)` with
proper pullback leg. This file defines

* the *kernel point* `θ_c(u) : Λ_P ⟶ K ⊠ 𝔻_X K`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPoint`), the map
  `Λ_P ⟶ Rc_* Λ_C ≅ Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` adjoint to `ũ` followed by the external duality
  isomorphism `RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! (K ⊠ 𝔻_X K)`;
* the *Künneth map to the point*
  `Ra_! K ⊠ 𝔻_s (Ra_! K) ⟶ R(a × a)_* (K ⊠ 𝔻_X K)`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethPushforwardMap`), built from
  `Ra_! ≅ Ra_*`, the Verdier-duality exchange `𝔻_s Ra_! K ⟶ Ra_* 𝔻_X K` and the Künneth map.

The kernel section of `c` is the kernel point followed by the evaluation kernel and the trace of
the diagonal (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelSection_eq`), and the
pushforward of a Borel–Moore section along a proper morphism is the unit followed by the direct
image of the section and the trace
(`AlgebraicGeometry.Etale.BorelMooreSection.pushforward_comp_eqToHom_eq`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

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

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace BorelMooreSection

variable {B F S : Scheme.{u}}

/-- The pushforward of a Borel–Moore section `γ` of `B` along a proper `j : B ⟶ F` is
`Λ_F ⟶ Rj_* Lj^* Λ_F ≅ Rj_* Λ_B --γ--> Rj_* ω_B ⟶ ω_F`, the unit, the section and the trace
of `j`. -/
lemma pushforward_comp_eqToHom_eq {aF : F ⟶ S} {aB : B ⟶ S} [IsProper aF] [IsProper aB]
    (j : B ⟶ F) [IsProper j] (h : aB = j ≫ aF) (γ : BorelMooreSection Λ aB) :
    pushforward j (γ ≫ eqToHom (dualizingComplex_eq_of_eq Λ h)) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).unit.app _ ≫
        (R((j)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) j).hom ≫ γ) ≫
        dualizingComplexTrace Λ j aF h.symm := by
  simp only [pushforward, Adjunction.sectionPushforward, dualizingComplexTrace, Functor.map_comp,
    Category.assoc]

end BorelMooreSection

variable (Λ) in
/-- **Composition of traces**: for proper `f : X ⟶ Y` and `g : Y ⟶ Z` over `S` with
`f ≫ g = h`, the trace `Rg_* Rf_* ω_X ⟶ Rg_* ω_Y ⟶ ω_Z` is
`Rg_* Rf_* ω_X ≅ Rh_* ω_X ⟶ ω_Z`. -/
theorem map_dualizingComplexTrace_comp_dualizingComplexTrace {X Y Z S : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : X ⟶ Z) [IsProper f] [IsProper g] [IsProper h] (e : f ≫ g = h)
    {aZ : Z ⟶ S} {aY : Y ⟶ S} {aX : X ⟶ S} [IsProper aZ] [IsProper aY] [IsProper aX]
    (hg : g ≫ aZ = aY) (hf : f ≫ aY = aX) (hh : h ≫ aZ = aX) :
    (R((g)_*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f aY hf) ≫
        dualizingComplexTrace Λ g aZ hg =
      (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f g h e).hom.app _ ≫
        dualizingComplexTrace Λ h aZ hh := by
  subst hg hf
  rw [dualizingComplexTrace, dualizingComplexTrace, dualizingComplexTrace]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  subst e
  have key := Adjunction.map_trace_comp_trace (rightDerivedUpperShriekAdjunction Λ f)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f)
    (rightDerivedUpperShriekAdjunction Λ g)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g)
    (rightDerivedUpperShriekAdjunction Λ (f ≫ g))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (f ≫ g))
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f g (f ≫ g) rfl)
    (rightDerivedLowerShriekCompIso Λ f g)
    (fun K ↦ rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar Λ f g K)
    (rightDerivedUpperShriekDualizingComplexIso Λ f (g ≫ aZ)
      (rightDerivedLowerShriekCompIso Λ f (g ≫ aZ)))
    (rightDerivedUpperShriekDualizingComplexIso Λ g aZ (rightDerivedLowerShriekCompIso Λ g aZ))
    (rightDerivedUpperShriekDualizingComplexIso Λ (f ≫ g) aZ
        (rightDerivedLowerShriekCompIso Λ (f ≫ g) aZ) ≪≫
      eqToIso (dualizingComplex_eq_of_eq Λ (Category.assoc f g aZ)))
    (lowerShriekComp_dualizingComplexComp_counit_aux _ _ _ _ _ _ _ (by
      rw [rightDerivedUpperShriekDualizingComplexIso_assoc]
      simp))
  simp only [Iso.trans_inv, eqToIso.inv, Functor.map_comp, Category.assoc] at key
  rw [← (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
    (f ≫ g)).inv.naturality_assoc] at key
  simp only [Functor.map_comp, Category.assoc]
  exact_mod_proofs key

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- The *kernel point* `θ_c(u) : Λ_P ⟶ K ⊠ 𝔻_X K` of a cohomological correspondence on
`K ∈ Dctf(X, Λ)`: the map `Λ_P ⟶ Rc_* Λ_C ≅ Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` adjoint to the composite
`Λ_C --ũ--> RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! (K ⊠ 𝔻_X K)`. -/
noncomputable def kernelPoint [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    𝟙_ (DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))) ⟶
      externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K)) :=
  Adjunction.sectionIntegral
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c.support)
    (rightDerivedUpperShriekAdjunction Λ c.support)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) c.support)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) c.support)
    (c.mate ≫ (c.verdierDualityIso hK).hom)

/-- The kernel section `c_* σ_c(u)` is the kernel point followed by the evaluation kernel and
the trace of the diagonal. -/
lemma kernelSection_eq [IsProper c.c₂] (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.kernelSection hK = c.kernelPoint hK ≫ evaluationKernel a K ≫ diagonalTrace a := by
  rw [kernelSection, BorelMooreSection.pushforward, supportSection, ← Category.assoc c.mate]
  exact Adjunction.sectionPushforward_comp_map_comp _ _ _ _ _ _ _

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
