/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Standard.StandardSingleFlatCounitPresentation
import WeilConjectures.AlgebraicGeometry.Standard.StandardSingleBaseChangeTopRestriction

/-! # Local affine presentation data

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0DJ9, 06YB, 0D5S
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry

private theorem localizationPresentation_comp
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X X' Z : C} {T T' W : D} (e₀ : X ≅ X') (e : X' ≅ Z)
    (ε : F.obj Z ⟶ T) (t : T ≅ T') (t₀ : T' ≅ W)
    (f : F.obj X ⟶ W) (f' : F.obj X' ⟶ T')
    (h₀ : f = F.map e₀.hom ≫ f' ≫ t₀.hom)
    (he : f' = F.map e.hom ≫ ε ≫ t.hom) :
    f = F.map (e₀ ≪≫ e).hom ≫ ε ≫ (t ≪≫ t₀).hom := by
  rw [h₀, he]
  simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]

private theorem localizationPresentation_flatOver_restrict
    {X Y B : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i] (p : Y ⟶ B)
    (M : Y.Modules) (hM : M.IsFlatOver p) : (M.restrict i).IsFlatOver (i ≫ p) := by
  intro V U e
  let U' : Y.affineOpens := ⟨i ''ᵁ U.val, U.property.image_of_isOpenImmersion i⟩
  have e' : U'.val ≤ p ⁻¹ᵁ V.val :=
    (i.image_mono e).trans (i.image_preimage_le (p ⁻¹ᵁ V.val))
  have hh := hM V U' e'
  have heq : (i ≫ p).appLE V.val U.val e ≫ (i.appIso U.val).inv =
      p.appLE V.val U'.val e' := by
    rw [Scheme.Hom.comp_appLE, Category.assoc, Scheme.Hom.appLE_appIso_inv]
    rfl
  convert hh using 1 <;> try rfl
  ext r m
  change (M.smul (((i.appIso U.val).inv.hom)
    (((i ≫ p).appLE V.val U.val e).hom r))).asHom.hom m =
      (M.smul ((p.appLE V.val U'.val e').hom r)).asHom.hom m
  exact congrArg (fun x ↦ (M.smul x).asHom.hom m) (congrArg (fun x ↦ x.hom r) heq)

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- Concrete localized presentation witnesses: there are affine opens `S ∋ g a` and `V ∋ a`
with `V ≤ g ⁻¹ᵁ S` carrying a flat counit presentation for the restriction of `p` and `M`
over `S`. -/
theorem standardSingleFlatCounit_localization_presentation_data
    (h_affine : ∀ {Y₀ B₀ A₀ : Scheme.{u}} (p₀ : Y₀ ⟶ B₀)
      [QuasiCompact p₀] [QuasiSeparated p₀] [IsAffine B₀] [IsAffine A₀]
      (g₀ : A₀ ⟶ B₀), StandardSingleFlatCounitOnOpen p₀ g₀ ⊤)
    {Y B A : Scheme.{u}} (p : Y ⟶ B) [QuasiCompact p] [QuasiSeparated p]
    (M : Y.Modules) [M.IsQuasicoherent] (hM : M.IsFlatOver p) (g : A ⟶ B) (a : A) :
    letI := fun X : Scheme.{u} ↦ HasDerivedCategory.standard
      (SheafOfModules.{u} (moduleRings X.toRingedSpace))
    ∃ (S : B.Opens) (V : A.Opens), g a ∈ S ∧ a ∈ V ∧
      IsAffine S.toScheme ∧ IsAffine V.toScheme ∧
      ∃ hVS : V ≤ g ⁻¹ᵁ S,
        StandardSingleFlatCounitPresentation (p ∣_ S)
          (M.restrict (p ⁻¹ᵁ S).ι) (g.resLE S V hVS) := by
  let := fun X : Scheme.{u} ↦ HasDerivedCategory.standard
    (SheafOfModules.{u} (moduleRings X.toRingedSpace))
  obtain ⟨_, ⟨S, hSaff, rfl⟩, hS, _⟩ :=
    B.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (g a)) isOpen_univ
  obtain ⟨_, ⟨V, hVaff, rfl⟩, hV, hVS⟩ :=
    A.isBasis_affineOpens.exists_subset_of_mem_open
      (show a ∈ (g ⁻¹ᵁ S : A.Opens) from hS) (g ⁻¹ᵁ S).isOpen
  let : IsAffine (Scheme.Opens.toScheme S) := hSaff
  let : IsAffine (Scheme.Opens.toScheme V) := hVaff
  refine ⟨S, V, hS, hV, hSaff, hVaff, hVS, ?_⟩
  have hflat : (M.restrict (p ⁻¹ᵁ S).ι).IsFlatOver (p ∣_ S) := by
    intro V0 U0 e
    let V1 : B.affineOpens :=
      ⟨Scheme.Opens.ι S ''ᵁ V0.val, V0.property.image_of_isOpenImmersion (Scheme.Opens.ι S)⟩
    let U1 : Y.affineOpens :=
      ⟨(p ⁻¹ᵁ S).ι ''ᵁ U0.val, U0.property.image_of_isOpenImmersion (p ⁻¹ᵁ S).ι⟩
    have e1 : U1.val ≤ p ⁻¹ᵁ V1.val :=
      ((p ⁻¹ᵁ S).ι.image_mono e).trans (image_morphismRestrict_preimage p S V0.val).le
    have hh := hM V1 U1 e1
    rw [morphismRestrict_appLE]
    convert hh using 1 <;> try rfl
    ext r m
    change (M.smul (((p ⁻¹ᵁ S).ι.appIso U0.val).inv.hom
      ((p.appLE V1.val U1.val e1).hom r))).asHom.hom m =
        (M.smul ((p.appLE V1.val U1.val e1).hom r)).asHom.hom m
    rw [Scheme.Opens.ι_appIso]
    rfl
  let q := p ∣_ S
  let N := M.restrict (p ⁻¹ᵁ S).ι
  let g₀ := g.resLE S V hVS
  have htop := h_affine q g₀
  have hNtop := localizationPresentation_flatOver_restrict
    (⊤ : (p ⁻¹ᵁ S).toScheme.Opens).ι q N hflat
  obtain ⟨K, hb, hf, e, t, he⟩ := htop _ hNtop
  obtain ⟨e₀, t₀, h₀⟩ := standardSingleBaseChange_topRestriction_comparison q N g₀
  refine ⟨K, hb, hf, e₀ ≪≫ e, t ≪≫ t₀, ?_⟩
  exact localizationPresentation_comp (derivedPullback g₀) e₀ e _ t t₀ _ _ h₀ he

end AlgebraicGeometry
