/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.RelativeDifferentialsAffineSectionsMap
import WeilConjectures.AlgebraicGeometry.RelativeDifferentialsAffineChartDerivation

/-! # Surjectivity of the affine comparison map for relative differentials

## References

* [Stacks, Tag 01UT]
-/

@[expose] public section

universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry
variable {X S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The comparison map from the Kähler differentials of `Γ(X, U)` over `Γ(S, V)` to the sections
of the relative differentials over an affine open `U` is surjective. -/
theorem relativeDifferentials_affine_sections_map_surjective (f : X ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val)
    (e : CommRingCat.KaehlerDifferential (f.appLE V.val U.val hUV) →ₗ[Γ(X, U.val)]
      Γ(f.relativeDifferentials, U.val))
    (he : ∀ a : Γ(X, U.val), e (CommRingCat.KaehlerDifferential.d a) =
      f.relativeDifferentialsDerivation.d (X := op U.val) a) : Function.Surjective e := by
  have : IsOpenImmersion U.property.fromSpec := inferInstance
  have : IsOpenImmersion V.property.fromSpec := inferInstance
  let φ := f.appLE V.val U.val hUV
  obtain ⟨T, _, hd⟩ := relativeDifferentials_affine_chart_derivation f U V hUV
  have hW : U.val ≤ U.property.fromSpec ''ᵁ ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, U.property.opensRange_fromSpec]
  have hid : (homOfLE (U.property.fromSpec_image_le ⊤)).op ≫ (homOfLE hW).op =
      𝟙 (op U.val) := Subsingleton.elim _ _
  let L : (moduleSpecΓFunctor.obj (f.relativeDifferentials.restrict U.property.fromSpec)) →ₗ[Γ(X,
      U.val)]
      Γ(f.relativeDifferentials, U.val) :=
    { toFun := fun z ↦ f.relativeDifferentials.presheaf.map (homOfLE hW).op
        ((f.relativeDifferentials.restrictAppIso U.property.fromSpec ⊤).hom z)
      map_add' := by intros; simp
      map_smul' := by
        intro r z
        rw [Scheme.Modules.restrictAppIso_fromSpec_smul, Scheme.Modules.map_smul]
        rw [← Functor.map_comp_apply, hid]
        simp only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, RingHom.id_apply] }
  let C := L.comp ((moduleSpecΓFunctor.map T.inv).hom.comp
    (relativeDifferentialsSpecΓHom φ).hom)
  have hgen (a : Γ(X, U.val)) : C (CommRingCat.KaehlerDifferential.d a) =
      f.relativeDifferentialsDerivation.d a := by
    change f.relativeDifferentials.presheaf.map (homOfLE hW).op
      ((f.relativeDifferentials.restrictAppIso U.property.fromSpec ⊤).hom
        ((moduleSpecΓFunctor.map T.inv).hom
          ((relativeDifferentialsSpecΓHom φ).hom (CommRingCat.KaehlerDifferential.d a)))) = _
    rw [relativeDifferentialsSpecΓHom_d]
    change f.relativeDifferentials.presheaf.map (homOfLE hW).op
      (T.inv.val.app (op ⊤) ((Spec.map φ).relativeDifferentialsDerivation.d
        ((Scheme.ΓSpecIso Γ(X, U.val)).inv a))) = _
    rw [hd]
    change f.relativeDifferentials.val.map (homOfLE hW).op
      (f.relativeDifferentialsDerivation.d _) = _
    refine (f.relativeDifferentialsDerivation.d_map (homOfLE hW).op
      ((U.property.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, U.val)).inv a))).symm.trans ?_
    apply congrArg f.relativeDifferentialsDerivation.d
    have hr : (U.property.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, U.val)).inv a) =
        X.presheaf.map (homOfLE (U.property.fromSpec_image_le ⊤)).op a := by
      have ht : (TopologicalSpace.Opens.leTop
          (⊤ : (Spec Γ(X, U.val)).Opens)).op = 𝟙 (op ⊤) := Subsingleton.elim _ _
      simpa only [ConcreteCategory.comp_apply, ht, CategoryTheory.Functor.map_id,
        ConcreteCategory.id_apply] using
          ConcreteCategory.congr_hom (U.property.ΓSpecIso_inv_map_appIso_inv ⊤) a
    change X.presheaf.map (homOfLE hW).op
      ((U.property.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, U.val)).inv a)) = a
    rw [hr, ← Functor.map_comp_apply, hid]
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U.val)) a
  have heC : ModuleCat.ofHom e = ModuleCat.ofHom C := by
    apply CommRingCat.KaehlerDifferential.ext
    intro a
    exact (he a).trans (hgen a).symm
  have hf (x : CommRingCat.KaehlerDifferential φ) : e x = C x :=
    ConcreteCategory.congr_hom heC x
  intro y
  let y' := (f.relativeDifferentials.restrictAppIso U.property.fromSpec ⊤).inv
    (f.relativeDifferentials.presheaf.map (homOfLE (U.property.fromSpec_image_le ⊤)).op y)
  obtain ⟨z, hz⟩ :=
    (ConcreteCategory.bijective_of_isIso (moduleSpecΓFunctor.map T.inv)).2 y'
  obtain ⟨x, hx⟩ :=
    (ConcreteCategory.bijective_of_isIso (relativeDifferentialsSpecΓHom φ)).2 z
  have hend : f.relativeDifferentials.presheaf.map (homOfLE hW).op
      ((f.relativeDifferentials.restrictAppIso U.property.fromSpec ⊤).hom y') = y := by
    simp only [y', Iso.inv_hom_id_apply, ← Functor.map_comp_apply, hid,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  refine ⟨x, (hf x).trans ?_⟩
  exact (congrArg (fun w ↦ f.relativeDifferentials.presheaf.map (homOfLE hW).op
    ((f.relativeDifferentials.restrictAppIso U.property.fromSpec ⊤).hom
      ((moduleSpecΓFunctor.map T.inv).hom w))) hx).trans
    ((congrArg (fun w ↦ f.relativeDifferentials.presheaf.map (homOfLE hW).op
      ((f.relativeDifferentials.restrictAppIso U.property.fromSpec ⊤).hom w)) hz).trans hend)
end AlgebraicGeometry
