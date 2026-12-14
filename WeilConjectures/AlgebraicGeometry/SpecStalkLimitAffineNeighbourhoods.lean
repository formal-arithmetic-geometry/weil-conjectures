/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.CategoryTheory.Filtered.Final

/-!
# The spectrum of a stalk as a limit of affine neighbourhoods

The inverse system is written with its objects and inclusion maps. Its limit property
is the unique-factorization property for every compatible family, in the category of schemes.

## References

* [Stacks, Tag 0GWT]
* [Stacks, Tag 01YW]
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme

set_option autoImplicit false

/-- Affine neighbourhoods are cofinal and directed, their inclusion maps form an inverse
system with affine transitions and qcqs objects, and `Spec O_{X,x}` is its limit. -/
theorem fromSpecStalk_limit_affine_neighbourhoods (X : Scheme.{u}) (x : X) :
    (∀ (U : X.Opens), x ∈ U →
      ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ U) ∧
    Nonempty {W : X.Opens // IsAffineOpen W ∧ x ∈ W} ∧
    (∀ (W V : {W : X.Opens // IsAffineOpen W ∧ x ∈ W}),
      ∃ Z : {W : X.Opens // IsAffineOpen W ∧ x ∈ W}, Z.val ≤ W.val ⊓ V.val) ∧
    (∀ W : {W : X.Opens // IsAffineOpen W ∧ x ∈ W},
      X.homOfLE (le_refl W.val) = 𝟙 W.val.toScheme) ∧
    (∀ (W V Z : {W : X.Opens // IsAffineOpen W ∧ x ∈ W})
      (hZV : Z.val ≤ V.val) (hVW : V.val ≤ W.val),
      X.homOfLE hZV ≫ X.homOfLE hVW = X.homOfLE (hZV.trans hVW)) ∧
    (∀ W : {W : X.Opens // IsAffineOpen W ∧ x ∈ W},
      CompactSpace W.val.toScheme ∧ QuasiSeparatedSpace W.val.toScheme) ∧
    (∀ (W V : {W : X.Opens // IsAffineOpen W ∧ x ∈ W}) (hVW : V.val ≤ W.val),
      IsOpenImmersion (X.homOfLE hVW) ∧ IsAffineHom (X.homOfLE hVW)) ∧
    (∀ (U : X.Opens) (_hxU : x ∈ U),
      ∃! g : Spec (X.presheaf.stalk x) ⟶ U.toScheme, g ≫ U.ι = X.fromSpecStalk x) ∧
    (∀ (W V : {W : X.Opens // IsAffineOpen W ∧ x ∈ W}) (hVW : V.val ≤ W.val),
      V.val.fromSpecStalkOfMem x V.property.2 ≫ X.homOfLE hVW =
        W.val.fromSpecStalkOfMem x W.property.2) ∧
    (∀ (T : Scheme.{u})
      (tW : ∀ W : {W : X.Opens // IsAffineOpen W ∧ x ∈ W}, T ⟶ W.val.toScheme),
      (∀ (W V : {W : X.Opens // IsAffineOpen W ∧ x ∈ W}) (hVW : V.val ≤ W.val),
        tW V ≫ X.homOfLE hVW = tW W) →
      ∃! t : T ⟶ Spec (X.presheaf.stalk x),
        ∀ W : {W : X.Opens // IsAffineOpen W ∧ x ∈ W},
          t ≫ W.val.fromSpecStalkOfMem x W.property.2 = tW W) := by
  classical
  have basis : ∀ (U : X.Opens), x ∈ U →
      ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ U := by
    intro U hxU
    exact exists_isAffineOpen_mem_and_subset hxU
  let N := {W : X.Opens // IsAffineOpen W ∧ x ∈ W}
  have nonempty : Nonempty N := by
    obtain ⟨W, hW, hxW, _⟩ := basis ⊤ trivial
    exact ⟨⟨W, hW, hxW⟩⟩
  have directed : ∀ W V : N, ∃ Z : N, Z.val ≤ W.val ⊓ V.val := by
    intro W V
    obtain ⟨Z, hZ, hxZ, hZWV⟩ := basis (W.val ⊓ V.val) ⟨W.property.2, V.property.2⟩
    exact ⟨⟨Z, hZ, hxZ⟩, hZWV⟩
  refine ⟨basis, nonempty, directed, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W
    exact X.homOfLE_rfl W.val
  · intro W V Z hZV hVW
    exact X.homOfLE_homOfLE hZV hVW
  · intro W
    let : IsAffine W.val.toScheme := W.property.1
    exact ⟨inferInstance, inferInstance⟩
  · intro W V hVW
    let : IsAffine W.val.toScheme := W.property.1
    let : IsAffine V.val.toScheme := V.property.1
    exact ⟨inferInstance, inferInstance⟩
  · intro U hxU
    refine ⟨U.fromSpecStalkOfMem x hxU, U.fromSpecStalkOfMem_ι x hxU, ?_⟩
    intro g hg
    apply (cancel_mono U.ι).mp
    exact hg.trans (U.fromSpecStalkOfMem_ι x hxU).symm
  · intro W V hVW
    apply (cancel_mono W.val.ι).mp
    simp only [Category.assoc, homOfLE_ι, Opens.fromSpecStalkOfMem_ι]
  · intro T tW htW
    let : Nonempty N := nonempty
    let : IsDirected N (· ≥ ·) := ⟨fun W V ↦ by
      obtain ⟨Z, hZ⟩ := directed W V
      exact ⟨Z, hZ.trans inf_le_left, hZ.trans inf_le_right⟩⟩
    let i : N ⥤ OpenNhds x :=
      (show Monotone (fun W : N ↦ (⟨W.val, W.property.2⟩ : OpenNhds x)) from
        fun _ _ h ↦ h).functor
    have : i.op.Final := Functor.final_of_exists_of_isFiltered _
      (fun V ↦ by
        obtain ⟨W, hW, hxW, hWV⟩ := basis V.unop.val V.unop.property
        exact ⟨op (⟨W, hW, hxW⟩ : N), ⟨(homOfLE hWV).op⟩⟩)
      (fun s s' ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)
    let R : Nᵒᵖ ⥤ CommRingCat.{u} :=
      i.op ⋙ (OpenNhds.inclusion x).op ⋙ X.presheaf
    let c : Cocone R :=
      (colimit.cocone ((OpenNhds.inclusion x).op ⋙ X.presheaf)).whisker i.op
    have hc : IsColimit c :=
      (Functor.Final.isColimitWhiskerEquiv i.op _).symm (colimit.isColimit _)
    let D : N ⥤ Scheme.{u} := R.rightOp ⋙ Scheme.Spec
    let s : Cone D := Scheme.Spec.mapCone (coneRightOpOfCocone c)
    have hs : IsLimit s :=
      isLimitOfPreserves Scheme.Spec (isLimitConeRightOpOfCocone _ hc)
    let t : Cone D :=
      { pt := T
        π :=
          { app := fun W ↦ tW W ≫ W.val.toSpecΓ
            naturality := by
              intro W V f
              change tW V ≫ V.val.toSpecΓ = (tW W ≫ W.val.toSpecΓ) ≫
                Spec.map (X.presheaf.map (homOfLE (leOfHom f) : W.val ⟶ V.val).op)
              rw [Category.assoc]
              symm
              rw [Opens.toSpecΓ_SpecMap_presheaf_map, ← Category.assoc,
                htW V W (leOfHom f)] } }
    have proj (W : N) : s.π.app W =
        W.val.fromSpecStalkOfMem x W.property.2 ≫ W.val.toSpecΓ := by
      exact (W.val.fromSpecStalkOfMem_toSpecΓ x W.property.2).symm
    refine ⟨hs.lift t, ?_, ?_⟩
    · intro W
      have : IsIso W.val.toSpecΓ := by
        change IsIso W.property.1.isoSpec.hom
        infer_instance
      apply (cancel_mono W.val.toSpecΓ).mp
      rw [Category.assoc, ← proj]
      exact hs.fac t W
    · intro f hf
      apply hs.uniq t f
      intro W
      rw [proj, ← Category.assoc, hf W]

end AlgebraicGeometry.Scheme
