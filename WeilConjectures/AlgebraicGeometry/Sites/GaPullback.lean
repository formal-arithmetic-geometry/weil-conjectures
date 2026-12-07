/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.GaGmLowerStar
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Coherence

/-!
# The pullback comparison maps of `𝔾ₐ` are compatible with composition

For `g : X ⟶ Y` the comparison map `g^* 𝔾ₐ ⟶ 𝔾ₐ`
(`AlgebraicGeometry.Scheme.upperStarGaSheafToGaSheaf`) is the transpose of the map
`𝔾ₐ ⟶ g_* 𝔾ₐ` given by pulling back functions along the projections `V ×_Y X ⟶ V`. For
`a : X ⟶ Y` and `b : Y ⟶ Z`, the comparison map of `a ≫ b` is the composite
`(a ≫ b)^* 𝔾ₐ ≅ a^* b^* 𝔾ₐ ⟶ a^* 𝔾ₐ ⟶ 𝔾ₐ`.

## Main statements

- `AlgebraicGeometry.Scheme.gaSheafToLowerStarGaSheaf_comp`: the compatibility of the maps
  `𝔾ₐ ⟶ g_* 𝔾ₐ` with composition.
- `AlgebraicGeometry.Scheme.upperStarGaSheafToGaSheaf_comp`: the compatibility of the
  comparison maps `g^* 𝔾ₐ ⟶ 𝔾ₐ` with composition.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

namespace Scheme

variable {X Y Z : Scheme.{u}}

/-- The maps `𝔾ₐ ⟶ g_* 𝔾ₐ` are compatible with composition: for `a : X ⟶ Y` and `b : Y ⟶ Z`,
the map for `a ≫ b` is `𝔾ₐ ⟶ b_* 𝔾ₐ ⟶ b_* a_* 𝔾ₐ ≅ (a ≫ b)_* 𝔾ₐ`. -/
lemma gaSheafToLowerStarGaSheaf_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    gaSheafToLowerStarGaSheaf b ≫ (Etale.lowerStar _ b).map (gaSheafToLowerStarGaSheaf a) ≫
        (Etale.lowerStarComp _ a b).hom.app X.gaSheaf =
      gaSheafToLowerStarGaSheaf (a ≫ b) := by
  apply Sheaf.hom_ext
  ext V x
  apply ULift.ext
  rw [InducedCategory.comp_hom, InducedCategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
    Etale.lowerStarComp_hom_app_hom_app]
  change (((MorphismProperty.Over.pullbackComp a b).hom.app V.unop).left).appTop
      ((pullback.fst (pullback.snd V.unop.hom b) a).appTop
        ((pullback.fst V.unop.hom b).appTop _)) = (pullback.fst V.unop.hom (a ≫ b)).appTop _
  have h := congrArg (fun φ ↦ φ.appTop.hom (x.down : Γ(V.unop.left, ⊤)))
    (MorphismProperty.Over.pullbackComp_left_fst_fst a b V.unop)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  exact h

/-- The comparison maps `g^* 𝔾ₐ ⟶ 𝔾ₐ` are compatible with composition: for `a : X ⟶ Y` and
`b : Y ⟶ Z`, the comparison map of `a ≫ b` is `(a ≫ b)^* 𝔾ₐ ≅ a^* b^* 𝔾ₐ ⟶ a^* 𝔾ₐ ⟶ 𝔾ₐ`. -/
lemma upperStarGaSheafToGaSheaf_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    (Etale.upperStarComp _ a b).hom.app Z.gaSheaf ≫
        (Etale.upperStar _ a).map (upperStarGaSheafToGaSheaf b) ≫ upperStarGaSheafToGaSheaf a =
      upperStarGaSheafToGaSheaf (a ≫ b) := by
  have ha : (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} a).unit.app Y.gaSheaf ≫
      (Etale.lowerStar _ a).map (upperStarGaSheafToGaSheaf a) =
      gaSheafToLowerStarGaSheaf a := by
    have := ((Etale.upperStarLowerStarAdjunction _ a).homEquiv _ _).apply_symm_apply
      (gaSheafToLowerStarGaSheaf a)
    rw [Adjunction.homEquiv_unit] at this
    exact this
  have hb : (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} b).unit.app Z.gaSheaf ≫
      (Etale.lowerStar _ b).map (upperStarGaSheafToGaSheaf b) =
      gaSheafToLowerStarGaSheaf b := by
    have := ((Etale.upperStarLowerStarAdjunction _ b).homEquiv _ _).apply_symm_apply
      (gaSheafToLowerStarGaSheaf b)
    rw [Adjunction.homEquiv_unit] at this
    exact this
  apply ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} (a ≫ b)).homEquiv _ _).injective
  conv_rhs => rw [upperStarGaSheafToGaSheaf, Equiv.apply_symm_apply]
  rw [← gaSheafToLowerStarGaSheaf_comp a b, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc, Etale.upperStarComp_hom_app_unit_app AddCommGrpCat.{u + 1} a b,
    Category.assoc]
  erw [← (Etale.lowerStarComp AddCommGrpCat.{u + 1} a b).hom.naturality]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [Adjunction.comp_unit_app, Category.assoc]
  erw [← Functor.map_comp]
  rw [Functor.map_comp (Etale.lowerStar _ a),
    ← Category.assoc ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} a).unit.app _)]
  have hn : (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} a).unit.app _ ≫
      (Etale.lowerStar _ a).map ((Etale.upperStar _ a).map (upperStarGaSheafToGaSheaf b)) =
      upperStarGaSheafToGaSheaf b ≫
        (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} a).unit.app _ :=
    ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} a).unit.naturality _).symm
  rw [hn]
  rw [Category.assoc]
  erw [ha]
  rw [Functor.map_comp, ← Category.assoc, hb]

/-- A variant of `upperStarGaSheafToGaSheaf_comp` for a morphism `c` which is equal to
`a ≫ b`, in the form used to cancel the composition isomorphism. -/
lemma upperStarComp_inv_app_comp_upperStarGaSheafToGaSheaf (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z)
    (hc : c = a ≫ b) :
    (Etale.upperStarComp _ a b c hc).inv.app Z.gaSheaf ≫ upperStarGaSheafToGaSheaf c =
      (Etale.upperStar _ a).map (upperStarGaSheafToGaSheaf b) ≫ upperStarGaSheafToGaSheaf a := by
  subst hc
  rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, upperStarGaSheafToGaSheaf_comp]

end Scheme

end AlgebraicGeometry
