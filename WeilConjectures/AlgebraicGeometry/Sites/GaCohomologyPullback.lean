/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.GaFrobenius
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.CohomologyMapComp
import WeilConjectures.ConstructibleSheaf.UpperStarConstantSheafComp

/-!
# Pulling back the étale cohomology of `𝔾ₐ`

A morphism of schemes `t : T' ⟶ T` induces a pullback map `Hᵠ(T_ét, 𝔾ₐ) ⟶ Hᵠ(T'_ét, 𝔾ₐ)`: the
pullback `AlgebraicGeometry.Etale.cohomologyMap` to `t^* 𝔾ₐ`, followed by the comparison
`t^* 𝔾ₐ ⟶ 𝔾ₐ`. It is compatible with composition and with multiplication by functions.

## Main definitions

- `AlgebraicGeometry.Scheme.gaCohomologyPullback`: the pullback `Hᵠ(T, 𝔾ₐ) ⟶ Hᵠ(T', 𝔾ₐ)`.

## Main statements

- `AlgebraicGeometry.Scheme.upperStarGaSheafToGaSheaf_comp`: the comparisons `t^* 𝔾ₐ ⟶ 𝔾ₐ` are
  compatible with composition.
- `AlgebraicGeometry.Scheme.gaCohomologyPullback_gaCohomologyPullback`: the pullback maps are
  compatible with composition.
- `AlgebraicGeometry.Scheme.gaCohomologyPullback_map_gaMul`: the pullback maps are semilinear
  for multiplication by functions.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- The maps `𝔾ₐ ⟶ g_* 𝔾ₐ` are compatible with composition. -/
lemma gaSheafToLowerStarGaSheaf_comp (a : X ⟶ Y) (b : Y ⟶ Z) (k : X ⟶ Z) (hk : k = a ≫ b) :
    gaSheafToLowerStarGaSheaf b ≫ (Etale.lowerStar AddCommGrpCat.{u + 1} b).map
        (gaSheafToLowerStarGaSheaf a) ≫
      (Etale.lowerStarComp AddCommGrpCat.{u + 1} a b k hk).hom.app X.gaSheaf =
    gaSheafToLowerStarGaSheaf k := by
  subst hk
  ext V x
  apply ULift.ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Etale.lowerStarComp_hom_app_hom_app]
  exact congrArg (fun t ↦ t.appTop (ULift.down (α := Γ(V.unop.left, ⊤)) x))
    (MorphismProperty.Over.pullbackComp_left_fst_fst (P := @Etale) (Q := ⊤) a b V.unop)

/-- The comparison `g^* 𝔾ₐ ⟶ 𝔾ₐ` is the transpose of `𝔾ₐ ⟶ g_* 𝔾ₐ`. -/
@[reassoc]
lemma unit_app_comp_lowerStar_map_upperStarGaSheafToGaSheaf (g : X ⟶ Y) :
    (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app Y.gaSheaf ≫
        (Etale.lowerStar AddCommGrpCat.{u + 1} g).map (upperStarGaSheafToGaSheaf g) =
      gaSheafToLowerStarGaSheaf g := by
  exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The comparisons `g^* 𝔾ₐ ⟶ 𝔾ₐ` are compatible with composition: for `k = a ≫ b`, the
comparison for `k` is `k^* 𝔾ₐ ≅ a^* b^* 𝔾ₐ ⟶ a^* 𝔾ₐ ⟶ 𝔾ₐ`. -/
lemma upperStarGaSheafToGaSheaf_comp (a : X ⟶ Y) (b : Y ⟶ Z) (k : X ⟶ Z) (hk : k = a ≫ b) :
    (Etale.upperStarComp AddCommGrpCat.{u + 1} a b k hk).hom.app Z.gaSheaf ≫
        (Etale.upperStar AddCommGrpCat.{u + 1} a).map (upperStarGaSheafToGaSheaf b) ≫
        upperStarGaSheafToGaSheaf a =
      upperStarGaSheafToGaSheaf k := by
  apply ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} k).homEquiv _ _).injective
  conv_rhs => rw [upperStarGaSheafToGaSheaf]
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit,
    Functor.map_comp, ← Category.assoc,
    Etale.upperStarComp_hom_app_unit_app AddCommGrpCat.{u + 1} a b Z.gaSheaf k hk,
    ← gaSheafToLowerStarGaSheaf_comp a b k hk,
    ← unit_app_comp_lowerStar_map_upperStarGaSheafToGaSheaf,
    ← unit_app_comp_lowerStar_map_upperStarGaSheafToGaSheaf, Adjunction.comp_unit_app]
  simp only [Category.assoc, Functor.map_comp]
  rw [← NatTrans.naturality_assoc, ← NatTrans.naturality]
  have hn := (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} a).unit.naturality
    (upperStarGaSheafToGaSheaf b)
  simp only [Functor.id_map, Functor.comp_map] at hn ⊢
  rw [← Functor.map_comp_assoc, ← hn, Functor.map_comp_assoc]

/-- Multiplication by functions on `𝔾ₐ` is compatible with the maps `𝔾ₐ ⟶ g_* 𝔾ₐ`. -/
lemma gaMul_comp_gaSheafToLowerStarGaSheaf (g : X ⟶ Y) (b : Γ(Y, ⊤)) :
    gaMul b ≫ gaSheafToLowerStarGaSheaf g =
      gaSheafToLowerStarGaSheaf g ≫ (Etale.lowerStar AddCommGrpCat.{u + 1} g).map
        (gaMul (g.appTop b)) := by
  ext V x
  apply ULift.ext
  have e := congrArg (fun t ↦ t.appTop b)
    (pullback.condition (f := V.unop.hom) (g := g))
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at e
  have h : (pullback.fst V.unop.hom g).appTop
      (etaleFunction V.unop b * ULift.down (α := Γ(V.unop.left, ⊤)) x) =
      (pullback.snd V.unop.hom g).appTop (g.appTop b) *
        (pullback.fst V.unop.hom g).appTop (ULift.down (α := Γ(V.unop.left, ⊤)) x) := by
    rw [map_mul, etaleFunction]
    exact congrArg (· * _) e
  exact h

/-- Multiplication by functions on `𝔾ₐ` is compatible with the comparisons `g^* 𝔾ₐ ⟶ 𝔾ₐ`. -/
@[reassoc]
lemma upperStar_map_gaMul_comp_upperStarGaSheafToGaSheaf (g : X ⟶ Y) (b : Γ(Y, ⊤)) :
    (Etale.upperStar AddCommGrpCat.{u + 1} g).map (gaMul b) ≫ upperStarGaSheafToGaSheaf g =
      upperStarGaSheafToGaSheaf g ≫ gaMul (g.appTop b) := by
  apply ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    upperStarGaSheafToGaSheaf, Equiv.apply_symm_apply, gaMul_comp_gaSheafToLowerStarGaSheaf]

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Etale

open Scheme

variable {X Y Z : Scheme.{u}}

/-- The automorphism of the constant sheaf `ℤ` in the composition formula for pullback maps on
étale cohomology is the identity. -/
lemma cohomologyMapCompIso_hom (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (hk : f ≫ g = k) :
    (cohomologyMapCompIso f g k hk).hom = 𝟙 _ := by
  subst hk
  simp [cohomologyMapCompIso, ← upperStarConstantSheafIso_comp AddCommGrpCat.{u + 1} f g]

/-- **Composition of pullback maps on étale cohomology.** Pulling a class back along
`g : Y ⟶ Z` and then along `f : X ⟶ Y` is pulling it back along `k = f ≫ g`, followed by the
composition isomorphism `k^* F ≅ f^* g^* F`. -/
theorem cohomologyMap_cohomologyMap_eq_map (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (hk : f ≫ g = k) (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) {n : ℕ}
    (x : Sheaf.H F n) :
    cohomologyMap f _ n (cohomologyMap g F n x) =
      Sheaf.H.map ((upperStarComp AddCommGrpCat.{u + 1} f g k hk.symm).hom.app F) n
        (cohomologyMap k F n x) := by
  rw [cohomologyMap_cohomologyMap_of_comp_eq f g k hk, cohomologyMapCompIso_hom,
    Abelian.Ext.mk₀_id_comp]
  rfl

end AlgebraicGeometry.Etale

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}}

/-- The pullback `Hᵠ(Y_ét, 𝔾ₐ) ⟶ Hᵠ(X_ét, 𝔾ₐ)` along a morphism of schemes `t : X ⟶ Y`: the
pullback to `t^* 𝔾ₐ` followed by the comparison `t^* 𝔾ₐ ⟶ 𝔾ₐ`. -/
noncomputable def gaCohomologyPullback (t : X ⟶ Y) (n : ℕ) :
    Sheaf.H Y.gaSheaf n →+ Sheaf.H X.gaSheaf n :=
  (Sheaf.H.map (upperStarGaSheafToGaSheaf t) n).comp (Etale.cohomologyMap t Y.gaSheaf n)

lemma gaCohomologyPullback_apply (t : X ⟶ Y) (n : ℕ) (x : Sheaf.H Y.gaSheaf n) :
    gaCohomologyPullback t n x =
      Sheaf.H.map (upperStarGaSheafToGaSheaf t) n (Etale.cohomologyMap t Y.gaSheaf n x) :=
  rfl

/-- The pullback maps on the cohomology of `𝔾ₐ` are compatible with composition. -/
theorem gaCohomologyPullback_gaCohomologyPullback (a : X ⟶ Y) (b : Y ⟶ Z) (k : X ⟶ Z)
    (hk : a ≫ b = k) (n : ℕ) (x : Sheaf.H Z.gaSheaf n) :
    gaCohomologyPullback a n (gaCohomologyPullback b n x) = gaCohomologyPullback k n x := by
  rw [gaCohomologyPullback_apply, gaCohomologyPullback_apply, gaCohomologyPullback_apply,
    Etale.cohomologyMap_map, Etale.cohomologyMap_cohomologyMap_eq_map a b k hk,
    ← upperStarGaSheafToGaSheaf_comp a b k hk.symm]
  exact ((Sheaf.H.map_comp_apply _ _ _).trans (Sheaf.H.map_comp_apply _ _ _)).symm

/-- The pullback maps on the cohomology of `𝔾ₐ` are semilinear for multiplication by
functions. -/
theorem gaCohomologyPullback_map_gaMul (t : X ⟶ Y) (b : Γ(Y, ⊤)) (n : ℕ)
    (x : Sheaf.H Y.gaSheaf n) :
    gaCohomologyPullback t n (Sheaf.H.map (gaMul b) n x) =
      Sheaf.H.map (gaMul (t.appTop b)) n (gaCohomologyPullback t n x) := by
  rw [gaCohomologyPullback_apply, gaCohomologyPullback_apply, Etale.cohomologyMap_map,
    ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply,
    upperStar_map_gaMul_comp_upperStarGaSheafToGaSheaf]

/-- For `k = g ≫ r`, pulling a class of `r^* 𝔾ₐ` back along `g` to `k^* 𝔾ₐ` and comparing with
`𝔾ₐ` is the pullback along `g` of the class compared with `𝔾ₐ`. -/
theorem map_upperStarGaSheafToGaSheaf_upperStarComp_inv_cohomologyMap {W : Scheme.{u}}
    (g : X ⟶ Y) (r : Y ⟶ W) (k : X ⟶ W) (hk : k = g ≫ r) (n : ℕ)
    (y : Sheaf.H ((Etale.upperStar AddCommGrpCat.{u + 1} r).obj W.gaSheaf) n) :
    Sheaf.H.map (upperStarGaSheafToGaSheaf k) n
        (Sheaf.H.map ((Etale.upperStarComp AddCommGrpCat.{u + 1} g r k hk).inv.app W.gaSheaf) n
          (Etale.cohomologyMap g _ n y)) =
      gaCohomologyPullback g n (Sheaf.H.map (upperStarGaSheafToGaSheaf r) n y) := by
  have e : (Etale.upperStarComp AddCommGrpCat.{u + 1} g r k hk).inv.app W.gaSheaf ≫
      upperStarGaSheafToGaSheaf k =
      (Etale.upperStar AddCommGrpCat.{u + 1} g).map (upperStarGaSheafToGaSheaf r) ≫
        upperStarGaSheafToGaSheaf g := by
    rw [← upperStarGaSheafToGaSheaf_comp g r k hk, Iso.inv_hom_id_app_assoc]
  rw [← Sheaf.H.map_comp_apply, e, gaCohomologyPullback_apply, Etale.cohomologyMap_map]
  exact Sheaf.H.map_comp_apply _ _ _

/-- The pullback map on the cohomology of `𝔾ₐ` along an isomorphism is bijective. -/
theorem gaCohomologyPullback_bijective_of_isIso (t : X ⟶ Y) [IsIso t] (n : ℕ) :
    Function.Bijective (gaCohomologyPullback t n) := by
  refine (Sheaf.H.map_bijective_of_iso (asIso (upperStarGaSheafToGaSheaf t)) n).comp ?_
  exact Etale.cohomologyMap_bijective t Y.gaSheaf n

end AlgebraicGeometry.Scheme
