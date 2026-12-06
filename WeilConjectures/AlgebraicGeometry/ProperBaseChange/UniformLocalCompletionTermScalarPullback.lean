/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.BoundedConstructibleTower
public import WeilConjectures.AlgebraicGeometry.ProEtaleRingSheafChangeAdjunction
import all WeilConjectures.AlgebraicGeometry.ProEtale.Ring.ProEtaleRingSheafChangeAdjunctionSupplement
import all WeilConjectures.AlgebraicGeometry.Constant.ConstantAdicRestrictedTower

/-!
# Ordinary scalar extension commutes with exact inverse image

For a morphism of schemes `h : Z ⟶ T` and a map of coefficient ring sheaves `a : R ⟶ S` on
`T`, ordinary scalar extension along `a` commutes with exact inverse image of modules, with
the inverse-image coefficients.

## Main definitions

- `pbcExtendPullback`: the comparison `h^* ∘ (S ⊗_R -) ⟶ (h⁻¹S ⊗_{h⁻¹R} -) ∘ h^*` in the
  direction of the mate of the commutation of scalar restriction with inverse image.

## Implementation details

The comparison is the mate, for the two scalar-extension adjunctions, of the canonical
identification of restriction followed by inverse image with inverse image followed by
restriction. Its conjugate for the composite adjunctions with direct images is the
commutation of scalar restriction with direct image, which is invertible, so the comparison
is invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

variable {T Z : Scheme.{u}} (h : Z ⟶ T) {R S : Sheaf (ProEt.topology T) CommRingCat.{u + 1}}
  (a : R ⟶ S)

/-- The canonical identification of scalar restriction followed by exact inverse image with
exact inverse image followed by restriction along the inverse-image coefficient map. -/
abbrev pbcRestrictPullback :
    pbcRestrict a ⋙ proEtaleRingModulePullback h R ((adicTowerInverseImage h).obj R)
        (Iso.refl _) ⟶
      proEtaleRingModulePullback h S ((adicTowerInverseImage h).obj S) (Iso.refl _) ⋙
        pbcRestrict ((adicTowerInverseImage h).map a) :=
  proEtaleRingRestrictionPullbackInv h R S ((adicTowerInverseImage h).obj R)
    ((adicTowerInverseImage h).obj S) a ((adicTowerInverseImage h).map a) (Iso.refl _)
    (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The restriction comparison is invertible. -/
instance : IsIso (pbcRestrictPullback h a) :=
  proEtaleRingRestrictionPullbackInv_isIso _ _ _ _ _ _ _ _ _ _

/-- Ordinary scalar extension commutes with exact inverse image: the mate of
`pbcRestrictPullback` for the two scalar-extension adjunctions. -/
def pbcExtendPullback :
    proEtaleRingModulePullback h R ((adicTowerInverseImage h).obj R) (Iso.refl _) ⋙
        pbcExtend ((adicTowerInverseImage h).map a) ⟶
      pbcExtend a ⋙
        proEtaleRingModulePullback h S ((adicTowerInverseImage h).obj S) (Iso.refl _) :=
  (mateEquiv (pbcScalarAdjunction a)
    (pbcScalarAdjunction ((adicTowerInverseImage h).map a))).symm (pbcRestrictPullback h a)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Ordinary scalar extension commutes with exact inverse image up to isomorphism. -/
instance pbcExtendPullback_isIso : IsIso (pbcExtendPullback h a) := by
  let av := pbcScalarAdjunction a
  let au := pbcScalarAdjunction ((adicTowerInverseImage h).map a)
  let ar := proEtaleRingModuleAdjunction h R ((adicTowerInverseImage h).obj R) (Iso.refl _)
  let az := proEtaleRingModuleAdjunction h S ((adicTowerInverseImage h).obj S) (Iso.refl _)
  let α : TwoSquare _ _ _ _ := pbcRestrictPullback h a
  have hmate := restrictionPullback_mate h R S ((adicTowerInverseImage h).obj R)
    ((adicTowerInverseImage h).obj S) a ((adicTowerInverseImage h).map a) (Iso.refl _)
    (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hm : mateEquiv av au (pbcExtendPullback h a) = α :=
    (mateEquiv av au).apply_symm_apply α
  have : IsIso (conjugateEquiv (av.comp az) (ar.comp au) (pbcExtendPullback h a)) := by
    rw [← iterated_mateEquiv_conjugateEquiv av au ar az, hm]
    erw [hmate]
    infer_instance
  exact conjugateEquiv_of_iso (av.comp az) (ar.comp au) _

/-- Inverse image of a scalar-extension unit, followed by the restriction comparison, is the
scalar-extension unit of the inverse image followed by the restricted comparison. -/
@[reassoc]
theorem pbcExtendPullback_unit (M : pbcModules T R) :
    (proEtaleRingModulePullback h R ((adicTowerInverseImage h).obj R) (Iso.refl _)).map
        ((pbcScalarAdjunction a).unit.app M) ≫ (pbcRestrictPullback h a).app _ =
      (pbcScalarAdjunction ((adicTowerInverseImage h).map a)).unit.app _ ≫
        (pbcRestrict ((adicTowerInverseImage h).map a)).map
          ((pbcExtendPullback h a).app M) :=
  unit_mateEquiv_symm _ _ _ M

/-- Ordinary reduction `M ↦ S ⊗_R M`, viewed as an `R`-module, commutes with exact inverse
image: the comparison `(h⁻¹S ⊗_{h⁻¹R} h^* M) ⟶ h^*(S ⊗_R M)` of restricted modules. -/
def pbcExtendRestrictPullback :
    proEtaleRingModulePullback h R ((adicTowerInverseImage h).obj R) (Iso.refl _) ⋙
        (pbcExtend ((adicTowerInverseImage h).map a) ⋙
          pbcRestrict ((adicTowerInverseImage h).map a)) ⟶
      (pbcExtend a ⋙ pbcRestrict a) ⋙
        proEtaleRingModulePullback h R ((adicTowerInverseImage h).obj R) (Iso.refl _) :=
  Functor.whiskerRight (pbcExtendPullback h a) (pbcRestrict ((adicTowerInverseImage h).map a)) ≫
    Functor.whiskerLeft (pbcExtend a) (inv (pbcRestrictPullback h a))

/-- The reduction comparison is invertible. -/
instance : IsIso (pbcExtendRestrictPullback h a) := by
  dsimp only [pbcExtendRestrictPullback]
  infer_instance

/-- The reduction comparison carries the scalar-extension unit of the inverse image to the
inverse image of the scalar-extension unit. -/
@[reassoc]
theorem pbcExtendRestrictPullback_unit (M : pbcModules T R) :
    (pbcScalarAdjunction ((adicTowerInverseImage h).map a)).unit.app _ ≫
        (pbcExtendRestrictPullback h a).app M =
      (proEtaleRingModulePullback h R ((adicTowerInverseImage h).obj R) (Iso.refl _)).map
        ((pbcScalarAdjunction a).unit.app M) := by
  simp only [pbcExtendRestrictPullback, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.comp_obj]
  rw [← Category.assoc, ← pbcExtendPullback_unit, Category.assoc, NatIso.isIso_inv_app,
    IsIso.hom_inv_id, Category.comp_id]

/-- Two maps out of the restriction of a scalar extension which both factor through the
restriction of maps of modules, followed by a common isomorphism, agree as soon as they agree
on the scalar-extension unit. -/
theorem pbcRestrict_ext_of_unit {Z' : Scheme.{u}} {R' S' : Sheaf (ProEt.topology Z')
    CommRingCat.{u + 1}} (a' : R' ⟶ S') {N : pbcModules Z' R'} {W : pbcModules Z' S'}
    {X : pbcModules Z' R'} (e : (pbcRestrict a').obj W ⟶ X) [IsIso e]
    (f g : (pbcExtend a').obj N ⟶ W)
    (hfg : (pbcScalarAdjunction a').unit.app N ≫ (pbcRestrict a').map f ≫ e =
      (pbcScalarAdjunction a').unit.app N ≫ (pbcRestrict a').map g ≫ e) :
    (pbcRestrict a').map f ≫ e = (pbcRestrict a').map g ≫ e := by
  have h₁ : (pbcScalarAdjunction a').unit.app N ≫ (pbcRestrict a').map f =
      (pbcScalarAdjunction a').unit.app N ≫ (pbcRestrict a').map g := by
    simpa only [← Category.assoc, cancel_mono] using hfg
  have h₂ : f = g := by
    apply ((pbcScalarAdjunction a').homEquiv N W).injective
    simpa only [Adjunction.homEquiv_unit] using h₁
  rw [h₂]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The reduction comparisons commute with the transition maps between two reductions along
`c : R ⟶ B₁` and `a = c ≫ q`, whenever these transitions are restrictions of maps of
`B₁`-modules followed by the compositor of restrictions and are compatible with the
scalar-extension units. -/
theorem pbcExtendRestrictPullback_transition {B₁ B₀ : Sheaf (ProEt.topology T)
    CommRingCat.{u + 1}} (c : R ⟶ B₁) (q : B₁ ⟶ B₀) (a : R ⟶ B₀) (hc : c ≫ q = a)
    (hc' : (adicTowerInverseImage h).map c ≫ (adicTowerInverseImage h).map q =
      (adicTowerInverseImage h).map a)
    (M : pbcModules T R)
    (s : (pbcRestrict c).obj ((pbcExtend c).obj M) ⟶ (pbcRestrict a).obj ((pbcExtend a).obj M))
    (t : (pbcExtend c).obj M ⟶ (pbcRestrict q).obj ((pbcExtend a).obj M))
    (hs : s = (pbcRestrict c).map t ≫ (pbcRestrictComp c q a hc).hom.app _)
    (hsu : (pbcScalarAdjunction c).unit.app M ≫ s = (pbcScalarAdjunction a).unit.app M)
    (s' : (pbcRestrict ((adicTowerInverseImage h).map c)).obj
        ((pbcExtend ((adicTowerInverseImage h).map c)).obj
          ((proEtaleRingModulePullback h R _ (Iso.refl _)).obj M)) ⟶
      (pbcRestrict ((adicTowerInverseImage h).map a)).obj
        ((pbcExtend ((adicTowerInverseImage h).map a)).obj
          ((proEtaleRingModulePullback h R _ (Iso.refl _)).obj M)))
    (t' : (pbcExtend ((adicTowerInverseImage h).map c)).obj
        ((proEtaleRingModulePullback h R _ (Iso.refl _)).obj M) ⟶
      (pbcRestrict ((adicTowerInverseImage h).map q)).obj
        ((pbcExtend ((adicTowerInverseImage h).map a)).obj
          ((proEtaleRingModulePullback h R _ (Iso.refl _)).obj M)))
    (hs' : s' = (pbcRestrict ((adicTowerInverseImage h).map c)).map t' ≫
      (pbcRestrictComp _ _ _ hc').hom.app _)
    (hsu' : (pbcScalarAdjunction ((adicTowerInverseImage h).map c)).unit.app _ ≫ s' =
      (pbcScalarAdjunction ((adicTowerInverseImage h).map a)).unit.app _) :
    s' ≫ (pbcExtendRestrictPullback h a).app M =
      (pbcExtendRestrictPullback h c).app M ≫
        (proEtaleRingModulePullback h R _ (Iso.refl _)).map s := by
  let F := proEtaleRingModulePullback h R ((adicTowerInverseImage h).obj R) (Iso.refl _)
  let F₁ := proEtaleRingModulePullback h B₁ ((adicTowerInverseImage h).obj B₁) (Iso.refl _)
  let E := (pbcExtend a).obj M
  let e := (pbcRestrictComp _ _ _ hc').hom.app
      ((proEtaleRingModulePullback h B₀ _ (Iso.refl _)).obj E) ≫
    inv ((pbcRestrictPullback h a).app E)
  have hcomp := scalarPullSquare_comp h c q a hc E
  have hR : s' ≫ (pbcExtendRestrictPullback h a).app M =
      (pbcRestrict ((adicTowerInverseImage h).map c)).map
        (t' ≫ (pbcRestrict ((adicTowerInverseImage h).map q)).map
          ((pbcExtendPullback h a).app M)) ≫ e := by
    simp only [hs', pbcExtendRestrictPullback, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, NatIso.isIso_inv_app, Category.assoc, Functor.map_comp, e]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact ((pbcRestrictComp _ _ _ hc').hom.naturality _).symm
  have hL : (pbcExtendRestrictPullback h c).app M ≫ F.map s =
      (pbcRestrict ((adicTowerInverseImage h).map c)).map
        ((pbcExtendPullback h c).app M ≫ F₁.map t ≫ (pbcRestrictPullback h q).app E) ≫ e := by
    have hn := (pbcRestrictPullback h c).naturality t
    simp only [Functor.comp_map] at hn
    have hn' : inv ((pbcRestrictPullback h c).app ((pbcExtend c).obj M)) ≫
        F.map ((pbcRestrict c).map t) =
        (pbcRestrict ((adicTowerInverseImage h).map c)).map (F₁.map t) ≫
          inv ((pbcRestrictPullback h c).app ((pbcRestrict q).obj E)) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    have hk : inv ((pbcRestrictPullback h c).app ((pbcRestrict q).obj E)) ≫
        F.map ((pbcRestrictComp c q a hc).hom.app E) =
        (pbcRestrict ((adicTowerInverseImage h).map c)).map
          ((pbcRestrictPullback h q).app E) ≫ e := by
      rw [IsIso.inv_comp_eq]
      simp only [e, ← Category.assoc]
      rw [IsIso.eq_comp_inv]
      exact hcomp
    simp only [hs, pbcExtendRestrictPullback, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, NatIso.isIso_inv_app, Category.assoc, Functor.map_comp]
    rw [reassoc_of% hn', hk]
  rw [hR, hL]
  apply pbcRestrict_ext_of_unit
  rw [← hR, ← hL, reassoc_of% hsu', pbcExtendRestrictPullback_unit,
    pbcExtendRestrictPullback_unit_assoc, ← F.map_comp, hsu]

end AlgebraicGeometry.Scheme
