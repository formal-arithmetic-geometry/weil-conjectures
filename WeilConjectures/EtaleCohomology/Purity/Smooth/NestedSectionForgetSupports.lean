/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ThomClassCupAdjoint
public import WeilConjectures.EtaleCohomology.Purity.Smooth.SectionInvariantComp
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeIdentity

/-!
# Forget-supports maps of closed immersions and the base change of classes

For a closed immersion `a : Z ⟶ X`, the counit `κ : La^* Ra_! ⟶ 𝟭` (through `Ra_! ≅ Ra_*`) is
invertible, and gives the *forget-supports map* `Ra^! Y ⟶ La^* Ra_! Ra^! Y ⟶ La^* Y`. This file
proves its compatibility with the tensor maps, with exceptional base change along cartesian
squares of closed immersions, and with the composition isomorphisms of a cartesian square
`j ≫ f = f_t ≫ t` of a closed immersion `t`. Since `Rt_!` is fully faithful, the forget-supports
map of `t` is invertible on objects supported on `B`, which gives a test for equality of maps into
`Rj^! Rf^! Rt_! Λ_B`.

As an application, for `f` smooth and a class `c : Λ_B ⟶ Rt^! M`, the class `Rf_t^! c`, read
through `Rf_t^! Rt^! ≅ Rj^! Rf^!`, is the class map of the base change of `c` along `f`
(`AlgebraicGeometry.Etale.classTensorMap_exceptionalBaseChangeClass`).

Finally, a purely formal statement about conjugate isomorphisms of adjunctions
(`CategoryTheory.Adjunction.conjugateIsoEquiv_inv_eq_of_nestedSections`) reduces the comparison
of the purity isomorphisms of nested sections to a coherence of the composition isomorphisms of
the left adjoints.

## Implementation details

The objects of the derived categories are built here without the instance
`SymmetricCategory.toBraidedCategory` at high priority: the statements then match the lemmas on
the projection formula and on `Ra_! ≅ Ra_*` syntactically, which avoids kernel comparisons of
components of these natural transformations at merely definitionally equal objects. The forget
supports maps are written with local notations, not definitions, for the same reason.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

set_option hygiene false in
/-- The counit `La^* Ra_! W ≅ La^* Ra_* W ⟶ W` of a closed immersion `a`. -/
local notation "κ(" a ", " W ")" =>
  (L((a)^*[ModuleCat.{u + 1} Λ])).map
      ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app W) ≫
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app W

attribute [local instance] isIso_derivedUpperStarLowerStarAdjunction_counit_of_isClosedImmersion

section Forget

variable {Z X : Scheme.{u}} (a : Z ⟶ X) [IsClosedImmersion a]

omit [Finite Λ] in
/-- The projection map of a closed immersion `a` is compatible with the counit. -/
lemma leftDerivedUpperStar_map_projectionMap_comp_lowerShriekUpperStarCounit
    (W : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((a)^*[ModuleCat.{u + 1} Λ])).map (((projectionMap (ModuleCat.{u + 1} Λ) a).app W).app N) ≫
        κ(a, (((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj W).obj
            ((L((a)^*[ModuleCat.{u + 1} Λ])).obj N))) =
      (leftDerivedUpperStarTensorIso _ a _ N).hom ≫ (κ(a, W)) ▷ _ := by
  have h₁ : (L((a)^*[ModuleCat.{u + 1} Λ])).map
        (((projectionMap (ModuleCat.{u + 1} Λ) a).app W).app N) ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app
          (((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj W).obj
            ((L((a)^*[ModuleCat.{u + 1} Λ])).obj N))) =
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app W ▷ N) ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) a).app W).app N) := by
    rw [← Functor.map_comp, ← Functor.map_comp,
      projectionMap_app_app_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar]
  have h₂ : (L((a)^*[ModuleCat.{u + 1} Λ])).map
        (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) a).app W).app N) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app
          (((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj W).obj
            ((L((a)^*[ModuleCat.{u + 1} Λ])).obj N)) =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) a).app
          ((R((a)_*[ModuleCat.{u + 1} Λ])).obj W)).app N ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app W ▷
          (L((a)^*[ModuleCat.{u + 1} Λ])).obj N := by
    rw [← derivedTensor_map_app]
    exact map_rightDerivedLowerStarProjectionMap_comp_counit (ModuleCat.{u + 1} Λ) a W N
  have h₃ := leftDerivedUpperStarTensorIso_hom_naturality_left a
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app W) N
  rw [derivedTensor_map_app, derivedTensor_map_app] at h₃
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← leftDerivedUpperStarTensorIso_hom,
    reassoc_of% h₃, ← comp_whiskerRight]


omit [Finite Λ] in
/-- Components of a natural transformation at equal objects are heterogeneously equal. -/
private lemma natTrans_app_heq {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (α : F ⟶ G)
    {Y Y' : C} (h : Y = Y') : HEq (α.app Y) (α.app Y') := by
  subst h
  rfl

omit [Finite Λ] in
/-- The projection map of a closed immersion `a` is compatible with the counit, with the tensor
product of `D(Z_ét)`. -/
lemma leftDerivedUpperStar_map_projectionMap_comp_lowerShriekUpperStarCounit_tensor
    (W : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((a)^*[ModuleCat.{u + 1} Λ])).map (((projectionMap (ModuleCat.{u + 1} Λ) a).app W).app N) ≫
        κ(a, W ⊗ (L((a)^*[ModuleCat.{u + 1} Λ])).obj N) =
      (leftDerivedUpperStarTensorIso _ a ((R(a)_![ModuleCat.{u + 1} Λ]).obj W) N).hom ≫
        (κ(a, W)) ▷ _ := by
  have hcong : (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app
      (W ⊗ (L((a)^*[ModuleCat.{u + 1} Λ])).obj N) =
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app
        (((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj W).obj
          ((L((a)^*[ModuleCat.{u + 1} Λ])).obj N)) :=
    eq_of_heq (natTrans_app_heq _ rfl)
  have hc : (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app
      (W ⊗ (L((a)^*[ModuleCat.{u + 1} Λ])).obj N) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app
        (((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj W).obj
          ((L((a)^*[ModuleCat.{u + 1} Λ])).obj N)) :=
    eq_of_heq (natTrans_app_heq _ rfl)
  rw [hcong, hc]
  exact leftDerivedUpperStar_map_projectionMap_comp_lowerShriekUpperStarCounit a W N

/-- The compactly supported base change of the square `𝟙 ≫ a = 𝟙 ≫ a` of a closed immersion `a` is
the counit `La^* Ra_! ⟶ 𝟭`, through `R(𝟙)_! ≅ 𝟭` and `L(𝟙)^* ≅ 𝟭`. -/
lemma rightDerivedLowerShriekBaseChangeMap_app_comp_eq_counit
    (sqa : IsPullback (𝟙 Z) (𝟙 Z) a a)
    (W : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekBaseChangeMap Λ sqa).app W ≫
        (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) Z).hom.app
          ((L((𝟙 Z)^*[ModuleCat.{u + 1} Λ])).obj W) ≫
        (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) Z).hom.app W =
      κ(a, W) := by
  have hI : rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) Z =
      rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (𝟙 Z) ≪≫
        rightDerivedLowerStarIdNatIso Λ Z := rfl
  have h₁ := derivedUpperStar_map_derivedBaseChangeMap_app_counit (ModuleCat.{u + 1} Λ)
    sqa.toCommSq W
  rw [derivedUpperStarLowerStarAdjunction_id_counit_app,
    derivedSquareUpperStarIso_hom_app_eq _ sqa.toCommSq (𝟙 Z ≫ a) rfl, Iso.inv_hom_id_app,
    Category.id_comp]
    at h₁
  have h₂ := (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) Z).hom.naturality
    ((derivedBaseChangeMap (ModuleCat.{u + 1} Λ) sqa.toCommSq).app W)
  have h₃ := (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) Z).hom.naturality
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app W)
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.id_map] at h₂ h₃
  rw [hI, Iso.trans_hom, NatTrans.comp_app]
  simp only [Category.assoc]
  rw [reassoc_of% (rightDerivedLowerShriekBaseChangeMap_app_comp_lowerStarIso sqa W)]
  congr 1
  rw [← cancel_epi ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) Z).hom.app _), ← reassoc_of% h₂,
    reassoc_of% h₁, h₃]

end Forget

set_option hygiene false in
/-- The inverse `W ⟶ La^* Ra_! W` of `κ(a, W)`. -/
local notation "κi(" a ", " W ")" =>
  inv ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app W) ≫
    (L((a)^*[ModuleCat.{u + 1} Λ])).map
      ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).inv.app W)

set_option hygiene false in
/-- The forget-supports map `Ra^! Y ⟶ La^* Y` of a closed immersion `a`. -/
local notation "fgt(" a ", " Y ")" =>
  κi(a, (R(a)^![Λ]).obj Y) ≫
    (L((a)^*[ModuleCat.{u + 1} Λ])).map ((rightDerivedUpperShriekAdjunction Λ a).counit.app Y)

section Forget₂

variable {Z X : Scheme.{u}} (a : Z ⟶ X) [IsClosedImmersion a]

omit [Finite Λ] in
@[reassoc]
lemma lowerShriekUpperStarCounit_hom_inv_id
    (W : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app W) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app W ≫
      inv ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app W) ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).inv.app W) =
      𝟙 _ := by
  rw [IsIso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id]

omit [Finite Λ] in
@[reassoc]
lemma lowerShriekUpperStarCounit_inv_hom_id
    (W : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    inv ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app W) ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).inv.app W) ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app W) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app W = 𝟙 _ := by
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, IsIso.inv_hom_id]

omit [Finite Λ] in
/-- Naturality of `κi`. -/
@[reassoc]
lemma lowerShriekUpperStarCounitInv_naturality
    {W W' : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (φ : W ⟶ W') :
    φ ≫ κi(a, W') = κi(a, W) ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map ((R(a)_![ModuleCat.{u + 1} Λ]).map φ) := by
  rw [← cancel_mono (κ(a, W'))]
  simp only [Category.assoc]
  rw [leftDerivedUpperStar_map_rightDerivedLowerShriek_map_comp_counit,
    lowerShriekUpperStarCounit_inv_hom_id]
  dsimp only [Functor.id_obj]
  simp only [Category.assoc, Category.comp_id]
  rw [lowerShriekUpperStarCounit_inv_hom_id_assoc]

end Forget₂

section BaseChange

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  [IsClosedImmersion f] [IsClosedImmersion f'] (sq : IsPullback g' f' f g)

/-- The compactly supported base change of a cartesian square of closed immersions is compatible
with the counits `κ`. -/
lemma leftDerivedUpperStar_map_rightDerivedLowerShriekBaseChangeMap_comp_counit
    (W : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((f')^*[ModuleCat.{u + 1} Λ])).map ((rightDerivedLowerShriekBaseChangeMap Λ sq).app W) ≫
        κ(f', (L((g')^*[ModuleCat.{u + 1} Λ])).obj W) =
      (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.toCommSq).hom.app
          ((R(f)_![ModuleCat.{u + 1} Λ]).obj W) ≫
        (L((g')^*[ModuleCat.{u + 1} Λ])).map (κ(f, W)) := by
  have h₁ := derivedUpperStar_map_derivedBaseChangeMap_app_counit (ModuleCat.{u + 1} Λ)
    sq.toCommSq W
  have h₂ := (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.toCommSq).hom.naturality
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app W)
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₂
  rw [← Functor.map_comp_assoc, rightDerivedLowerShriekBaseChangeMap_app_comp_lowerStarIso,
    Functor.map_comp_assoc, h₁, reassoc_of% h₂, Functor.map_comp]

end BaseChange

section ForgetTensor

variable {Z X : Scheme.{u}} (a : Z ⟶ X) [IsClosedImmersion a]

/-- Naturality of the forget-supports map. -/
@[reassoc]
lemma forgetSupports_naturality
    {Y Y' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (φ : Y ⟶ Y') :
    (R(a)^![Λ]).map φ ≫ fgt(a, Y') = fgt(a, Y) ≫ (L((a)^*[ModuleCat.{u + 1} Λ])).map φ := by
  have hε := (rightDerivedUpperShriekAdjunction Λ a).counit.naturality φ
  dsimp only [Functor.comp_map, Functor.id_map] at hε
  simp only [Category.assoc]
  rw [lowerShriekUpperStarCounitInv_naturality_assoc, ← Functor.map_comp, hε, Functor.map_comp]


/-- The forget-supports map of a closed immersion is compatible with the tensor maps. -/
lemma rightDerivedUpperShriekTensorMap_comp_forgetSupports
    (M N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    rightDerivedUpperShriekTensorMap a M N ≫ fgt(a, M ⊗ N) ≫
        (leftDerivedUpperStarTensorIso _ a M N).hom =
      fgt(a, M) ▷ (L((a)^*[ModuleCat.{u + 1} Λ])).obj N := by
  have h₁ := Adjunction.map_projectionTensorMap_comp_counit (rightDerivedUpperShriekAdjunction Λ a)
    (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) a).app M).app N) M N
  have h₂ := leftDerivedUpperStar_map_projectionMap_comp_lowerShriekUpperStarCounit_tensor a
    ((R(a)^![Λ]).obj M) N
  have h₃ := leftDerivedUpperStarTensorIso_hom_naturality_left a
    ((rightDerivedUpperShriekAdjunction Λ a).counit.app M) N
  rw [derivedTensor_map_app, derivedTensor_map_app] at h₃
  dsimp only [Functor.id_obj, Functor.comp_obj] at h₃
  have h₁' : (L((a)^*[ModuleCat.{u + 1} Λ])).map
        ((R(a)_![ModuleCat.{u + 1} Λ]).map (rightDerivedUpperShriekTensorMap a M N)) ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ a).counit.app (M ⊗ N)) =
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        (inv (((projectionMap (ModuleCat.{u + 1} Λ) a).app ((R(a)^![Λ]).obj M)).app N)) ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ a).counit.app M ▷ N) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ h₁
  have e : (L((a)^*[ModuleCat.{u + 1} Λ])).map
        (inv (((projectionMap (ModuleCat.{u + 1} Λ) a).app ((R(a)^![Λ]).obj M)).app N)) ≫
      (leftDerivedUpperStarTensorIso _ a ((R(a)_![ModuleCat.{u + 1} Λ]).obj ((R(a)^![Λ]).obj M))
        N).hom =
      (κ(a, (R(a)^![Λ]).obj M ⊗ (L((a)^*[ModuleCat.{u + 1} Λ])).obj N)) ≫
        κi(a, (R(a)^![Λ]).obj M) ▷ (L((a)^*[ModuleCat.{u + 1} Λ])).obj N := by
    rw [← cancel_epi ((L((a)^*[ModuleCat.{u + 1} Λ])).map
      (((projectionMap (ModuleCat.{u + 1} Λ) a).app ((R(a)^![Λ]).obj M)).app N)),
      ← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [Category.assoc]
    rw [reassoc_of% h₂, ← comp_whiskerRight]
    simp only [Category.assoc, lowerShriekUpperStarCounit_hom_inv_id, id_whiskerRight]
    exact (Category.comp_id _).symm
  simp only [Category.assoc]
  rw [lowerShriekUpperStarCounitInv_naturality_assoc, reassoc_of% h₁', h₃, reassoc_of% e]
  simp only [Category.assoc, lowerShriekUpperStarCounit_inv_hom_id_assoc, comp_whiskerRight]

end ForgetTensor


section BaseChangeForget

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  [IsClosedImmersion f] [IsClosedImmersion f'] (sq : IsPullback g' f' f g)

/-- The inverse form of
`AlgebraicGeometry.Etale.leftDerivedUpperStar_map_rightDerivedLowerShriekBaseChangeMap_comp_counit`.
-/
lemma lowerShriekUpperStarCounitInv_comp_leftDerivedUpperStar_map_inv_baseChangeMap
    (W : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
    κi(f', (L((g')^*[ModuleCat.{u + 1} Λ])).obj W) ≫
        (L((f')^*[ModuleCat.{u + 1} Λ])).map
          ((inv (rightDerivedLowerShriekBaseChangeMap Λ sq)).app W) =
      (L((g')^*[ModuleCat.{u + 1} Λ])).map (κi(f, W)) ≫
        (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.toCommSq).inv.app
          ((R(f)_![ModuleCat.{u + 1} Λ]).obj W) := by
  intro
  have h := leftDerivedUpperStar_map_rightDerivedLowerShriekBaseChangeMap_comp_counit sq W
  rw [← cancel_mono
    ((L((f')^*[ModuleCat.{u + 1} Λ])).map ((rightDerivedLowerShriekBaseChangeMap Λ sq).app W)),
    ← cancel_mono (κ(f', (L((g')^*[ModuleCat.{u + 1} Λ])).obj W))]
  simp only [Category.assoc]
  rw [NatIso.isIso_inv_app, ← Functor.map_comp_assoc (L((f')^*[ModuleCat.{u + 1} Λ]))
    (inv ((rightDerivedLowerShriekBaseChangeMap Λ sq).app W)), IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, lowerShriekUpperStarCounit_inv_hom_id, h,
    Iso.inv_hom_id_app_assoc, ← Functor.map_comp]
  simp only [Category.assoc, lowerShriekUpperStarCounit_inv_hom_id, CategoryTheory.Functor.map_id]
  rfl


/-- The exceptional base change map of a cartesian square of closed immersions is compatible with
the forget-supports maps. -/
lemma rightDerivedUpperShriekBaseChangeMap_app_comp_forgetSupports
    (N : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekBaseChangeMap Λ sq).app N ≫
        fgt(f', (L((g)^*[ModuleCat.{u + 1} Λ])).obj N) =
      (L((g')^*[ModuleCat.{u + 1} Λ])).map (fgt(f, N)) ≫
        (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.toCommSq).inv.app N := by
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  have hm : (R(f')_![ModuleCat.{u + 1} Λ]).map ((rightDerivedUpperShriekBaseChangeMap Λ sq).app N) ≫
      (rightDerivedUpperShriekAdjunction Λ f').counit.app ((L((g)^*[ModuleCat.{u + 1} Λ])).obj N) =
      (inv (rightDerivedLowerShriekBaseChangeMap Λ sq)).app ((R(f)^![Λ]).obj N) ≫
        (L((g)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedUpperShriekAdjunction Λ f).counit.app N) :=
    mateEquiv_counit (rightDerivedUpperShriekAdjunction Λ f)
      (rightDerivedUpperShriekAdjunction Λ f') (inv (rightDerivedLowerShriekBaseChangeMap Λ sq)) N
  have h := lowerShriekUpperStarCounitInv_comp_leftDerivedUpperStar_map_inv_baseChangeMap sq
    ((R(f)^![Λ]).obj N)
  have hn := (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.toCommSq).inv.naturality
    ((rightDerivedUpperShriekAdjunction Λ f).counit.app N)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hn
  have hBC := lowerShriekUpperStarCounitInv_naturality f'
    (W := (L((g')^*[ModuleCat.{u + 1} Λ])).obj ((R(f)^![Λ]).obj N))
    (W' := (R(f')^![Λ]).obj ((L((g)^*[ModuleCat.{u + 1} Λ])).obj N))
    ((rightDerivedUpperShriekBaseChangeMap Λ sq).app N)
  simp only [Category.assoc]
  rw [reassoc_of% hBC, ← Functor.map_comp, hm, Functor.map_comp]
  simp only [Category.assoc] at h
  rw [reassoc_of% h, ← hn]
  simp only [Functor.map_comp, Category.assoc]

end BaseChangeForget


section CompIsoUnit

omit [Finite Λ] in
/-- The congruence isomorphisms of `R_!` along `h` and `h.symm` are inverse. -/
@[reassoc]
lemma rightDerivedLowerShriekCongrIso_symm_hom_app_comp_hom_app {X Y : Scheme.{u}}
    {f f' : X ⟶ Y} [HasCompactification f] [HasCompactification f'] (h : f = f')
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCongrIso Λ h.symm).hom.app K ≫
      (rightDerivedLowerShriekCongrIso Λ h).hom.app K = 𝟙 _ := by
  subst h
  simp only [rightDerivedLowerShriekCongrIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]

/-- The composition isomorphism along `f ≫ g = h` is the congruence isomorphism followed by the
composition isomorphism of `f ≫ g`. -/
lemma rightDerivedLowerShriekCompIsoOfEq_hom_app_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (w : f ≫ g = h) [HasCompactification f] [HasCompactification g]
    [HasCompactification h] [QuasiCompact h] [HasCompactification (f ≫ g)]
    [QuasiCompact (f ≫ g)]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIsoOfEq Λ f g h w).hom.app K =
      (rightDerivedLowerShriekCongrIso Λ w.symm).hom.app K ≫
        (rightDerivedLowerShriekCompIso Λ f g).hom.app K := by
  subst w
  simp only [rightDerivedLowerShriekCompIsoOfEq, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, rightDerivedLowerShriekCongrIso_refl, NatTrans.id_app]

/-- The left unit law of `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIsoOfEq`. -/
@[reassoc]
lemma rightDerivedLowerShriekCompIsoOfEq_id_left_hom_app {X Y : Scheme.{u}} (b : X ⟶ Y)
    [HasCompactification b] [QuasiCompact b]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIsoOfEq Λ (𝟙 X) b b (Category.id_comp b)).hom.app K ≫
        (R(b)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X).hom.app K) = 𝟙 _ := by
  have : HasCompactification (𝟙 X ≫ b) := .of_eq (Category.id_comp b).symm
  have : QuasiCompact (𝟙 X ≫ b) := by rw [Category.id_comp]; infer_instance
  rw [rightDerivedLowerShriekCompIsoOfEq_hom_app_eq, Category.assoc,
    rightDerivedLowerShriekCompIso_id_left_hom_app,
    rightDerivedLowerShriekCongrIso_symm_hom_app_comp_hom_app]

/-- The right unit law of `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIsoOfEq`. -/
@[reassoc]
lemma rightDerivedLowerShriekCompIsoOfEq_id_right_hom_app {X Y : Scheme.{u}} (a : X ⟶ Y)
    [HasCompactification a] [QuasiCompact a]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIsoOfEq Λ a (𝟙 Y) a (Category.comp_id a)).hom.app K ≫
        (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) Y).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) = 𝟙 _ := by
  have : HasCompactification (a ≫ 𝟙 Y) := .of_eq (Category.comp_id a).symm
  have : QuasiCompact (a ≫ 𝟙 Y) := by rw [Category.comp_id]; infer_instance
  rw [rightDerivedLowerShriekCompIsoOfEq_hom_app_eq, Category.assoc,
    rightDerivedLowerShriekCompIso_id_right_hom_app,
    rightDerivedLowerShriekCongrIso_symm_hom_app_comp_hom_app]

/-- **Associativity of `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIsoOfEq`**: for
`u₁ ≫ a' = a`, `u₂ ≫ a'' = a'`, `u₁ ≫ u₂ = v` and `v ≫ a'' = a`, the two isomorphisms
`Ra_! ≅ Ra''_!(Ru₂_!(Ru₁_! -))` agree. -/
@[reassoc]
lemma rightDerivedLowerShriekCompIsoOfEq_assoc_hom_app {X Y Z T : Scheme.{u}} (u₁ : X ⟶ Y)
    (u₂ : Y ⟶ Z) (a'' : Z ⟶ T) (a' : Y ⟶ T) (a : X ⟶ T) (v : X ⟶ Z) (h₁ : u₁ ≫ a' = a)
    (h₂ : u₂ ≫ a'' = a') (h₃ : u₁ ≫ u₂ = v) (h₄ : v ≫ a'' = a) [HasCompactification u₁]
    [HasCompactification u₂] [HasCompactification a''] [HasCompactification a']
    [HasCompactification a] [HasCompactification v] [QuasiCompact u₁] [QuasiCompact u₂]
    [QuasiCompact a'']
    (P : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    haveI : QuasiCompact a := by rw [← h₁, ← h₂]; infer_instance
    haveI : QuasiCompact a' := by rw [← h₂]; infer_instance
    haveI : QuasiCompact v := by rw [← h₃]; infer_instance
    (rightDerivedLowerShriekCompIsoOfEq Λ v a'' a h₄).hom.app P ≫
        (R(a'')_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekCompIsoOfEq Λ u₁ u₂ v h₃).hom.app P) =
      (rightDerivedLowerShriekCompIsoOfEq Λ u₁ a' a h₁).hom.app P ≫
        (rightDerivedLowerShriekCompIsoOfEq Λ u₂ a'' a' h₂).hom.app
          ((R(u₁)_![ModuleCat.{u + 1} Λ]).obj P) := by
  subst h₁ h₂ h₃
  have : HasCompactification ((u₁ ≫ u₂) ≫ a'') := .of_eq h₄.symm
  have h := rightDerivedLowerShriekCompIso_congr_assoc_app Λ u₁ u₂ rfl rfl h₄ P
  simp only [rightDerivedLowerShriekCongrIso_refl, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp] at h
  simp only [rightDerivedLowerShriekCompIsoOfEq_hom_app_eq, rightDerivedLowerShriekCongrIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  erw [Category.id_comp, Category.id_comp] at h
  exact h

end CompIsoUnit


section PasteVert

variable {Pt P B Q : Scheme.{u}} {j : Pt ⟶ P} {ft : Pt ⟶ B} {f : P ⟶ Q} {t : B ⟶ Q}
  [IsClosedImmersion j] [IsClosedImmersion t] [HasCompactification f] [HasCompactification ft]
  [QuasiCompact ft] (sq : IsPullback j ft f t) (h₀ : Pt ⟶ Q) [HasCompactification h₀]
  [QuasiCompact h₀] (w₁ : j ≫ f = h₀) (w₂ : ft ≫ t = h₀)

/-- The compactly supported base change of a cartesian square `j ≫ f = f_t ≫ t` of a closed
immersion `t`, followed by the counit of the base change `j` of `t`, is the counit of `t`, through
the composition isomorphisms `Rf_! Rj_! ≅ Rh_! ≅ Rt_! Rf_{t!}`. -/
lemma rightDerivedLowerShriekBaseChangeMap_app_comp_map_counit
    (X : DerivedCategory (Sheaf Pt.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((t)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekCompIsoOfEq Λ j f h₀ w₁).inv.app X) ≫
      (L((t)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekCompIsoOfEq Λ ft t h₀ w₂).hom.app X) ≫
      κ(t, (R(ft)_![ModuleCat.{u + 1} Λ]).obj X) =
    (rightDerivedLowerShriekBaseChangeMap Λ sq).app ((R(j)_![ModuleCat.{u + 1} Λ]).obj X) ≫
      (R(ft)_![ModuleCat.{u + 1} Λ]).map (κ(j, X)) := by
  have : HasCompactification (j ≫ f) := .of_eq w₁.symm
  have : QuasiCompact (j ≫ f) := by rw [w₁]; infer_instance
  have : HasCompactification (ft ≫ t) := .of_eq w₂.symm
  have : QuasiCompact (ft ≫ t) := by rw [w₂]; infer_instance
  have : HasCompactification (𝟙 Pt ≫ ft) := .of_eq (Category.id_comp ft).symm
  have : HasCompactification (ft ≫ 𝟙 B) := .of_eq (Category.comp_id ft).symm
  have sqj : IsPullback (𝟙 Pt) (𝟙 Pt) j j := IsKernelPair.id_of_mono j
  have sqt : IsPullback (𝟙 B) (𝟙 B) t t := IsKernelPair.id_of_mono t
  have vid : IsPullback (𝟙 Pt) ft ft (𝟙 B) := IsPullback.id_horiz ft
  have sq₁ := sqj.paste_vert sq
  have sq₂ := vid.paste_vert sqt
  have S₀ : IsPullback (𝟙 Pt) ft h₀ t := by
    rw [← w₂]
    simpa using sq₂
  have E₁ := (exchangeCompCompatible_of_eq (Λ := Λ) w₁ (Category.id_comp ft) sqj sq S₀ sq₁
    (exchangeCompCompatible_of_paste_vert sqj sq sq₁)).comp X
  have E₂ := (exchangeCompCompatible_of_eq (Λ := Λ) w₂ (Category.comp_id ft) vid sqt S₀ sq₂
    (exchangeCompCompatible_of_paste_vert vid sqt sq₂)).comp X
  have G₁ := rightDerivedLowerShriekBaseChangeMap_app_comp_eq_counit j sqj X
  have G₂ := rightDerivedLowerShriekBaseChangeMap_app_comp_eq_counit t sqt
    ((R(ft)_![ModuleCat.{u + 1} Λ]).obj X)
  have N₁ := rightDerivedLowerShriekCompIsoOfEq_id_left_hom_app (Λ := Λ) ft
    ((L((𝟙 Pt)^*[ModuleCat.{u + 1} Λ])).obj X)
  have N₂ := rightDerivedLowerShriekCompIsoOfEq_id_right_hom_app (Λ := Λ) ft
    ((L((𝟙 Pt)^*[ModuleCat.{u + 1} Λ])).obj X)
  have N₃ := leftDerivedUpperStarId_inv_app_comp_rightDerivedLowerShriekBaseChangeMap_app Λ vid X
  have hI := (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B).hom.naturality
    (X := (L((𝟙 B)^*[ModuleCat.{u + 1} Λ])).obj ((R(ft)_![ModuleCat.{u + 1} Λ]).obj X))
    (Y := (R(ft)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 Pt)^*[ModuleCat.{u + 1} Λ])).obj X))
    ((rightDerivedLowerShriekBaseChangeMap Λ vid).app X)
  dsimp only [Functor.id_map] at hI
  have N₂' : (rightDerivedLowerShriekCompIsoOfEq Λ ft (𝟙 B) ft (Category.comp_id ft)).hom.app
      ((L((𝟙 Pt)^*[ModuleCat.{u + 1} Λ])).obj X) =
      (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B).inv.app
        ((R(ft)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 Pt)^*[ModuleCat.{u + 1} Λ])).obj X)) := by
    rw [← cancel_mono ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B).hom.app
      ((R(ft)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 Pt)^*[ModuleCat.{u + 1} Λ])).obj X))), N₂,
      Iso.inv_hom_id_app]
    rfl
  have G₂' : (rightDerivedLowerShriekBaseChangeMap Λ sqt).app
      ((R(ft)_![ModuleCat.{u + 1} Λ]).obj X) ≫
      (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B).hom.app
        ((L((𝟙 B)^*[ModuleCat.{u + 1} Λ])).obj ((R(ft)_![ModuleCat.{u + 1} Λ]).obj X)) =
      κ(t, (R(ft)_![ModuleCat.{u + 1} Λ]).obj X) ≫
        (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) B).inv.app
          ((R(ft)_![ModuleCat.{u + 1} Λ]).obj X) := by
    rw [← G₂]
    simp only [Category.assoc, Iso.hom_inv_id_app, Functor.id_obj, Category.comp_id]
  have hΦ : (rightDerivedLowerShriekBaseChangeMap Λ S₀).app X =
      (L((t)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekCompIsoOfEq Λ ft t h₀ w₂).hom.app X) ≫
      κ(t, (R(ft)_![ModuleCat.{u + 1} Λ]).obj X) ≫
      (R(ft)_![ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) Pt).inv.app X) := by
    rw [← cancel_mono ((rightDerivedLowerShriekCompIsoOfEq Λ ft (𝟙 B) ft
      (Category.comp_id ft)).hom.app ((L((𝟙 Pt)^*[ModuleCat.{u + 1} Λ])).obj X)), ← E₂, N₂',
      ← cancel_mono ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B).hom.app
        ((R(ft)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 Pt)^*[ModuleCat.{u + 1} Λ])).obj X)))]
    simp only [Category.assoc, Iso.inv_hom_id_app, Functor.id_obj, Category.comp_id]
    rw [hI, reassoc_of% G₂', N₃]
  have E₁' : (rightDerivedLowerShriekBaseChangeMap Λ sq).app ((R(j)_![ModuleCat.{u + 1} Λ]).obj X) ≫
      (R(ft)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekBaseChangeMap Λ sqj).app X) =
      (L((t)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekCompIsoOfEq Λ j f h₀ w₁).inv.app X) ≫
      (rightDerivedLowerShriekBaseChangeMap Λ S₀).app X ≫
      (rightDerivedLowerShriekCompIsoOfEq Λ (𝟙 Pt) ft ft (Category.id_comp ft)).hom.app
        ((L((𝟙 Pt)^*[ModuleCat.{u + 1} Λ])).obj X) := by
    rw [← E₁, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [← G₁, Functor.map_comp, Functor.map_comp, reassoc_of% E₁', reassoc_of% N₁, hΦ]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, Functor.id_obj,
    CategoryTheory.Functor.map_id, Category.comp_id]


/-- The inverse form of
`AlgebraicGeometry.Etale.rightDerivedLowerShriekBaseChangeMap_app_comp_map_counit`.
-/
lemma map_lowerShriekUpperStarCounitInv_comp_inv_baseChangeMap
    (X : DerivedCategory (Sheaf Pt.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
    (R(ft)_![ModuleCat.{u + 1} Λ]).map (κi(j, X)) ≫
        (inv (rightDerivedLowerShriekBaseChangeMap Λ sq)).app
          ((R(j)_![ModuleCat.{u + 1} Λ]).obj X) =
      κi(t, (R(ft)_![ModuleCat.{u + 1} Λ]).obj X) ≫
        (L((t)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekCompIsoOfEq Λ ft t h₀ w₂).inv.app X) ≫
        (L((t)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekCompIsoOfEq Λ j f h₀ w₁).hom.app X) := by
  intro
  have h := rightDerivedLowerShriekBaseChangeMap_app_comp_map_counit sq h₀ w₁ w₂ X
  rw [← cancel_mono ((rightDerivedLowerShriekBaseChangeMap Λ sq).app
    ((R(j)_![ModuleCat.{u + 1} Λ]).obj X)), Category.assoc, NatIso.isIso_inv_app, IsIso.inv_hom_id,
    Category.comp_id, ← cancel_mono ((R(ft)_![ModuleCat.{u + 1} Λ]).map (κ(j, X)))]
  conv_lhs =>
    rw [← Functor.map_comp]
    simp only [Category.assoc, lowerShriekUpperStarCounit_inv_hom_id]
  simp only [Category.assoc]
  rw [← h, ← Functor.map_comp_assoc (L((t)^*[ModuleCat.{u + 1} Λ]))
    ((rightDerivedLowerShriekCompIsoOfEq Λ j f h₀ w₁).hom.app X), Iso.hom_inv_id_app]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Functor.map_comp_assoc (L((t)^*[ModuleCat.{u + 1} Λ]))
    ((rightDerivedLowerShriekCompIsoOfEq Λ ft t h₀ w₂).inv.app X), Iso.inv_hom_id_app]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Functor.id_obj]
  rw [lowerShriekUpperStarCounit_inv_hom_id]
  rfl


-- unfolding `rightDerivedUpperShriekIsoCompOfEq` against `Adjunction.rightAdjointUniq` (deep)
omit [QuasiCompact ft] in
set_option maxRecDepth 4000 in
/-- The counits of `R_!` along the two factorizations `j ≫ f = h₀ = f_t ≫ t` are compatible with
the composition isomorphisms of `R_!` and `R^!`. -/
lemma rightDerivedLowerShriekCompIsoOfEq_counit_coherence
    (K : DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIsoOfEq Λ ft t h₀ w₂).inv.app
        ((R(j)^![Λ]).obj ((R(f)^![Λ]).obj K)) ≫
      (rightDerivedLowerShriekCompIsoOfEq Λ j f h₀ w₁).hom.app
        ((R(j)^![Λ]).obj ((R(f)^![Λ]).obj K)) ≫
      (R(f)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekAdjunction Λ j).counit.app ((R(f)^![Λ]).obj K)) ≫
      (rightDerivedUpperShriekAdjunction Λ f).counit.app K =
    (R(t)_![ModuleCat.{u + 1} Λ]).map ((R(ft)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekIsoCompOfEq j f h₀ w₁).inv.app K ≫
          (rightDerivedUpperShriekIsoCompOfEq ft t h₀ w₂).hom.app K)) ≫
      (R(t)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekAdjunction Λ ft).counit.app ((R(t)^![Λ]).obj K)) ≫
      (rightDerivedUpperShriekAdjunction Λ t).counit.app K := by
  have CU₁ : (R(f)_![ModuleCat.{u + 1} Λ]).map ((R(j)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekIsoCompOfEq j f h₀ w₁).hom.app K)) ≫
      (R(f)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekAdjunction Λ j).counit.app ((R(f)^![Λ]).obj K)) ≫
      (rightDerivedUpperShriekAdjunction Λ f).counit.app K =
      (rightDerivedLowerShriekCompIsoOfEq Λ j f h₀ w₁).inv.app ((R(h₀)^![Λ]).obj K) ≫
        (rightDerivedUpperShriekAdjunction Λ h₀).counit.app K :=
    Adjunction.rightAdjointUniq_ofNatIsoLeft_comp_counit _ _ _ _ K
  have CU₂ : (R(t)_![ModuleCat.{u + 1} Λ]).map ((R(ft)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekIsoCompOfEq ft t h₀ w₂).hom.app K)) ≫
      (R(t)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekAdjunction Λ ft).counit.app ((R(t)^![Λ]).obj K)) ≫
      (rightDerivedUpperShriekAdjunction Λ t).counit.app K =
      (rightDerivedLowerShriekCompIsoOfEq Λ ft t h₀ w₂).inv.app ((R(h₀)^![Λ]).obj K) ≫
        (rightDerivedUpperShriekAdjunction Λ h₀).counit.app K :=
    Adjunction.rightAdjointUniq_ofNatIsoLeft_comp_counit _ _ _ _ K
  have n₁ := (rightDerivedLowerShriekCompIsoOfEq Λ j f h₀ w₁).hom.naturality
    (X := (R(j)^![Λ]).obj ((R(f)^![Λ]).obj K)) (Y := (R(h₀)^![Λ]).obj K)
    ((rightDerivedUpperShriekIsoCompOfEq j f h₀ w₁).inv.app K)
  have n₂ := (rightDerivedLowerShriekCompIsoOfEq Λ ft t h₀ w₂).inv.naturality
    (X := (R(j)^![Λ]).obj ((R(f)^![Λ]).obj K)) (Y := (R(h₀)^![Λ]).obj K)
    ((rightDerivedUpperShriekIsoCompOfEq j f h₀ w₁).inv.app K)
  dsimp only [Functor.comp_map] at n₁ n₂
  have h₁ : (R(f)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekAdjunction Λ j).counit.app ((R(f)^![Λ]).obj K)) ≫
      (rightDerivedUpperShriekAdjunction Λ f).counit.app K =
      (R(f)_![ModuleCat.{u + 1} Λ]).map ((R(j)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekIsoCompOfEq j f h₀ w₁).inv.app K)) ≫
      (rightDerivedLowerShriekCompIsoOfEq Λ j f h₀ w₁).inv.app ((R(h₀)^![Λ]).obj K) ≫
        (rightDerivedUpperShriekAdjunction Λ h₀).counit.app K := by
    rw [← CU₁, ← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Functor.comp_obj]
  rw [h₁, ← reassoc_of% n₁, Iso.hom_inv_id_app_assoc, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [CU₂, reassoc_of% n₂]


/-- The forget-supports map of the base change `j` of `t`, followed by the exceptional base change
map of the square `j ≫ f = f_t ≫ t`, is `Rf_t^!` of the forget-supports map of `t`, through the
composition isomorphisms `Rj^! Rf^! ≅ Rh₀^! ≅ Rf_t^! Rt^!`. -/
lemma forgetSupports_comp_rightDerivedUpperShriekBaseChangeMap
    (K : DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    fgt(j, (R(f)^![Λ]).obj K) ≫ (rightDerivedUpperShriekBaseChangeMap Λ sq).app K =
      (rightDerivedUpperShriekIsoCompOfEq j f h₀ w₁).inv.app K ≫
        (rightDerivedUpperShriekIsoCompOfEq ft t h₀ w₂).hom.app K ≫
        (R(ft)^![Λ]).map (fgt(t, K)) := by
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  apply Adjunction.ext_of_comp_counit (adj := rightDerivedUpperShriekAdjunction Λ ft)
  have hm : (R(ft)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedUpperShriekBaseChangeMap Λ sq).app K) ≫
      (rightDerivedUpperShriekAdjunction Λ ft).counit.app ((L((t)^*[ModuleCat.{u + 1} Λ])).obj K) =
      (inv (rightDerivedLowerShriekBaseChangeMap Λ sq)).app ((R(f)^![Λ]).obj K) ≫
        (L((t)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedUpperShriekAdjunction Λ f).counit.app K) :=
    mateEquiv_counit (rightDerivedUpperShriekAdjunction Λ f)
      (rightDerivedUpperShriekAdjunction Λ ft) (inv (rightDerivedLowerShriekBaseChangeMap Λ sq)) K
  have hn := (inv (rightDerivedLowerShriekBaseChangeMap Λ sq)).naturality
    (X := (R(j)_![ModuleCat.{u + 1} Λ]).obj ((R(j)^![Λ]).obj ((R(f)^![Λ]).obj K)))
    (Y := (R(f)^![Λ]).obj K)
    ((rightDerivedUpperShriekAdjunction Λ j).counit.app ((R(f)^![Λ]).obj K))
  dsimp only [Functor.comp_map] at hn
  have h₄ := map_lowerShriekUpperStarCounitInv_comp_inv_baseChangeMap sq h₀ w₁ w₂
    ((R(j)^![Λ]).obj ((R(f)^![Λ]).obj K))
  rw [Functor.map_comp, Category.assoc, hm, Functor.map_comp, Category.assoc, reassoc_of% hn,
    reassoc_of% h₄]
  have hε := (rightDerivedUpperShriekAdjunction Λ ft).counit.naturality
    (X := (R(t)^![Λ]).obj K) (Y := (L((t)^*[ModuleCat.{u + 1} Λ])).obj K) (fgt(t, K))
  dsimp only [Functor.comp_map, Functor.id_map] at hε
  have hκ₁ := lowerShriekUpperStarCounitInv_naturality t
    (W := (R(ft)_![ModuleCat.{u + 1} Λ]).obj ((R(ft)^![Λ]).obj ((R(t)^![Λ]).obj K)))
    (W' := (R(t)^![Λ]).obj K)
    ((rightDerivedUpperShriekAdjunction Λ ft).counit.app ((R(t)^![Λ]).obj K))
  have hκ₂ := lowerShriekUpperStarCounitInv_naturality t
    (W := (R(ft)_![ModuleCat.{u + 1} Λ]).obj ((R(j)^![Λ]).obj ((R(f)^![Λ]).obj K)))
    (W' := (R(ft)_![ModuleCat.{u + 1} Λ]).obj ((R(ft)^![Λ]).obj ((R(t)^![Λ]).obj K)))
    ((R(ft)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedUpperShriekIsoCompOfEq j f h₀ w₁).inv.app K ≫
      (rightDerivedUpperShriekIsoCompOfEq ft t h₀ w₂).hom.app K))
  have hC := congrArg (L((t)^*[ModuleCat.{u + 1} Λ])).map
    (rightDerivedLowerShriekCompIsoOfEq_counit_coherence h₀ w₁ w₂ K)
  simp only [Functor.map_comp] at hC
  rw [← Category.assoc ((rightDerivedUpperShriekIsoCompOfEq j f h₀ w₁).inv.app K),
    Functor.map_comp, Category.assoc, hε]
  simp only [Category.assoc]
  rw [reassoc_of% hκ₁, reassoc_of% hκ₂, hC]
  simp only [Functor.map_comp, Category.assoc]

end PasteVert


section ForgetIso

variable {Z X : Scheme.{u}} (a : Z ⟶ X) [IsClosedImmersion a]

/-- The forget-supports map of a closed immersion is an isomorphism on objects supported on the
closed subscheme. -/
lemma isIso_forgetSupports_rightDerivedLowerShriek_obj
    (W : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsIso (fgt(a, (R(a)_![ModuleCat.{u + 1} Λ]).obj W)) := by
  have := isIso_rightDerivedUpperShriekAdjunction_unit_app Λ a W
  have h₁ : IsIso ((R(a)_![ModuleCat.{u + 1} Λ]).map
      ((rightDerivedUpperShriekAdjunction Λ a).unit.app W) ≫
      (rightDerivedUpperShriekAdjunction Λ a).counit.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj W)) := by
    rw [(rightDerivedUpperShriekAdjunction Λ a).left_triangle_components W]
    exact IsIso.id _
  have := IsIso.of_isIso_comp_left ((R(a)_![ModuleCat.{u + 1} Λ]).map
      ((rightDerivedUpperShriekAdjunction Λ a).unit.app W))
    ((rightDerivedUpperShriekAdjunction Λ a).counit.app ((R(a)_![ModuleCat.{u + 1} Λ]).obj W))
  infer_instance

end ForgetIso

section SquareIso

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

omit [Finite Λ] in
/-- The inverse of the square isomorphism of the derived pullbacks, through a common diagonal. -/
lemma derivedSquareUpperStarIso_inv_app_eq (sq : CommSq g' f' f g) (d : X' ⟶ Y)
    (hd : d = g' ≫ f)
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq).inv.app K =
      (leftDerivedUpperStarComp _ g' f d hd).inv.app K ≫
        (leftDerivedUpperStarComp _ f' g d (hd.trans sq.w)).hom.app K := by
  rw [← cancel_epi ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq).hom.app K),
    Iso.hom_inv_id_app, derivedSquareUpperStarIso_hom_app_eq _ sq d hd, Category.assoc,
    Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]

omit [Finite Λ] in
/-- The square isomorphisms of a commutative square and of its flip are inverse. -/
@[reassoc]
lemma derivedSquareUpperStarIso_flip_inv_app_comp_inv_app (sq : CommSq g' f' f g)
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.flip).inv.app K ≫
      (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq).inv.app K = 𝟙 _ := by
  rw [derivedSquareUpperStarIso_inv_app_eq sq.flip (g' ≫ f) sq.w,
    derivedSquareUpperStarIso_inv_app_eq sq (g' ≫ f) rfl, Category.assoc, Iso.hom_inv_id_app_assoc,
    Iso.inv_hom_id_app]

end SquareIso


section Coefficients

attribute [local instance] DerivedCategory.braidedCategory'

set_option hygiene false in
local notation "𝐃(" X ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The monoidal computation behind the forget-supports test of the tensor map. -/
lemma braiding_whisker_assembly {Ω Ω' A A' R : C} (i' : Ω ⟶ Ω') (i : Ω' ⟶ Ω)
    (hi : i' ≫ i = 𝟙 _) (x : 𝟙_ C ⟶ A') (s : A' ⟶ A) (dq : A ⟶ A') (hs : s ≫ dq = 𝟙 _)
    (θ : Ω ⊗ A' ⟶ R) :
    i' ≫ (λ_ Ω').inv ≫ (x ≫ s) ▷ Ω' ≫ (β_ A Ω').hom ≫ i ▷ A ≫ Ω ◁ dq ≫ θ =
      (ρ_ Ω).inv ≫ Ω ◁ x ≫ θ := by
  rw [BraidedCategory.braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, reassoc_of% hi,
    ← whiskerLeft_comp_assoc, Category.assoc, hs, Category.comp_id]

end Monoidal


omit [Finite Λ] in
/-- The tensor comparison of `Lh^*` commutes with the symmetry. -/
lemma leftDerivedUpperStarTensorIso_inv_braiding {X Y : Scheme.{u}} (h : X ⟶ Y) (K M : 𝐃(Y)) :
    (leftDerivedUpperStarTensorIso _ h K M).inv ≫
        (L((h)^*[ModuleCat.{u + 1} Λ])).map (β_ K M).hom ≫
      (leftDerivedUpperStarTensorIso _ h M K).hom = (β_ _ _).hom := by
  have h₁ : (L((h)^*[ModuleCat.{u + 1} Λ])).map (β_ K M).hom ≫
      ((leftDerivedUpperStarTensorComparison _ h).app M).app K =
      ((leftDerivedUpperStarTensorComparison _ h).app K).app M ≫ (β_ _ _).hom :=
    leftDerivedUpperStar_map_braiding_hom_δ _ h K M
  rw [Iso.inv_comp_eq]
  exact h₁

/-- The forget-supports map of a closed immersion and the tensor maps, in the form used below. -/
lemma rightDerivedUpperShriekTensorMap_comp_forgetSupports' {Z X : Scheme.{u}} (a : Z ⟶ X)
    [IsClosedImmersion a] (M N : 𝐃(X)) :
    rightDerivedUpperShriekTensorMap a M N ≫ fgt(a, M ⊗ N) =
      fgt(a, M) ▷ (L((a)^*[ModuleCat.{u + 1} Λ])).obj N ≫
        (leftDerivedUpperStarTensorIso _ a M N).inv := by
  rw [← cancel_mono (leftDerivedUpperStarTensorIso _ a M N).hom]
  have h := rightDerivedUpperShriekTensorMap_comp_forgetSupports a M N
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h ⊢
  exact h



section UnitWhisker

variable {A : Type*} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] [Etale.UpperStarPreservesFlat A]
  {FC : A → A → Type (u + 1)} {CC : A → Type (u + 1)}
  [∀ (P Q : A), FunLike (FC P Q) (CC P) (CC Q)] [ConcreteCategory.{u + 1} A FC]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u + 1, u + 1} (CategoryTheory.forget A)]
  [∀ Z : Scheme.{u}, Z.smallEtaleTopology.HasSheafCompose (CategoryTheory.forget A)]
  {X Y : Scheme.{u}} {f : X ⟶ Y} [HasCompactification f]
  [IsIso (projectionMap A f)]
  {G : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A) ⥤
    _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)} (adj : R(f)_![A] ⊣ G)

/-- The canonical map `G Λ_Y ⊗ᴸ Lf^* K ⟶ G K` applied to a class `m : Λ_Y ⟶ K`, read through
`Λ_X ≅ Lf^* Λ_Y`, is `G m`. -/
lemma lowerShriekRightAdjointUnitTensorMap_whiskerLeft
    {K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A)} (m : 𝟙_ _ ⟶ K)
    (v : 𝟙_ _ ⟶ (L((f)^*[A])).obj (𝟙_ _))
    (hv : v ≫ (leftDerivedUpperStarUnitIso A f).hom = 𝟙 _) :
    (ρ_ (G.obj (𝟙_ _))).inv ≫ G.obj (𝟙_ _) ◁ (v ≫ (L((f)^*[A])).map m) ≫
        lowerShriekRightAdjointUnitTensorMap adj K = G.map m := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc,
    ← lowerShriekRightAdjointUnitTensorMap_naturality, lowerShriekRightAdjointUnitTensorMap_unit]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hv, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id_assoc]

end UnitWhisker

/-- The canonical tensor map of `Rf^!` is natural. -/
lemma dualizingComplexTensorMap_naturality' {X Y : Scheme.{u}} (f : X ⟶ Y) [HasCompactification f]
    {K K' : 𝐃(Y)} (φ : K ⟶ K') :
    dualizingComplex Λ f ◁ (L((f)^*[ModuleCat.{u + 1} Λ])).map φ ≫
        dualizingComplexTensorMap Λ f K' =
      dualizingComplexTensorMap Λ f K ≫ (R(f)^![Λ]).map φ :=
  (lowerShriekRightAdjointUnitTensorMap_naturality (rightDerivedUpperShriekAdjunction Λ f) φ).symm

/-- `AlgebraicGeometry.Etale.lowerShriekRightAdjointUnitTensorMap_whiskerLeft` for the canonical
tensor map of `Rf^!`. -/
lemma dualizingComplexTensorMap_whiskerLeft {X Y : Scheme.{u}} (f : X ⟶ Y) [HasCompactification f]
    {K : 𝐃(Y)} (m : 𝟙_ _ ⟶ K) (v : 𝟙_ _ ⟶ (L((f)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _))
    (hv : v ≫ (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom = 𝟙 _) :
    (ρ_ (dualizingComplex Λ f)).inv ≫
        dualizingComplex Λ f ◁ (v ≫ (L((f)^*[ModuleCat.{u + 1} Λ])).map m) ≫
        dualizingComplexTensorMap Λ f K = (R(f)^![Λ]).map m :=
  lowerShriekRightAdjointUnitTensorMap_whiskerLeft (rightDerivedUpperShriekAdjunction Λ f) m v hv

section ThetaBaseChange

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  (sq : IsPullback g' f' f g) [HasCompactification f] [HasCompactification f'] [QuasiCompact f']

/-- `AlgebraicGeometry.Etale.dualizingComplexTensorMap_baseChange`, restated with the base change
map of the dualizing complexes. -/
lemma dualizingComplexTensorMap_baseChange' (K : 𝐃(Y)) :
    (L((g')^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTensorMap Λ f K) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ sq).app K =
      (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) g' (dualizingComplex Λ f)
          ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ≫
        dualizingComplexBaseChangeMap Λ sq ▷ _ ≫
          _ ◁ derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ) sq.toCommSq K ≫
            dualizingComplexTensorMap Λ f' ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) :=
  dualizingComplexTensorMap_baseChange sq K

end ThetaBaseChange

section Universal

variable (Λ) {B Q P Pt : Scheme.{u}} (d : ℕ)
  (t : B ⟶ Q) [IsClosedImmersion t]
  (f : P ⟶ Q) [SmoothOfRelativeDimension d f] [HasCompactification f] [QuasiCompact f]
  (j : Pt ⟶ P) (ft : Pt ⟶ B) (sq : IsPullback j ft f t) [IsClosedImmersion j]
  [HasCompactification ft] [QuasiCompact ft]
  [HasInvertibleExponent Λ P] [QuasiSeparatedSpace Q]
  (h₀ : Pt ⟶ Q) [HasCompactification h₀] [QuasiCompact h₀] (w₁ : j ≫ f = h₀) (w₂ : ft ≫ t = h₀)

omit [QuasiCompact f] in
@[reassoc]
lemma classTensorMap_exceptionalBaseChangeClass_unit :
    (dualizingComplexBaseChangeIsoOfSmooth Λ sq d).inv ≫
      classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
        (M := (L((f)^*[ModuleCat.{u + 1} Λ])).obj ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))))
          (exceptionalBaseChangeClass Λ t f j ft sq
            ((rightDerivedUpperShriekAdjunction Λ t).unit.app (𝟙_ 𝐃(B))))
        (dualizingComplex Λ f) ≫
      (R(j)^![Λ]).map ((β_ _ _).hom ≫
        dualizingComplexTensorMap Λ f ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B)))) =
    (R(ft)^![Λ]).map ((rightDerivedUpperShriekAdjunction Λ t).unit.app (𝟙_ 𝐃(B))) ≫
      (rightDerivedUpperShriekIsoCompOfEq ft t h₀ w₂).inv.app
        ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))) ≫
      (rightDerivedUpperShriekIsoCompOfEq j f h₀ w₁).hom.app
        ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))) := by
  have hF := forgetSupports_comp_rightDerivedUpperShriekBaseChangeMap sq h₀ w₁ w₂
    ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B)))
  have : IsIso (fgt(j, (R(f)^![Λ]).obj ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B)))) ≫
      (rightDerivedUpperShriekBaseChangeMap Λ sq).app
        ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B)))) := by
    have := isIso_forgetSupports_rightDerivedLowerShriek_obj (Λ := Λ) t (𝟙_ 𝐃(B))
    rw [hF]
    infer_instance
  rw [← cancel_mono (fgt(j, (R(f)^![Λ]).obj ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B)))) ≫
      (rightDerivedUpperShriekBaseChangeMap Λ sq).app
        ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))))]
  conv_rhs => rw [hF]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc]
  rw [classTensorMap]
  have hn := forgetSupports_naturality j
    (Y := (L((f)^*[ModuleCat.{u + 1} Λ])).obj ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))) ⊗
      dualizingComplex Λ f)
    (Y' := (R(f)^![Λ]).obj ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))))
    ((β_ _ _).hom ≫ dualizingComplexTensorMap Λ f ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))))
  simp only [Category.assoc] at hn
  rw [reassoc_of% hn]
  simp only [Category.assoc]
  rw [reassoc_of% (rightDerivedUpperShriekTensorMap_comp_forgetSupports' j
    ((L((f)^*[ModuleCat.{u + 1} Λ])).obj ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))))
    (dualizingComplex Λ f)), ← comp_whiskerRight_assoc, exceptionalBaseChangeClass]
  have h₃ := rightDerivedUpperShriekBaseChangeMap_app_comp_forgetSupports (Λ := Λ) sq.flip
    ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B)))
  simp only [Category.assoc] at h₃ ⊢
  rw [h₃, Functor.map_comp (L((j)^*[ModuleCat.{u + 1} Λ])), Category.assoc,
    dualizingComplexTensorMap_baseChange' sq]
  rw [reassoc_of% (leftDerivedUpperStarTensorIso_inv_braiding j
    ((L((f)^*[ModuleCat.{u + 1} Λ])).obj ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))))
    (dualizingComplex Λ f))]
  have hs : (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.flip.toCommSq).inv.app
      ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))) ≫
      derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ) sq.toCommSq
        ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))) = 𝟙 _ :=
    derivedSquareUpperStarIso_flip_inv_app_comp_inv_app sq.toCommSq _
  have hi : (dualizingComplexBaseChangeIsoOfSmooth Λ sq d).inv ≫
      dualizingComplexBaseChangeMap Λ sq =
      𝟙 _ := by
    rw [dualizingComplexBaseChangeIsoOfSmooth, asIso_inv, IsIso.inv_hom_id]
  have hA := braiding_whisker_assembly
    (A := (L((j)^*[ModuleCat.{u + 1} Λ])).obj ((L((f)^*[ModuleCat.{u + 1} Λ])).obj
      ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B)))))
    (dualizingComplexBaseChangeIsoOfSmooth Λ sq d).inv
    (dualizingComplexBaseChangeMap Λ sq) hi
    ((leftDerivedUpperStarConstantComplexIso Λ ft).inv ≫
      (L((ft)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ t).unit.app (𝟙_ 𝐃(B))) ≫
      (L((ft)^*[ModuleCat.{u + 1} Λ])).map
        (fgt(t, (R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))))) _ _ hs
    (dualizingComplexTensorMap Λ ft
      ((L((t)^*[ModuleCat.{u + 1} Λ])).obj ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B)))))
  simp only [Category.assoc] at hA
  rw [hA, ← Functor.map_comp (L((ft)^*[ModuleCat.{u + 1} Λ]))
    ((rightDerivedUpperShriekAdjunction Λ t).unit.app (𝟙_ 𝐃(B))), ← Functor.map_comp (R(ft)^![Λ])]
  have hu : (leftDerivedUpperStarConstantComplexIso Λ ft).inv ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) ft).hom = 𝟙 _ := by
    rw [← leftDerivedUpperStarOplaxMonoidal_η _ ft]
    exact Iso.inv_hom_id _
  exact dualizingComplexTensorMap_whiskerLeft ft _ _ hu


omit [Finite Λ] [IsClosedImmersion t] [SmoothOfRelativeDimension d f] [HasCompactification f]
  [QuasiCompact f] [IsClosedImmersion j] [HasCompactification ft] [QuasiCompact ft]
  [HasInvertibleExponent Λ P] [QuasiSeparatedSpace Q] in
/-- The tensor map of `R^!` is natural in its first variable. -/
lemma rightDerivedUpperShriekTensorMap_naturality_left' [Finite Λ] {V W : Scheme.{u}}
    (s : W ⟶ V) [HasCompactification s] {M M' : 𝐃(V)} (k : M ⟶ M') (N : 𝐃(V)) :
    (R(s)^![Λ]).map k ▷ (L((s)^*[ModuleCat.{u + 1} Λ])).obj N ≫
        rightDerivedUpperShriekTensorMap s M' N =
      rightDerivedUpperShriekTensorMap s M N ≫ (R(s)^![Λ]).map (k ▷ N) :=
  @Adjunction.projectionTensorMap_naturality_left _ _ _ _ _ _ _ _ _
    (rightDerivedUpperShriekAdjunction Λ s) _ (fun _ _ ↦ inferInstance)
    (projectionMap_app_app_naturality_left s) _ _ k N

omit [QuasiCompact f] in
/-- **Base change, composition and the tensor map**: for a class `c : Λ_B ⟶ Rt^! M`, the class
`Rf_t^! c` read through `Rf_t^! Rt^! ≅ Rh₀^! ≅ Rj^! Rf^!` is the class map of the base change of
`c` along `f`, through `ω_{f_t} ≅ Lj^* ω_f` and the canonical tensor map of `f`. -/
lemma classTensorMap_exceptionalBaseChangeClass (M : 𝐃(Q))
    (c : 𝟙_ 𝐃(B) ⟶ (R(t)^![Λ]).obj M) :
    (dualizingComplexBaseChangeIsoOfSmooth Λ sq d).inv ≫
      classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
        (exceptionalBaseChangeClass Λ t f j ft sq c) (dualizingComplex Λ f) ≫
      (R(j)^![Λ]).map ((β_ _ _).hom ≫ dualizingComplexTensorMap Λ f M) =
    (R(ft)^![Λ]).map c ≫ (rightDerivedUpperShriekIsoCompOfEq ft t h₀ w₂).inv.app M ≫
      (rightDerivedUpperShriekIsoCompOfEq j f h₀ w₁).hom.app M := by
  obtain ⟨c, rfl⟩ : ∃ c' : (R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B)) ⟶ M,
      (rightDerivedUpperShriekAdjunction Λ t).unit.app (𝟙_ 𝐃(B)) ≫ (R(t)^![Λ]).map c' = c :=
    ⟨((rightDerivedUpperShriekAdjunction Λ t).homEquiv _ _).symm c,
      ((rightDerivedUpperShriekAdjunction Λ t).homEquiv_unit _ _ _).symm.trans
        (((rightDerivedUpperShriekAdjunction Λ t).homEquiv _ _).apply_symm_apply c)⟩
  have hE : exceptionalBaseChangeClass Λ t f j ft sq
      ((rightDerivedUpperShriekAdjunction Λ t).unit.app (𝟙_ 𝐃(B)) ≫ (R(t)^![Λ]).map c) =
      exceptionalBaseChangeClass Λ t f j ft sq
        ((rightDerivedUpperShriekAdjunction Λ t).unit.app (𝟙_ 𝐃(B))) ≫
        (R(j)^![Λ]).map ((L((f)^*[ModuleCat.{u + 1} Λ])).map c) := by
    have hn := (rightDerivedUpperShriekBaseChangeMap Λ sq.flip).naturality c
    dsimp only [Functor.comp_map] at hn
    rw [exceptionalBaseChangeClass, exceptionalBaseChangeClass, Functor.map_comp]
    simp only [Category.assoc]
    rw [hn]
  rw [hE, classTensorMap_comp_map _
      (fun k N ↦ rightDerivedUpperShriekTensorMap_naturality_left' Λ j k N),
    Category.assoc, ← Functor.map_comp,
    ← Category.assoc ((L((f)^*[ModuleCat.{u + 1} Λ])).map c ▷ _),
    BraidedCategory.braiding_naturality_left, Category.assoc, dualizingComplexTensorMap_naturality',
    ← Category.assoc (β_ ((L((f)^*[ModuleCat.{u + 1} Λ])).obj
      ((R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B)))) (dualizingComplex Λ f)).hom,
    Functor.map_comp (R(j)^![Λ]) _ ((R(f)^![Λ]).map c),
    classTensorMap_exceptionalBaseChangeClass_unit_assoc Λ d t f j ft sq h₀ w₁ w₂]
  have n₁ := (rightDerivedUpperShriekIsoCompOfEq j f h₀ w₁).hom.naturality
    (X := (R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))) (Y := M) c
  have n₂ := (rightDerivedUpperShriekIsoCompOfEq ft t h₀ w₂).inv.naturality
    (X := (R(t)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ 𝐃(B))) (Y := M) c
  dsimp only [Functor.comp_map] at n₁ n₂
  rw [← n₁, ← reassoc_of% n₂, Functor.map_comp, Category.assoc]

end Universal

end Coefficients

end AlgebraicGeometry.Etale

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D]

/-- The counit of `Adjunction.ofNatIsoLeft`. -/
lemma ofNatIsoLeft_counit_app {F G : C ⥤ D} {H : D ⥤ C} (adj : F ⊣ H) (iso : F ≅ G) (Y : D) :
    (adj.ofNatIsoLeft iso).counit.app Y = iso.inv.app (H.obj Y) ≫ adj.counit.app Y := by
  have h := homEquiv_ofNatIsoLeft_symm_apply adj iso (𝟙 (H.obj Y))
  simp only [homEquiv_counit, Functor.map_id, Category.id_comp] at h
  exact h

/-- The counit of `Adjunction.rightAdjointUniq` along `Adjunction.ofNatIsoLeft`, on the inverse
side: for `α : Ls ≅ La ⋙ Lb`, the map `Ls ⊣ Rs`-transposes of the inverse of
`Rs ≅ Rb ⋙ Ra` is the counit of the composite adjunction, read through `α`. -/
@[reassoc]
lemma ofNatIsoLeft_rightAdjointUniq_inv_app_counit {E : Type*} [Category* E]
    {Ls : C ⥤ E} {Rs : E ⥤ C} (adjs : Ls ⊣ Rs) {La : C ⥤ D} {Ra : D ⥤ C} (adja : La ⊣ Ra)
    {Lb : D ⥤ E} {Rb : E ⥤ D} (adjb : Lb ⊣ Rb) (α : Ls ≅ La ⋙ Lb) (W : E) :
    Ls.map (((adjs.ofNatIsoLeft α).rightAdjointUniq (adja.comp adjb)).inv.app W) ≫
        adjs.counit.app W =
      α.hom.app _ ≫ Lb.map (adja.counit.app (Rb.obj W)) ≫ adjb.counit.app W := by
  have h := rightAdjointUniq_hom_app_counit (adja.comp adjb) (adjs.ofNatIsoLeft α) W
  rw [ofNatIsoLeft_counit_app, comp_counit_app] at h
  rw [rightAdjointUniq_inv_app, ← cancel_epi (α.inv.app _)]
  erw [Iso.inv_hom_id_app_assoc, ← α.inv.naturality_assoc]
  exact h

/-- The counit of `Adjunction.rightAdjointUniq` along `Adjunction.ofNatIsoLeft`, on the hom
side. -/
@[reassoc]
lemma ofNatIsoLeft_rightAdjointUniq_hom_app_counit {E : Type*} [Category* E]
    {Ls : C ⥤ E} {Rs : E ⥤ C} (adjs : Ls ⊣ Rs) {La : C ⥤ D} {Ra : D ⥤ C} (adja : La ⊣ Ra)
    {Lb : D ⥤ E} {Rb : E ⥤ D} (adjb : Lb ⊣ Rb) (α : Ls ≅ La ⋙ Lb) (W : E) :
    Lb.map (La.map (((adjs.ofNatIsoLeft α).rightAdjointUniq (adja.comp adjb)).hom.app W)) ≫
        Lb.map (adja.counit.app (Rb.obj W)) ≫ adjb.counit.app W =
      α.inv.app _ ≫ adjs.counit.app W := by
  have h := rightAdjointUniq_hom_app_counit (adjs.ofNatIsoLeft α) (adja.comp adjb) W
  rw [ofNatIsoLeft_counit_app, comp_counit_app] at h
  exact h

/-- The transpose of the inverse of an isomorphism `R ≅ Ro ≅ 𝟭` obtained by conjugating
`a : Lo ≅ L` and `i : Lo ≅ 𝟭`. -/
lemma conjugateIsoEquiv_trans_rightAdjointUniq_inv_counit {L Lo Ro R : C ⥤ C} (adj : L ⊣ R)
    (adjo : Lo ⊣ Ro) (a : Lo ≅ L) (i : Lo ≅ 𝟭 C) (U : C) :
    L.map (((conjugateIsoEquiv adj adjo a).app U ≪≫
      (adjo.rightAdjointUniq (Adjunction.id.ofNatIsoLeft i.symm)).app U).inv) ≫
        adj.counit.app U = a.inv.app U ≫ i.hom.app U := by
  have h := rightAdjointUniq_hom_app_counit (Adjunction.id.ofNatIsoLeft i.symm) adjo U
  rw [ofNatIsoLeft_counit_app] at h
  rw [Iso.trans_inv, Iso.app_inv, Iso.app_inv, L.map_comp, Category.assoc,
    conjugateIsoEquiv_apply_inv, conjugateEquiv_counit, a.inv.naturality_assoc,
    rightAdjointUniq_inv_app]
  erw [h]
  simp

variable {CB CQ CP CPt : Type*} [Category* CB] [Category* CQ] [Category* CP] [Category* CPt]

/-- **Nested sections and conjugate isomorphisms.** Consider adjunctions `La ⊣ Ra` arranged as
the compactly supported direct images and exceptional inverse images of morphisms `x = y ≫ j`,
`h = f ≫ g`, `k = p ≫ t = j ≫ f` and `o = x ≫ h = y ≫ p = t ≫ g`, with `i : Lo ≅ 𝟭`, and
composition isomorphisms `ax`, `ay`, `aT`, `b₁`, `b₂`, `c`, `e` of the left adjoints. If the
composite of these isomorphisms around the diagram is the identity (`H`), then the isomorphism
`Rx Rh U ≅ U` conjugate to `ax` is the composite of the one conjugate to `ay`, the image under
`Ry Rp` of the one conjugate to `aT`, and the isomorphisms of right adjoints conjugate to `b₁`,
`b₂`, `c` and `e`. -/
lemma conjugateIsoEquiv_inv_eq_of_nestedSections
    {Lx : CB ⥤ CP} {Rx : CP ⥤ CB} (adjx : Lx ⊣ Rx)
    {Lh : CP ⥤ CB} {Rh : CB ⥤ CP} (adjh : Lh ⊣ Rh)
    {Ly : CB ⥤ CPt} {Ry : CPt ⥤ CB} (adjy : Ly ⊣ Ry)
    {Lp : CPt ⥤ CB} {Rp : CB ⥤ CPt} (adjp : Lp ⊣ Rp)
    {Lt : CB ⥤ CQ} {Rt : CQ ⥤ CB} (adjt : Lt ⊣ Rt)
    {Lg : CQ ⥤ CB} {Rg : CB ⥤ CQ} (adjg : Lg ⊣ Rg)
    {Lj : CPt ⥤ CP} {Rj : CP ⥤ CPt} (adjj : Lj ⊣ Rj)
    {Lf : CP ⥤ CQ} {Rf : CQ ⥤ CP} (adjf : Lf ⊣ Rf)
    {Lk : CPt ⥤ CQ} {Rk : CQ ⥤ CPt} (adjk : Lk ⊣ Rk)
    {Lo : CB ⥤ CB} {Ro : CB ⥤ CB} (adjo : Lo ⊣ Ro)
    (ax : Lo ≅ Lx ⋙ Lh) (ay : Lo ≅ Ly ⋙ Lp) (aT : Lo ≅ Lt ⋙ Lg) (i : Lo ≅ 𝟭 CB)
    (b₁ : Lk ≅ Lp ⋙ Lt) (b₂ : Lk ≅ Lj ⋙ Lf) (c : Lh ≅ Lf ⋙ Lg) (e : Lx ≅ Ly ⋙ Lj)
    (H : ∀ U : CB, ax.hom.app U ≫ Lh.map (e.hom.app U) ≫ c.hom.app (Lj.obj (Ly.obj U)) ≫
      Lg.map (b₂.inv.app (Ly.obj U)) ≫ Lg.map (b₁.hom.app (Ly.obj U)) ≫
      aT.inv.app (Lp.obj (Ly.obj U)) ≫ i.hom.app _ ≫ ay.inv.app U = 𝟙 _)
    (U : CB) :
    ((conjugateIsoEquiv (adjx.comp adjh) adjo ax).app U ≪≫
      (adjo.rightAdjointUniq (Adjunction.id.ofNatIsoLeft i.symm)).app U).inv =
    ((conjugateIsoEquiv (adjy.comp adjp) adjo ay).app U ≪≫
      (adjo.rightAdjointUniq (Adjunction.id.ofNatIsoLeft i.symm)).app U).inv ≫
      Ry.map (Rp.map ((conjugateIsoEquiv (adjt.comp adjg) adjo aT).app U ≪≫
        (adjo.rightAdjointUniq (Adjunction.id.ofNatIsoLeft i.symm)).app U).inv ≫
        ((adjk.ofNatIsoLeft b₁).rightAdjointUniq (adjp.comp adjt)).inv.app (Rg.obj U) ≫
        ((adjk.ofNatIsoLeft b₂).rightAdjointUniq (adjj.comp adjf)).hom.app (Rg.obj U) ≫
        Rj.map ((conjugateIsoEquiv (adjf.comp adjg) adjh c).hom.app U)) ≫
      ((adjx.ofNatIsoLeft e).rightAdjointUniq (adjy.comp adjj)).inv.app (Rh.obj U) := by
  have hEy := Adjunction.conjugateIsoEquiv_trans_rightAdjointUniq_inv_counit (adjy.comp adjp)
    adjo ay i U
  have hEt := Adjunction.conjugateIsoEquiv_trans_rightAdjointUniq_inv_counit (adjt.comp adjg)
    adjo aT i U
  simp only [Adjunction.comp_counit_app, Functor.comp_map] at hEy hEt
  have hCL {X : CP} (Z : X ⟶ Rf.obj (Rg.obj U)) :
      Lh.map Z ≫ Lh.map ((conjugateIsoEquiv (adjf.comp adjg) adjh c).hom.app U) ≫
        adjh.counit.app U = c.hom.app X ≫ Lg.map (Lf.map Z ≫ adjf.counit.app (Rg.obj U)) ≫
        adjg.counit.app U := by
    rw [conjugateIsoEquiv_apply_hom, conjugateEquiv_counit, Adjunction.comp_counit_app,
      Lg.map_comp, Category.assoc]
    exact c.hom.naturality_assoc Z _
  apply ((adjx.comp adjh).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    Adjunction.conjugateIsoEquiv_trans_rightAdjointUniq_inv_counit, Adjunction.comp_counit_app,
    Functor.comp_map]
  symm
  calc _ = Lh.map (e.hom.app U ≫ Lj.map (Ly.map
            ((conjugateIsoEquiv (adjy.comp adjp) adjo ay).app U ≪≫
            (adjo.rightAdjointUniq (Adjunction.id.ofNatIsoLeft i.symm)).app U).inv ≫
          adjy.counit.app (Rp.obj U) ≫
          Rp.map ((conjugateIsoEquiv (adjt.comp adjg) adjo aT).app U ≪≫
            (adjo.rightAdjointUniq (Adjunction.id.ofNatIsoLeft i.symm)).app U).inv ≫
          ((adjk.ofNatIsoLeft b₁).rightAdjointUniq (adjp.comp adjt)).inv.app (Rg.obj U) ≫
          ((adjk.ofNatIsoLeft b₂).rightAdjointUniq (adjj.comp adjf)).hom.app (Rg.obj U)) ≫
          adjj.counit.app (Rf.obj (Rg.obj U))) ≫
          Lh.map ((conjugateIsoEquiv (adjf.comp adjg) adjh c).hom.app U) ≫ adjh.counit.app U := by
        rw [← Lh.map_comp_assoc, ← Lh.map_comp_assoc]
        congr 2
        rw [Lx.map_comp, Lx.map_comp, Category.assoc, Category.assoc,
          Adjunction.ofNatIsoLeft_rightAdjointUniq_inv_app_counit, e.hom.naturality_assoc,
          e.hom.naturality_assoc]
        simp only [Functor.comp_map]
        rw [← Lj.map_comp_assoc (Ly.map (Ry.map _)) (adjy.counit.app _)]
        erw [adjy.counit_naturality]
        simp only [Functor.map_comp, Category.assoc]
        erw [adjj.counit_naturality]
        rfl
    _ = Lh.map (e.hom.app U) ≫ c.hom.app _ ≫ Lg.map (b₂.inv.app _ ≫ b₁.hom.app _ ≫
          Lt.map (Lp.map (Ly.map ((conjugateIsoEquiv (adjy.comp adjp) adjo ay).app U ≪≫
            (adjo.rightAdjointUniq (Adjunction.id.ofNatIsoLeft i.symm)).app U).inv ≫
            adjy.counit.app (Rp.obj U)) ≫ adjp.counit.app U ≫
            ((conjugateIsoEquiv (adjt.comp adjg) adjo aT).app U ≪≫
            (adjo.rightAdjointUniq (Adjunction.id.ofNatIsoLeft i.symm)).app U).inv) ≫
          adjt.counit.app (Rg.obj U)) ≫ adjg.counit.app U := by
        have hinner (φ : Ly.obj U ⟶ Ly.obj (Ry.obj (Rp.obj U))) (τ : U ⟶ Rt.obj (Rg.obj U)) :
            Lf.map (Lj.map (φ ≫ adjy.counit.app (Rp.obj U) ≫ Rp.map τ ≫
              ((adjk.ofNatIsoLeft b₁).rightAdjointUniq (adjp.comp adjt)).inv.app (Rg.obj U) ≫
              ((adjk.ofNatIsoLeft b₂).rightAdjointUniq (adjj.comp adjf)).hom.app (Rg.obj U)) ≫
              adjj.counit.app (Rf.obj (Rg.obj U))) ≫ adjf.counit.app (Rg.obj U) =
            b₂.inv.app _ ≫ b₁.hom.app _ ≫
              Lt.map (Lp.map (φ ≫ adjy.counit.app (Rp.obj U)) ≫ adjp.counit.app U ≫ τ) ≫
              adjt.counit.app (Rg.obj U) := by
          have n₂ := b₂.inv.naturality (φ ≫ adjy.counit.app (Rp.obj U) ≫ Rp.map τ ≫
            ((adjk.ofNatIsoLeft b₁).rightAdjointUniq (adjp.comp adjt)).inv.app (Rg.obj U))
          have n₁ := b₁.hom.naturality (φ ≫ adjy.counit.app (Rp.obj U) ≫ Rp.map τ)
          simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at n₁ n₂
          simp only [Functor.map_comp, Category.assoc,
            Adjunction.ofNatIsoLeft_rightAdjointUniq_hom_app_counit]
          rw [reassoc_of% n₂, Adjunction.ofNatIsoLeft_rightAdjointUniq_inv_app_counit,
            reassoc_of% n₁, ← Lt.map_comp_assoc (Lp.map (Rp.map _))]
          erw [adjp.counit_naturality]
          simp
        rw [Lh.map_comp, Category.assoc, hCL, hinner]
    _ = Lh.map (e.hom.app U) ≫ c.hom.app _ ≫ Lg.map (b₂.inv.app _) ≫ Lg.map (b₁.hom.app _) ≫
          aT.inv.app _ ≫ i.hom.app _ ≫ ay.inv.app U ≫ i.hom.app U := by
        simp only [Functor.map_comp, Category.assoc]
        have hEy' := congrArg (fun φ ↦ Lg.map (Lt.map φ)) hEy
        have n₃ := aT.inv.naturality (ay.inv.app U ≫ i.hom.app U)
        have n₄ := i.hom.naturality (ay.inv.app U ≫ i.hom.app U)
        simp only [Functor.map_comp, Category.assoc, Functor.comp_map, Functor.id_map] at hEy' n₃ n₄
        rw [reassoc_of% hEy', hEt, reassoc_of% n₃]
        erw [n₄]
        rfl
    _ = ax.inv.app U ≫ i.hom.app U := by
        rw [← cancel_epi (ax.hom.app U), Iso.hom_inv_id_app_assoc]
        simp only [← Category.assoc, Functor.comp_obj] at H ⊢
        rw [H]
        simp

end CategoryTheory.Adjunction
