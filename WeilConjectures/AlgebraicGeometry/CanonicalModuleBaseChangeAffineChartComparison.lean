/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.DerivedModuleBaseChangeMap
public import WeilConjectures.AlgebraicGeometry.DerivedOpenRestrictionMaps

import WeilConjectures.AlgebraicGeometry.CanonicalModuleBaseChangeOpenComparison
import WeilConjectures.AlgebraicGeometry.CanonicalModuleBaseChangeIsoComparison

/-! # The canonical module base-change arrow in affine charts

## References

* Stacks Project, Tags 08IB, 08HY and 08FE
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u w
open CategoryTheory Limits Opposite
namespace AlgebraicGeometry

/-- Composing two commuting squares composes their endpoint isomorphisms. -/
private theorem comparison_comp
    {C : Type*} [Category C] {A B A' B' A'' B'' : C}
    (x : A ⟶ B) (y : A' ⟶ B') (z : A'' ⟶ B'')
    (a : A ≅ A') (b : B ≅ B') (a' : A' ≅ A'') (b' : B' ≅ B'')
    (h : x ≫ b.hom = a.hom ≫ y) (h' : y ≫ b'.hom = a'.hom ≫ z) :
    x ≫ (b ≪≫ b').hom = (a ≪≫ a').hom ≫ z := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc]

/-- Restriction and affine charts identify the canonical *arrow*, without asserting
that it is invertible. Both the restricted scheme and its module are explicit
(Stacks, Tags 08IB, 08HY and 08FE). -/
theorem exists_canonicalModuleBaseChange_affineChart_comparison
    [∀ Y : Scheme.{u},
      HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Y.toRingedSpace))]
    [∀ {Y Z : Scheme.{u}} (a : Y ⟶ Z), (Scheme.Modules.tensorPullback a).Additive]
    {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (g' : X' ⟶ X) (f' : X' ⟶ S') (sq : IsPullback g' f' f g)
    (G : X.Modules)
    (c : (derivedPullback g').obj ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (moduleRings X.toRingedSpace)) 0).obj G) ⟶
        (DerivedCategory.singleFunctor
          (SheafOfModules.{u} (moduleRings X'.toRingedSpace)) 0).obj
            ((Scheme.Modules.tensorPullback g').obj G))
    (hc : IsDerivedModulePullbackComparison g' G c)
    (V : S.affineOpens) (W : S'.affineOpens) (hWV : W.val ≤ g ⁻¹ᵁ V.val) :
    let U := f ⁻¹ᵁ V.val
    let fA := (f ∣_ V.val) ≫ V.property.isoSpec.hom
    let gA := W.property.isoSpec.inv ≫ g.resLE V.val W.val hWV ≫ V.property.isoSpec.hom
    let H := (schemeOpenRestriction X U).obj G
    let E := (DerivedCategory.singleFunctor
      (SheafOfModules.{u} (moduleRings X.toRingedSpace)) 0).obj G
    let E0 := (DerivedCategory.singleFunctor
      (SheafOfModules.{u} (moduleRings U.toScheme.toRingedSpace)) 0).obj H
    let R := (schemeOpenRestriction S' W.val).mapDerivedCategory
    let T := schemeDerivedDirectImage W.property.isoSpec.inv
    ∃ c0 : (derivedPullback (pullback.fst fA gA)).obj E0 ⟶
        (DerivedCategory.singleFunctor
          (SheafOfModules.{u} (moduleRings (pullback fA gA).toRingedSpace)) 0).obj
            ((Scheme.Modules.tensorPullback (pullback.fst fA gA)).obj H),
      IsDerivedModulePullbackComparison (pullback.fst fA gA) H c0 ∧
      ∃ a : R.obj ((derivedPullback g).obj ((schemeDerivedDirectImage f).obj E)) ≅
          T.obj ((derivedPullback gA).obj ((schemeDerivedDirectImage fA).obj E0)),
      ∃ b : R.obj ((schemeDerivedDirectImage f').obj
            ((DerivedCategory.singleFunctor
              (SheafOfModules.{u} (moduleRings X'.toRingedSpace)) 0).obj
                ((Scheme.Modules.tensorPullback g').obj G))) ≅
          T.obj ((schemeDerivedDirectImage (pullback.snd fA gA)).obj
            ((DerivedCategory.singleFunctor
              (SheafOfModules.{u} (moduleRings (pullback fA gA).toRingedSpace)) 0).obj
                ((Scheme.Modules.tensorPullback (pullback.fst fA gA)).obj H))),
        R.map (schemeDerivedBaseChangeMap f f' g g' sq.w E ≫
            (schemeDerivedDirectImage f').map c) ≫ b.hom =
          a.hom ≫ T.map
            (schemeDerivedBaseChangeMap fA (pullback.snd fA gA) gA (pullback.fst fA gA)
              pullback.condition E0 ≫ (schemeDerivedDirectImage (pullback.snd fA gA)).map c0)
      := by
  intro U fA gA H E E0 R T
  have ho :=
    @exists_canonicalModuleBaseChange_open_comparison.{u, w}
      inferInstance inferInstance X S X' S' f g g' f' sq G c hc V.val W.val hWV
  rcases ho with ⟨cV, h⟩
  rcases h with ⟨hcV, h⟩
  rcases h with ⟨aV, h⟩
  rcases h with ⟨bV, hV⟩
  have hi := exists_canonicalModuleBaseChange_iso_comparison.{u, w}
    (f ∣_ V.val) (g.resLE V.val W.val hWV)
    (pullback.fst (f ∣_ V.val) (g.resLE V.val W.val hWV))
    (pullback.snd (f ∣_ V.val) (g.resLE V.val W.val hWV))
    (IsPullback.of_hasPullback _ _) H cV hcV V.property.isoSpec W.property.isoSpec
  rcases hi with ⟨c0, h⟩
  rcases h with ⟨hc0, h⟩
  rcases h with ⟨a0, h⟩
  rcases h with ⟨b0, h0⟩
  refine ⟨c0, ?_⟩
  refine ⟨hc0, ?_⟩
  refine ⟨aV ≪≫ a0, ?_⟩
  refine ⟨bV ≪≫ b0, ?_⟩
  exact comparison_comp _ _ _ aV bV a0 b0 hV h0

end AlgebraicGeometry
