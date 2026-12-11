/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.AffineModelComparisonData
public import WeilConjectures.AlgebraicGeometry.AffineModelCoherentObjectComparisons

/-! # Constructor interface for affine comparison data

## References

* Stacks Project, Tag 09RE
-/

@[expose] public section
universe u w
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Introduction rule for the six nested witnesses of `affineModelComparisonData`; the kernel
then checks the predicate only once. -/
private theorem exists_six_intro {A B : Sort*} {C D : A → Sort*} {E G : B → Sort*}
    {P Q : ∀ a b, C a → D a → E b → G b → Prop} (a : A) (b : B) (c : C a) (d : D a) (e : E b)
    (g : G b) (hP : P a b c d e g) (hQ : Q a b c d e g) :
    ∃ (a : A) (b : B) (c : C a) (d : D a) (e : E b) (g : G b), P a b c d e g ∧ Q a b c d e g :=
  ⟨a, b, c, d, e, g, hP, hQ⟩

/-- `affineModelComparisonData`, spelled with `affineModelLocalizedTilde` and the object
comparison abbreviations. Converting between the two spellings is expensive for the kernel, so
it is done once, in `affineModelComparisonData_of_localized`. -/
private def affineModelComparisonDataLocalized
    {I : Type u} [Preorder I]
    (R : I ⥤ CommRingCat.{u}) (c : Cocone R)
    (i : I) (Y : Scheme.{u}) [IsAffine Y] (s : Y ⟶ Spec (R.obj i))
    [∀ Z : Scheme.{u},
      HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Z.toRingedSpace))]
    (P Q : schemeDerivedCategory Y)
    (F : Set.Ici i ⥤ CommRingCat.{u}) (C : Cocone F)
    (E K : CochainComplex (ModuleCat.{u} (F.obj ⟨i, le_rfl⟩)) ℤ) : Prop :=
  ∃ (d : ∀ j : Set.Ici (⟨i, le_rfl⟩ : Set.Ici i),
        schemeDerivedCategory (Spec (F.obj j.val)) ≌
          schemeDerivedCategory (pullback s (Spec.map (R.map (homOfLE j.val.property)))))
    (dlim : schemeDerivedCategory (Spec (C.pt)) ≌
      schemeDerivedCategory (pullback s (Spec.map (c.ι.app i))))
    (αE : AffineModelStageObjects R i Y s P F E d)
    (αK : AffineModelStageObjects R i Y s Q F K d)
    (βE : AffineModelLimitObject R c i Y s P F C E dlim)
    (βK : AffineModelLimitObject R c i Y s Q F C K dlim),
    (∀ (j k : Set.Ici (⟨i, le_rfl⟩ : Set.Ici i)) (hjk : j ≤ k)
      (a : ((Functor.mapHomologicalComplex
        (ModuleCat.extendScalars (F.map (homOfLE j.property)).hom) (.up ℤ))).obj E ⟶
        ((Functor.mapHomologicalComplex
        (ModuleCat.extendScalars (F.map (homOfLE j.property)).hom) (.up ℤ))).obj K),
      (αE k).inv ≫ (affineModelLocalizedTilde (F.obj k.val) _ (d k)).map
        (CochainComplex.scalarExtensionHom
          (F.map (homOfLE j.property)).hom (F.map (homOfLE hjk)).hom
          (F.map (homOfLE k.property)).hom
          (congrArg CommRingCat.Hom.hom (F.map_comp (homOfLE j.property) (homOfLE hjk)))
          E K a) ≫ (αK k).hom =
      perfectStageMap R s j.val.property hjk
        ((αE j).inv ≫ (affineModelLocalizedTilde (F.obj j.val) _ (d j)).map a ≫ (αK j).hom)) ∧
    (∀ (j : Set.Ici (⟨i, le_rfl⟩ : Set.Ici i))
      (a : ((Functor.mapHomologicalComplex
        (ModuleCat.extendScalars (F.map (homOfLE j.property)).hom) (.up ℤ))).obj E ⟶
        ((Functor.mapHomologicalComplex
        (ModuleCat.extendScalars (F.map (homOfLE j.property)).hom) (.up ℤ))).obj K),
      βE.inv ≫ (affineModelLocalizedTilde C.pt _ dlim).map
        (CochainComplex.scalarExtensionHom
          (F.map (homOfLE j.property)).hom (C.ι.app j.val).hom
          (C.ι.app ⟨i, le_rfl⟩).hom
          (congrArg CommRingCat.Hom.hom (C.w (homOfLE j.property)).symm) E K a) ≫ βK.hom =
      perfectLimitMap R c s j.val.property
        ((αE j).inv ≫ (affineModelLocalizedTilde (F.obj j.val) _ (d j)).map a ≫ (αK j).hom))

/-- `affineModelComparisonDataLocalized` implies `affineModelComparisonData`: the two predicates
are definitionally equal. -/
private theorem affineModelComparisonData_of_localized
    {I : Type u} [Preorder I]
    (R : I ⥤ CommRingCat.{u}) (c : Cocone R)
    (i : I) (Y : Scheme.{u}) [IsAffine Y] (s : Y ⟶ Spec (R.obj i))
    [∀ Z : Scheme.{u},
      HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Z.toRingedSpace))]
    (P Q : schemeDerivedCategory Y)
    (F : Set.Ici i ⥤ CommRingCat.{u}) (C : Cocone F)
    (E K : CochainComplex (ModuleCat.{u} (F.obj ⟨i, le_rfl⟩)) ℤ)
    (h : affineModelComparisonDataLocalized R c i Y s P Q F C E K) :
    affineModelComparisonData R c i Y s P Q F C E K := by
  delta affineModelComparisonData
  exact h

/-- Constructor for the comparison predicate `affineModelComparisonData`, with canonical
functor maps. -/
theorem affineModelComparisonData_of_hom_equations
    {I : Type u} [Preorder I]
    (R : I ⥤ CommRingCat.{u}) (c : Cocone R)
    (i : I) (Y : Scheme.{u}) [IsAffine Y] (s : Y ⟶ Spec (R.obj i))
    [∀ Z : Scheme.{u},
      HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Z.toRingedSpace))]
    (P Q : schemeDerivedCategory Y)
    (F : Set.Ici i ⥤ CommRingCat.{u}) (C : Cocone F)
    (E K : CochainComplex (ModuleCat.{u} (F.obj ⟨i, le_rfl⟩)) ℤ)
    (d : ∀ j : Set.Ici (⟨i, le_rfl⟩ : Set.Ici i),
          schemeDerivedCategory (Spec (F.obj j.val)) ≌
            schemeDerivedCategory (pullback s (Spec.map (R.map (homOfLE j.val.property)))))
      (dlim : schemeDerivedCategory (Spec (C.pt)) ≌
        schemeDerivedCategory (pullback s (Spec.map (c.ι.app i))))
    (αE : AffineModelStageObjects R i Y s P F E d)
    (αK : AffineModelStageObjects R i Y s Q F K d)
    (βE : AffineModelLimitObject R c i Y s P F C E dlim)
    (βK : AffineModelLimitObject R c i Y s Q F C K dlim)
    (hstage : ∀ (j k : Set.Ici (⟨i, le_rfl⟩ : Set.Ici i)) (hjk : j ≤ k)
      (a : ((Functor.mapHomologicalComplex
        (ModuleCat.extendScalars (F.map (homOfLE j.property)).hom) (.up ℤ))).obj E ⟶
        ((Functor.mapHomologicalComplex
        (ModuleCat.extendScalars (F.map (homOfLE j.property)).hom) (.up ℤ))).obj K),
      (αE k).inv ≫ (affineModelLocalizedTilde (F.obj k.val) _ (d k)).map
        (CochainComplex.scalarExtensionHom
          (F.map (homOfLE j.property)).hom (F.map (homOfLE hjk)).hom
          (F.map (homOfLE k.property)).hom
          (congrArg CommRingCat.Hom.hom (F.map_comp (homOfLE j.property) (homOfLE hjk)))
          E K a) ≫ (αK k).hom =
      perfectStageMap R s j.val.property hjk
        ((αE j).inv ≫ (affineModelLocalizedTilde (F.obj j.val) _ (d j)).map a ≫ (αK j).hom))
    (hlim : ∀ (j : Set.Ici (⟨i, le_rfl⟩ : Set.Ici i))
      (a : ((Functor.mapHomologicalComplex
        (ModuleCat.extendScalars (F.map (homOfLE j.property)).hom) (.up ℤ))).obj E ⟶
        ((Functor.mapHomologicalComplex
        (ModuleCat.extendScalars (F.map (homOfLE j.property)).hom) (.up ℤ))).obj K),
      βE.inv ≫ (affineModelLocalizedTilde C.pt _ dlim).map
        (CochainComplex.scalarExtensionHom
          (F.map (homOfLE j.property)).hom (C.ι.app j.val).hom
          (C.ι.app ⟨i, le_rfl⟩).hom
          (congrArg CommRingCat.Hom.hom (C.w (homOfLE j.property)).symm) E K a) ≫ βK.hom =
      perfectLimitMap R c s j.val.property
        ((αE j).inv ≫ (affineModelLocalizedTilde (F.obj j.val) _ (d j)).map a ≫ (αK j).hom)) :
    affineModelComparisonData R c i Y s P Q F C E K :=
  affineModelComparisonData_of_localized R c i Y s P Q F C E K
    (exists_six_intro d dlim αE αK βE βK hstage hlim)

end AlgebraicGeometry
