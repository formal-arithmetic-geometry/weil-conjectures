/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ThomClassCup
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekCanonicalMaps
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionProper
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ProjectiveLineCohomologyGysin

/-!
# The adjoint of a cup product of classes with supports, as an equation

Let `i₁ : Z₁ ⟶ U`, `i₂ : Z₂ ⟶ U` be closed immersions, `j : Z ⟶ Z₁`, `g : Z ⟶ Z₂` the base change
of `i₂` along `i₁`, and `i : Z ⟶ U` a closed immersion with `j ≫ i₁ = i`. For classes
`α : Λ_U ⟶ Ri₁_! Ri₁^! M` and `β : Λ_U ⟶ Ri₂_! Ri₂^! N`, the adjoint `Λ_Z ⟶ Ri^! (M ⊗ N)` of
the cup product `α ∪ β` is (`AlgebraicGeometry.Etale.supportedClassMap_cupWithSupports`)

`Λ_Z ⟶ Rj^! L' ⟶ Rj^!(Li₁^* N) ⟶ Rj^!(Li₁^* Ri₁_! Ri₁^! (M ⊗ N))
≅ Rj^! Ri₁^! (M ⊗ N) ≅ Ri^! (M ⊗ N)`:
the adjoint along `j` of the restriction `β|_{Z₁}`, followed by `Rj^!` of the restriction to `Z₁`
of the product `N ≅ Λ_U ⊗ N ⟶ Ri₁_! Ri₁^! M ⊗ N ⟶ Ri₁_! Ri₁^! (M ⊗ N)` with `α`, and by the
composition isomorphism `Ri₁^! ⋙ Rj^! ≅ Ri^!` conjugate to `Ri_! ≅ R(j ≫ i₁)_! ≅ Rj_! ⋙ Ri₁_!`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekCompIsoOfEq`).

The main ingredients are:

* `AlgebraicGeometry.Etale.supportedRestrictionMap_comp_rightDerivedLowerShriekCompIso_hom_app`:
  the restriction maps are compatible with composition of closed immersions;
* `AlgebraicGeometry.Etale.supportedClassMap_leftDerivedUpperStar_comp_supportedPullbackForget`:
  the adjoint along `i = j ≫ i₁` of a class is computed by restricting it to `Z₁`;
* `AlgebraicGeometry.Etale.projectionMap_app_app_comp_map_rightDerivedUpperShriekTensorMap`:
  the product with coefficients is the projection map followed by `Ri₁_!` of the tensor map
  `Ri₁^! M ⊗ Li₁^* N ⟶ Ri₁^! (M ⊗ N)`, which relates the formula to the canonical tensor map.
-/

@[expose] public section
universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable (Λ : Type (u + 1)) [CommRing Λ]

section Restriction

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

@[reassoc]
lemma leftDerivedUpperStar_map_rightDerivedLowerShriek_map_comp_counit
    {Y Y' : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (f : Y ⟶ Y') :
    (L((i)^*[ModuleCat.{u + 1} Λ])).map ((R(i)_![ModuleCat.{u + 1} Λ]).map f) ≫
        (L((i)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.app Y') ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).counit.app Y' =
      ((L((i)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.app Y) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).counit.app Y) ≫ f := by
  have h₁ :=
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.naturality f
  have h₂ := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).counit.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h₁ h₂
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, Category.assoc]

lemma leftDerivedUpperStar_map_supportedRestrictionMap_comp_counit :
    (L((i)^*[ModuleCat.{u + 1} Λ])).map (supportedRestrictionMap Λ i) ≫
        (L((i)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.app _) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).counit.app
          (constantComplex Λ Z) =
      (leftDerivedUpperStarConstantComplexIso Λ i).hom := by
  have hu := unit_comp_map_comp_inv_eq_supportedRestrictionMap_comp Λ i (𝟙 (constantComplex Λ Z))
  rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id] at hu
  rw [← hu]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (L((i)^*[ModuleCat.{u + 1} Λ]))
      ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).inv.app _),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have h₂ := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).counit.naturality
    (leftDerivedUpperStarConstantComplexIso Λ i).hom
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h₂
  rw [h₂, Adjunction.left_triangle_components_assoc]

/-- The restriction map `Λ_X ⟶ Ri_! Λ_Z` is the adjoint of `Li^* Λ_X ≅ Λ_Z` under `Li^* ⊣ Ri_*`,
read through `Ri_! ≅ Ri_*`. -/
lemma supportedRestrictionMap_eq_homEquiv :
    supportedRestrictionMap Λ i =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).homEquiv _ _
          (leftDerivedUpperStarConstantComplexIso Λ i).hom ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).inv.app
          (constantComplex Λ Z) := by
  have hui := unit_comp_map_comp_inv_eq_supportedRestrictionMap_comp Λ i
    (𝟙 (constantComplex Λ Z))
  rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id] at hui
  rw [← hui, Adjunction.homEquiv_unit, Category.assoc]

end Restriction

section General

variable {C D : Type*} [Category C] [Category D]

lemma _root_.CategoryTheory.Adjunction.homEquiv_comp_conjugateIsoEquiv_inv_app {L₁ L₂ : C ⥤ D}
    {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ≅ L₁) {X : C} {Y : D}
    (g : L₂.obj X ⟶ Y) :
    adj₂.homEquiv X Y g ≫ (conjugateIsoEquiv adj₁ adj₂ α).inv.app Y =
      adj₁.homEquiv X Y (α.inv.app X ≫ g) := by
  have h := unit_conjugateEquiv adj₂ adj₁ α.inv X
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    (conjugateIsoEquiv adj₁ adj₂ α).inv.naturality g, conjugateIsoEquiv_apply_inv, ← Category.assoc,
    h, Category.assoc, Functor.map_comp]


lemma _root_.CategoryTheory.Adjunction.map_homEquiv_comp_counit {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) {X : C} {Y : D} (g : F.obj X ⟶ Y) :
    F.map (adj.homEquiv X Y g) ≫ adj.counit.app Y = g := by
  simp [Adjunction.homEquiv_unit]

lemma _root_.CategoryTheory.Functor.eq_comp_map_comp_hom_of_comp_map_comp_eq (F : C ⥤ D)
    {X Y Y' : C} {W T : D} {a : W ⟶ F.obj X} {θ : X ⟶ Y} {ε : Y ⟶ Y'} {θ' : X ⟶ Y'}
    {b : W ⟶ T} {c : F.obj Y' ≅ T} (h₁ : (a ≫ F.map θ) ≫ F.map ε = b ≫ c.inv)
    (h₃ : θ ≫ ε = θ') : b = a ≫ F.map θ' ≫ c.hom := by
  rw [← h₃, Functor.map_comp, ← Category.assoc, ← Category.assoc, h₁, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

lemma _root_.CategoryTheory.Adjunction.homEquiv_map_comp_counit {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) {X : C} {Y : D} (f : X ⟶ G.obj Y) :
    adj.homEquiv X Y (F.map f ≫ adj.counit.app Y) = f := by
  simp [Adjunction.homEquiv_unit]

end General

section Composition

variable [Finite Λ] {U Z₁ Z : Scheme.{u}} (i₁ : Z₁ ⟶ U) (j : Z ⟶ Z₁) (i : Z ⟶ U)
  (hi : j ≫ i₁ = i) [IsClosedImmersion i₁] [IsClosedImmersion j] [IsClosedImmersion i]

lemma hc'_aux :
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).inv.app
        (constantComplex Λ Z) ≫
      (rightDerivedLowerShriekCongrIso Λ hi).inv.app (constantComplex Λ Z) ≫
      (rightDerivedLowerShriekCompIso Λ j i₁).hom.app (constantComplex Λ Z) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
          ((R(j)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ Z)) =
      (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) j i₁ i hi).inv.app
          (constantComplex Λ Z) ≫
        (R((i₁)_*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j).inv.app
            (constantComplex Λ Z)) := by
  have hc := rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar_of_eq Λ j i₁ i hi
    (constantComplex Λ Z)
  rw [← cancel_mono ((R((i₁)_*[ModuleCat.{u + 1} Λ])).map
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j).hom.app
      (constantComplex Λ Z))), Category.assoc, Category.assoc, Category.assoc, hc,
    Iso.inv_hom_id_app_assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id]
  erw [Category.comp_id]

omit [Finite Λ] [IsClosedImmersion i₁] [IsClosedImmersion j] [IsClosedImmersion i] in
lemma homEquiv_comp_rightDerivedLowerStarCompIsoOfComp_inv_app
    {K : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {B : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (g : (L((i)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ B) :
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).homEquiv K B g ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) j i₁ i hi).inv.app B :
          K ⟶ (R((i₁)_*[ModuleCat.{u + 1} Λ])).obj ((R((j)_*[ModuleCat.{u + 1} Λ])).obj B)) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).homEquiv _ _
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).homEquiv _ _
          ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) j i₁ i hi.symm).inv.app K ≫ g)) := by
  rw [rightDerivedLowerStarCompIsoOfComp, Adjunction.homEquiv_comp_conjugateIsoEquiv_inv_app,
    Adjunction.comp_homEquiv]
  rfl

omit [Finite Λ] [IsClosedImmersion i₁] [IsClosedImmersion i] in
lemma homEquiv_homEquiv_comp_map_inv_app :
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).homEquiv _ _
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).homEquiv _ _
          ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) j i₁ i hi.symm).inv.app
              (constantComplex Λ U) ≫
            (leftDerivedUpperStarConstantComplexIso Λ i).hom)) ≫
        (R((i₁)_*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j).inv.app
            (constantComplex Λ Z)) :
          constantComplex Λ U ⟶ (R((i₁)_*[ModuleCat.{u + 1} Λ])).obj
            ((R(j)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ Z))) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).homEquiv _ _
          ((leftDerivedUpperStarConstantComplexIso Λ i₁).hom ≫ supportedRestrictionMap Λ j) := by
  have hk := congrArg Iso.hom (leftDerivedUpperStarConstantComplexIso_comp Λ j i₁ i hi.symm)
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at hk
  rw [← Adjunction.homEquiv_naturality_right, supportedRestrictionMap_eq_homEquiv Λ j,
    ← Category.assoc, ← Adjunction.homEquiv_naturality_left, hk, Iso.inv_hom_id_app_assoc]

lemma supportedRestrictionMap_comp_rightDerivedLowerShriekCompIso_aux
    (w : constantComplex Λ U ⟶ (R((i)_*[ModuleCat.{u + 1} Λ])).obj (constantComplex Λ Z))
    (hw : supportedRestrictionMap Λ i = w ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).inv.app
          (constantComplex Λ Z))
    (E : constantComplex Λ U ⟶
      (R((i₁)_*[ModuleCat.{u + 1} Λ])).obj
        ((R((j)_*[ModuleCat.{u + 1} Λ])).obj (constantComplex Λ Z)))
    (hE : w ≫ (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) j i₁ i hi).inv.app
          (constantComplex Λ Z) = E)
    (T : constantComplex Λ U ⟶
      (R((i₁)_*[ModuleCat.{u + 1} Λ])).obj
        ((R(j)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ Z)))
    (hT : E ≫ (R((i₁)_*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j).inv.app
            (constantComplex Λ Z)) = T) :
    supportedRestrictionMap Λ i ≫
      (rightDerivedLowerShriekCongrIso Λ hi).inv.app (constantComplex Λ Z) ≫
        (rightDerivedLowerShriekCompIso Λ j i₁).hom.app (constantComplex Λ Z) ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
            ((R(j)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ Z)) = T := by
  rw [hw, Category.assoc, hc'_aux, reassoc_of% hE, hT]

theorem supportedRestrictionMap_comp_rightDerivedLowerShriekCompIso_hom_app :
    supportedRestrictionMap Λ i ≫
      (rightDerivedLowerShriekCongrIso Λ hi).inv.app (constantComplex Λ Z) ≫
        (rightDerivedLowerShriekCompIso Λ j i₁).hom.app (constantComplex Λ Z) ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
            ((R(j)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ Z)) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).homEquiv _ _
          ((leftDerivedUpperStarConstantComplexIso Λ i₁).hom ≫ supportedRestrictionMap Λ j) :=
  supportedRestrictionMap_comp_rightDerivedLowerShriekCompIso_aux Λ i₁ j i hi _
    (supportedRestrictionMap_eq_homEquiv Λ i) _
    (homEquiv_comp_rightDerivedLowerStarCompIsoOfComp_inv_app Λ i₁ j i hi _) _
    (homEquiv_homEquiv_comp_map_inv_app Λ i₁ j i hi)

/-- The composition isomorphism `Ri₁^! ⋙ Rj^! ≅ Ri^!` for `j ≫ i₁ = i`, conjugate to
`Ri_! ≅ R(j ≫ i₁)_! ≅ Rj_! ⋙ Ri₁_!`. -/
noncomputable def rightDerivedUpperShriekCompIsoOfEq :
    R(i₁)^![Λ] ⋙ R(j)^![Λ] ≅ R(i)^![Λ] :=
  conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ j).comp
    (rightDerivedUpperShriekAdjunction Λ i₁)) (rightDerivedUpperShriekAdjunction Λ i)
    ((rightDerivedLowerShriekCongrIso Λ hi).symm ≪≫ rightDerivedLowerShriekCompIso Λ j i₁)

lemma map_rightDerivedUpperShriekCompIsoOfEq_hom_app_comp_counit
    (K : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(i)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekCompIsoOfEq Λ i₁ j i hi).hom.app K) ≫
        (rightDerivedUpperShriekAdjunction Λ i).counit.app K =
      (rightDerivedLowerShriekCongrIso Λ hi).inv.app ((R(j)^![Λ]).obj ((R(i₁)^![Λ]).obj K)) ≫
        (rightDerivedLowerShriekCompIso Λ j i₁).hom.app ((R(j)^![Λ]).obj ((R(i₁)^![Λ]).obj K)) ≫
        (R(i₁)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedUpperShriekAdjunction Λ j).counit.app
          ((R(i₁)^![Λ]).obj K)) ≫ (rightDerivedUpperShriekAdjunction Λ i₁).counit.app K := by
  rw [rightDerivedUpperShriekCompIsoOfEq, conjugateIsoEquiv_apply_hom, conjugateEquiv_counit,
    Adjunction.comp_counit_app]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  rfl

lemma supportedForget_eq (hsub : Set.range i.base ⊆ Set.range i₁.base)
    (K : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    supportedForget Λ i i₁ hsub K =
      (rightDerivedLowerShriekCongrIso Λ hi).inv.app ((R(i)^![Λ]).obj K) ≫
        (rightDerivedLowerShriekCompIso Λ j i₁).hom.app ((R(i)^![Λ]).obj K) ≫
        (R(i₁)_![ModuleCat.{u + 1} Λ]).map ((R(j)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedUpperShriekCompIsoOfEq Λ i₁ j i hi).inv.app K) ≫
          (rightDerivedUpperShriekAdjunction Λ j).counit.app ((R(i₁)^![Λ]).obj K)) := by
  refine (existsUnique_supportedForget Λ i i₁ hsub K).unique
    (supportedForget_comp_counit Λ i i₁ hsub K) ?_
  have h₁ := (rightDerivedLowerShriekCongrIso Λ hi).inv.naturality
    ((rightDerivedUpperShriekCompIsoOfEq Λ i₁ j i hi).inv.app K)
  have h₂ := (rightDerivedLowerShriekCompIso Λ j i₁).hom.naturality
    ((rightDerivedUpperShriekCompIsoOfEq Λ i₁ j i hi).inv.app K)
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  have h₃ := map_rightDerivedUpperShriekCompIsoOfEq_hom_app_comp_counit Λ i₁ j i hi K
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, ← reassoc_of% h₂,
    ← reassoc_of% h₁, ← h₃, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

lemma supportedPullbackForget_comp_map (hsub : Set.range i.base ⊆ Set.range i₁.base)
    (hd : Disjoint (Set.range (j.openComplement.ι ≫ i₁).base) (Set.range i.base))
    (K : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    supportedPullbackForget Λ i i₁ j hsub hd K ≫
        (R(j)_![ModuleCat.{u + 1} Λ]).map ((R(j)^![Λ]).map
          ((L((i₁)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
              ((R(i₁)^![Λ]).obj K)) ≫
            (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).counit.app
              ((R(i₁)^![Λ]).obj K))) =
      (L((i₁)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekCongrIso Λ hi).inv.app ((R(i)^![Λ]).obj K) ≫
            (rightDerivedLowerShriekCompIso Λ j i₁).hom.app ((R(i)^![Λ]).obj K)) ≫
        (L((i₁)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
              ((R(j)_![ModuleCat.{u + 1} Λ]).obj ((R(i)^![Λ]).obj K))) ≫
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).counit.app
            ((R(j)_![ModuleCat.{u + 1} Λ]).obj ((R(i)^![Λ]).obj K)) ≫
        (R(j)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedUpperShriekCompIsoOfEq Λ i₁ j i hi).inv.app K) := by
  refine (existsUnique_comp_counit_of_isZero Λ j j.openComplement.ι
    j.range_eq_compl_range_openComplement_ι
    (isZero_leftDerivedUpperStar_openComplement_leftDerivedUpperStar_of_disjoint
      (ModuleCat.{u + 1} Λ) i₁ i j hd _)
    ((L((i₁)^*[ModuleCat.{u + 1} Λ])).map (supportedForget Λ i i₁ hsub K) ≫
      (L((i₁)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
              ((R(i₁)^![Λ]).obj K)) ≫
            (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).counit.app
              ((R(i₁)^![Λ]).obj K))).unique ?_ ?_
  · have hn := (rightDerivedUpperShriekAdjunction Λ j).counit.naturality
      ((L((i₁)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
              ((R(i₁)^![Λ]).obj K)) ≫
            (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).counit.app
              ((R(i₁)^![Λ]).obj K))
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hn
    rw [Category.assoc]
    erw [hn]
    rw [supportedPullbackForget_comp_counit_assoc]
  · rw [supportedForget_eq Λ i₁ j i hi hsub K]
    simp only [Functor.map_comp, Category.assoc]
    rw [leftDerivedUpperStar_map_rightDerivedLowerShriek_map_comp_counit Λ i₁
      (Y := (R(j)_![ModuleCat.{u + 1} Λ]).obj ((R(j)^![Λ]).obj ((R(i₁)^![Λ]).obj K)))
      (Y' := (R(i₁)^![Λ]).obj K)
      ((rightDerivedUpperShriekAdjunction Λ j).counit.app ((R(i₁)^![Λ]).obj K))]
    simp only [Category.assoc]
    rw [leftDerivedUpperStar_map_rightDerivedLowerShriek_map_comp_counit_assoc Λ i₁
      (Y' := (R(j)_![ModuleCat.{u + 1} Λ]).obj ((R(j)^![Λ]).obj ((R(i₁)^![Λ]).obj K)))]
    rfl

lemma leftDerivedUpperStar_map_supportedRestrictionMap_comp_rightDerivedLowerShriekCompIso :
    (leftDerivedUpperStarConstantComplexIso Λ i₁).inv ≫
        (L((i₁)^*[ModuleCat.{u + 1} Λ])).map (supportedRestrictionMap Λ i ≫
          (rightDerivedLowerShriekCongrIso Λ hi).inv.app (constantComplex Λ Z) ≫
            (rightDerivedLowerShriekCompIso Λ j i₁).hom.app (constantComplex Λ Z)) ≫
        (L((i₁)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
            ((R(j)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ Z))) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).counit.app
          ((R(j)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ Z)) =
      supportedRestrictionMap Λ j := by
  rw [← Functor.map_comp_assoc, Category.assoc, Category.assoc,
    supportedRestrictionMap_comp_rightDerivedLowerShriekCompIso_hom_app Λ i₁ j i hi,
    Adjunction.map_homEquiv_comp_counit, Iso.inv_hom_id_assoc]

lemma supportedTranspose_leftDerivedUpperStar_map_comp
    {B : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (γ : constantComplex Λ U ⟶ (R(i)_![ModuleCat.{u + 1} Λ]).obj B) :
    supportedTranspose Λ j ((leftDerivedUpperStarConstantComplexIso Λ i₁).inv ≫
        (L((i₁)^*[ModuleCat.{u + 1} Λ])).map (γ ≫
          (rightDerivedLowerShriekCongrIso Λ hi).inv.app B ≫
            (rightDerivedLowerShriekCompIso Λ j i₁).hom.app B) ≫
        (L((i₁)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
            ((R(j)_![ModuleCat.{u + 1} Λ]).obj B)) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).counit.app
          ((R(j)_![ModuleCat.{u + 1} Λ]).obj B)) =
      supportedTranspose Λ i γ := by
  have hγ := supportedRestrictionMap_comp_map_supportedTranspose Λ i γ
  have h₁ := (rightDerivedLowerShriekCongrIso Λ hi).inv.naturality (supportedTranspose Λ i γ)
  have h₂ := (rightDerivedLowerShriekCompIso Λ j i₁).hom.naturality (supportedTranspose Λ i γ)
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  have key : (leftDerivedUpperStarConstantComplexIso Λ i₁).inv ≫
        (L((i₁)^*[ModuleCat.{u + 1} Λ])).map (γ ≫
          (rightDerivedLowerShriekCongrIso Λ hi).inv.app B ≫
            (rightDerivedLowerShriekCompIso Λ j i₁).hom.app B) ≫
        (L((i₁)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
            ((R(j)_![ModuleCat.{u + 1} Λ]).obj B)) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).counit.app
          ((R(j)_![ModuleCat.{u + 1} Λ]).obj B) =
      supportedRestrictionMap Λ j ≫
        (R(j)_![ModuleCat.{u + 1} Λ]).map (supportedTranspose Λ i γ) := by
    conv_lhs => rw [← hγ]
    rw [Category.assoc, reassoc_of% h₁, h₂]
    simp only [Functor.map_comp, Category.assoc]
    rw [leftDerivedUpperStar_map_rightDerivedLowerShriek_map_comp_counit Λ i₁
        (Y := (R(j)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ Z))
        (Y' := (R(j)_![ModuleCat.{u + 1} Λ]).obj B),
      ← leftDerivedUpperStar_map_supportedRestrictionMap_comp_rightDerivedLowerShriekCompIso Λ i₁ j
        i hi]
    simp only [Functor.map_comp, Category.assoc]
  rw [key, supportedTranspose_comp, supportedTranspose_supportedRestrictionMap, Category.id_comp]

theorem supportedClassMap_leftDerivedUpperStar_comp_supportedPullbackForget
    (hsub : Set.range i.base ⊆ Set.range i₁.base)
    (hd : Disjoint (Set.range (j.openComplement.ι ≫ i₁).base) (Set.range i.base))
    {K : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (γ : constantComplex Λ U ⟶ (R(i)_![ModuleCat.{u + 1} Λ]).obj ((R(i)^![Λ]).obj K)) :
    supportedClassMap Λ j ((leftDerivedUpperStarConstantComplexIso Λ i₁).inv ≫
        (L((i₁)^*[ModuleCat.{u + 1} Λ])).map γ ≫ supportedPullbackForget Λ i i₁ j hsub hd K) ≫
        (R(j)^![Λ]).map ((L((i₁)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
              ((R(i₁)^![Λ]).obj K)) ≫
            (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).counit.app
              ((R(i₁)^![Λ]).obj K)) =
      supportedClassMap Λ i γ ≫ (rightDerivedUpperShriekCompIsoOfEq Λ i₁ j i hi).inv.app K := by
  rw [supportedClassMap_eq_supportedTranspose, supportedClassMap_eq_supportedTranspose,
    ← supportedTranspose_comp, Category.assoc, Category.assoc,
    supportedPullbackForget_comp_map Λ i₁ j i hi hsub hd K,
    ← supportedTranspose_leftDerivedUpperStar_map_comp Λ i₁ j i hi γ, ← supportedTranspose_comp]
  simp only [Functor.map_comp, Category.assoc]

end Composition

section Cup

variable [Finite Λ] {U Z₁ Z₂ Z : Scheme.{u}}

lemma leftDerivedUpperStar_map_comp_counit_eq_supportedClassMap (i₁ : Z₁ ⟶ U)
    [IsClosedImmersion i₁] {M : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (α : constantComplex Λ U ⟶ (R(i₁)_![ModuleCat.{u + 1} Λ]).obj ((R(i₁)^![Λ]).obj M)) :
    (L((i₁)^*[ModuleCat.{u + 1} Λ])).map α ≫
        (L((i₁)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
            ((R(i₁)^![Λ]).obj M)) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).counit.app
          ((R(i₁)^![Λ]).obj M) =
      (leftDerivedUpperStarConstantComplexIso Λ i₁).hom ≫ supportedClassMap Λ i₁ α := by
  have hα := supportedRestrictionMap_comp_map_supportedTranspose Λ i₁ α
  rw [← supportedClassMap_eq_supportedTranspose] at hα
  conv_lhs => rw [← hα]
  rw [Functor.map_comp, Category.assoc,
    leftDerivedUpperStar_map_rightDerivedLowerShriek_map_comp_counit, ← Category.assoc,
    leftDerivedUpperStar_map_supportedRestrictionMap_comp_counit]

omit [Finite Λ] in
lemma rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_app_eq_compactificationForgetSupports
    (i₁ : Z₁ ⟶ U)
    [IsClosedImmersion i₁]
    (A : DerivedCategory (Sheaf Z₁.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app A =
      (compactificationForgetSupports (ModuleCat.{u + 1} Λ)
        (HasCompactification.compactification i₁)).app A := by
  rw [rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_eq_compactificationForgetSupports]

omit [Finite Λ] in
/-- The projection map of a closed immersion `i` and the direct-image projection map agree
through `Ri_! ≅ Ri_*`. -/
@[reassoc]
lemma projectionMap_app_app_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar (i₁ : Z₁ ⟶ U)
    [IsClosedImmersion i₁] (A : DerivedCategory (Sheaf Z₁.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((projectionMap (ModuleCat.{u + 1} Λ) i₁).app A).app N ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
          (((derivedTensor (ModuleCat.{u + 1} Λ) Z₁).obj A).obj
            ((L((i₁)^*[ModuleCat.{u + 1} Λ])).obj N)) =
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app A ▷ N ≫
        ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) i₁).app A).app N := by
  have h := projectionMapOfCompactification_comp_compactificationForgetSupports
    (ModuleCat.{u + 1} Λ) (HasCompactification.compactification i₁) A N
  rw [derivedTensor_map_app] at h
  rw [rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_app_eq_compactificationForgetSupports,
    rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_app_eq_compactificationForgetSupports]
  exact h

/-- The supported product with coefficients `Ri_! Ri^! M ⊗ N ⟶ Ri_! Ri^! (M ⊗ N)` is the
projection map followed by `Ri_!` of the tensor map `Ri^! M ⊗ Li^* N ⟶ Ri^! (M ⊗ N)`. -/
lemma projectionMap_app_app_comp_map_rightDerivedUpperShriekTensorMap (i₁ : Z₁ ⟶ U)
    [IsClosedImmersion i₁]
    (M N : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((projectionMap (ModuleCat.{u + 1} Λ) i₁).app ((R(i₁)^![Λ]).obj M)).app N ≫
        (R(i₁)_![ModuleCat.{u + 1} Λ]).map (rightDerivedUpperShriekTensorMap i₁ M N) =
      supportedTensorRight Λ i₁ M N := by
  refine ((existsUnique_supportedTensorRight Λ i₁ M N).unique ?_
    (supportedTensorRight_comp_counit Λ i₁ M N))
  have h := Adjunction.map_projectionTensorMap_comp_counit (rightDerivedUpperShriekAdjunction Λ i₁)
    (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) i₁).app M).app N) M N
  rw [Category.assoc]
  erw [h]
  rw [IsIso.hom_inv_id_assoc, derivedTensorHom_eq_tensorHom, tensorHom_id]

theorem supportedClassMap_cupWithSupports
    (i₁ : Z₁ ⟶ U) (i₂ : Z₂ ⟶ U) (i : Z ⟶ U) (j : Z ⟶ Z₁) (g : Z ⟶ Z₂)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] [IsClosedImmersion i] [IsClosedImmersion j]
    (hg : IsPullback g j i₂ i₁) (hi : j ≫ i₁ = i)
    (h : Set.range i.base = Set.range i₁.base ∩ Set.range i₂.base)
    {M N : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (L' : DerivedCategory (Sheaf Z₁.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (τ : (L((i₁)^*[ModuleCat.{u + 1} Λ])).obj N ≅ L')
    (Δ : constantComplex Λ U ⟶
      ((derivedTensor (ModuleCat.{u + 1} Λ) U).obj (constantComplex Λ U)).obj
        (constantComplex Λ U))
    (hΔ : Δ ≫ (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) U _).hom = 𝟙 _)
    (α : constantComplex Λ U ⟶
      (R(i₁)_![ModuleCat.{u + 1} Λ]).obj ((R(i₁)^![Λ]).obj M))
    (β : constantComplex Λ U ⟶
      (R(i₂)_![ModuleCat.{u + 1} Λ]).obj ((R(i₂)^![Λ]).obj N)) :
    supportedClassMap Λ i (cupWithSupports Λ i₁ i₂ i h Δ α β) =
      supportedClassMap Λ j (restrictSupportedClass Λ i₁ i₂ j g hg
          (leftDerivedUpperStarConstantComplexIso Λ i₁).inv τ β) ≫
        (R(j)^![Λ]).map ((τ.inv ≫ (L((i₁)^*[ModuleCat.{u + 1} Λ])).map
            ((derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) U N).inv ≫
              derivedTensorHom (ModuleCat.{u + 1} Λ) α (𝟙 N) ≫ supportedTensorRight Λ i₁ M N)) ≫
          (L((i₁)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i₁).hom.app
              ((R(i₁)^![Λ]).obj (((derivedTensor (ModuleCat.{u + 1} Λ) U).obj M).obj N))) ≫
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i₁).counit.app
            ((R(i₁)^![Λ]).obj (((derivedTensor (ModuleCat.{u + 1} Λ) U).obj M).obj N))) ≫
        (rightDerivedUpperShriekCompIsoOfEq Λ i₁ j i hi).hom.app
          (((derivedTensor (ModuleCat.{u + 1} Λ) U).obj M).obj N) := by
  have hsub : Set.range i.base ⊆ Set.range i₁.base := h ▸ Set.inter_subset_left
  have hd := disjoint_range_openComplement_ι_comp_of_isPullback_of_subset hg
    (h ▸ Set.inter_subset_right)
  have hΔ' : Δ = (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) U _).inv :=
    (Iso.comp_hom_eq_id _).1 hΔ
  have hcup : cupWithSupports Λ i₁ i₂ i h Δ α β =
      β ≫ (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) U _).inv ≫
        derivedTensorHom (ModuleCat.{u + 1} Λ) α (𝟙 _) ≫
          supportedProduct Λ i₁ i₂ i h M N := by
    have : derivedTensorHom (ModuleCat.{u + 1} Λ) α β =
        derivedTensorHom (ModuleCat.{u + 1} Λ) (𝟙 _) β ≫
          derivedTensorHom (ModuleCat.{u + 1} Λ) α (𝟙 _) := by
      rw [derivedTensorHom_comp, Category.id_comp, Category.comp_id]
    rw [cupWithSupports_eq, hΔ', this, Category.assoc,
      derivedTensorLeftUnitor_inv_comp_derivedTensorHom_constantComplex_assoc]
  have h₁ := supportedClassMap_leftDerivedUpperStar_comp_supportedPullbackForget Λ i₁ j i hi hsub
    hd (cupWithSupports Λ i₁ i₂ i h Δ α β)
  have h₂ := leftDerivedUpperStar_map_supportedProduct_comp Λ i₁ i₂ i h j g hg M N L' τ α
  have L1 : (leftDerivedUpperStarConstantComplexIso Λ i₁).inv ≫
      (L((i₁)^*[ModuleCat.{u + 1} Λ])).map (cupWithSupports Λ i₁ i₂ i h Δ α β) ≫
        supportedPullbackForget Λ i i₁ j hsub hd
          (((derivedTensor (ModuleCat.{u + 1} Λ) U).obj M).obj N) =
      restrictSupportedClass Λ i₁ i₂ j g hg (leftDerivedUpperStarConstantComplexIso Λ i₁).inv τ β ≫
        (R(j)_![ModuleCat.{u + 1} Λ]).map ((R(j)^![Λ]).map (τ.inv ≫
          (L((i₁)^*[ModuleCat.{u + 1} Λ])).map
            ((derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) U N).inv ≫
              derivedTensorHom (ModuleCat.{u + 1} Λ) α (𝟙 N) ≫
                supportedTensorRight Λ i₁ M N))) := by
    rw [hcup, restrictSupportedClass]
    simp only [Functor.map_comp, Category.assoc] at h₂ ⊢
    rw [h₂]
  rw [L1, supportedClassMap_eq_supportedTranspose, supportedTranspose_comp,
    ← supportedClassMap_eq_supportedTranspose] at h₁
  exact CategoryTheory.Functor.eq_comp_map_comp_hom_of_comp_map_comp_eq (R(j)^![Λ])
    (c := (rightDerivedUpperShriekCompIsoOfEq Λ i₁ j i hi).app _) h₁ rfl

end Cup

end Etale

end AlgebraicGeometry
