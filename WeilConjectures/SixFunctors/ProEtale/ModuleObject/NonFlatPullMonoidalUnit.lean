/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalIso
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.UnitOfCounit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullMonoidal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence

/-!
# The derived (Pull) isomorphism is compatible with the unit comparisons

Let `a : Λ ⟶ Λ'` be a morphism of commutative condensed rings, not necessarily flat, write
`T = L(Ext_a) = Λ' ⊗ᴸ_Λ -` for the derived extensions of scalars and let `f : X ⟶ Y` be a
morphism of schemes. The derived (Pull) isomorphism `Lf^* ⋙ T ≅ T ⋙ Lf^*`
(`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso`) carries the composite
`T(Lf^* Λ_Y) ⟶ T Λ_X ⟶ Λ'_X` of the unit comparisons to `Lf^*(T Λ_Y) ⟶ Lf^* Λ'_Y ⟶ Λ'_X`
(`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso_hom_app_unit`).

Through the counits of the left derived functors, the derived (Pull) isomorphism is the underived
one (`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIsoFac`), which is monoidal
(`ProEtale.CondensedRing.isMonoidal_pullIso_hom`), so this is an instance of
`CategoryTheory.Functor.app_unit_comp_map_comp_eq_of_counit`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [MonoidalCategory C] [MonoidalCategory D] [HasZeroObject C] [HasZeroObject D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ : GradedObject ℤ D), X₁.HasTensor X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  (G : C ⥤ D) [G.Additive] [G.Monoidal]
  [∀ j, PreservesColimitsOfShape
    (Discrete (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {j})) G]

/-- The morphism `G(𝟙[0]) ⟶ 𝟙[0]` of the homotopy category induced by the inverse of the unit
comparison of a strong monoidal functor `G` is the unit comparison of `G` on the homotopy
categories. -/
lemma mapHomotopyCategorySingleHom_εIso_inv :
    mapHomotopyCategorySingleHom G (Monoidal.εIso G).inv =
      OplaxMonoidal.η (G.mapHomotopyCategory (.up ℤ)) := by
  rw [mapHomotopyCategorySingleHom, mapHomotopyCategoryFactors_hom_app_eq_id]
  exact (Category.id_comp _).trans rfl

section UnitOfCounit

variable {HC HD HD' HE C D D' E : Type*} [Category* HC] [Category* HD] [Category* HD']
  [Category* HE] [Category* C] [Category* D] [Category* D'] [Category* E]
  {QC : HC ⥤ C} {QD : HD ⥤ D} {QD' : HD' ⥤ D'} {QE : HE ⥤ E}
  {F₁ : HC ⥤ HD} {F₂ : HD ⥤ HE} {G₁ : HC ⥤ HD'} {G₂ : HD' ⥤ HE}
  {LF₁ : C ⥤ D} {LF₂ : D ⥤ E} {LG₁ : C ⥤ D'} {LG₂ : D' ⥤ E}
  (cF₁ : QC ⋙ LF₁ ⟶ F₁ ⋙ QD) (cF₂ : QD ⋙ LF₂ ⟶ F₂ ⋙ QE)
  (cG₁ : QC ⋙ LG₁ ⟶ G₁ ⋙ QD') (cG₂ : QD' ⋙ LG₂ ⟶ G₂ ⋙ QE)
  {oHC : HC} {oHD : HD} {oHD' : HD'} {oHE : HE}
  (ηF₁ : F₁.obj oHC ⟶ oHD) (ηF₂ : F₂.obj oHD ⟶ oHE) (ηG₁ : G₁.obj oHC ⟶ oHD')
  (ηG₂ : G₂.obj oHD' ⟶ oHE)

/-- `CategoryTheory.Functor.app_unit_comp_map_comp_eq_of_counit` when the units of the derived
categories are the images of the units of the homotopy categories. -/
lemma app_unit_comp_map_comp_eq_of_counit_of_obj (α : LG₁ ⋙ LG₂ ≅ LF₁ ⋙ LF₂)
    (t : ∀ X : HC, G₂.obj (G₁.obj X) ⟶ F₂.obj (F₁.obj X))
    (hα : ∀ X, α.hom.app (QC.obj X) ≫ LF₂.map (cF₁.app X) ≫ cF₂.app (F₁.obj X) =
      LG₂.map (cG₁.app X) ≫ cG₂.app (G₁.obj X) ≫ QE.map (t X))
    (ht : t oHC ≫ F₂.map ηF₁ ≫ ηF₂ = G₂.map ηG₁ ≫ ηG₂) :
    α.hom.app (QC.obj oHC) ≫ LF₂.map (cF₁.app oHC ≫ QD.map ηF₁) ≫ cF₂.app oHD ≫ QE.map ηF₂ =
      LG₂.map (cG₁.app oHC ≫ QD'.map ηG₁) ≫ cG₂.app oHD' ≫ QE.map ηG₂ := by
  simpa using app_unit_comp_map_comp_eq_of_counit cF₁ cF₂ cG₁ cG₂ (Iso.refl (QC.obj oHC))
    (Iso.refl (QD.obj oHD)) (Iso.refl (QD'.obj oHD')) (Iso.refl (QE.obj oHE)) ηF₁ ηF₂ ηG₁ ηG₂ α
    t hα ht

end UnitOfCounit

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme Functor.OplaxMonoidal

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The underived (Pull) isomorphism is compatible with the unit comparisons on the homotopy
categories. -/
lemma pullIsoHomotopy_app_unit_comp_η :
    letI := Mod.extendScalarsMonoidal (coefficientMap a X)
    letI := Mod.extendScalarsMonoidal (coefficientMap a Y)
    (pullIsoHomotopy a f).app (𝟙_ _) ≫
        (((f)^*⟦Λ'⟧).mapHomotopyCategory (.up ℤ)).map
          (η ((Mod.extendScalars (coefficientMap a Y)).mapHomotopyCategory (.up ℤ))) ≫
        η (((f)^*⟦Λ'⟧).mapHomotopyCategory (.up ℤ)) =
      ((Mod.extendScalars (coefficientMap a X)).mapHomotopyCategory (.up ℤ)).map
          (η (((f)^*⟦Λ⟧).mapHomotopyCategory (.up ℤ))) ≫
        η ((Mod.extendScalars (coefficientMap a X)).mapHomotopyCategory (.up ℤ)) := by
  let := Mod.extendScalarsMonoidal (coefficientMap a X)
  let := Mod.extendScalarsMonoidal (coefficientMap a Y)
  have := isMonoidal_pullIso_hom a f
  rw [Functor.mapHomotopyCategory_map_η_comp_η, Functor.mapHomotopyCategory_map_η_comp_η,
    pullIsoHomotopy, Functor.mapHomotopyCategoryCommIsoHom_app]
  exact Functor.natTransMapHomotopyCategory_app_unit_comp_η (pullIso a f).hom

/-- **The derived (Pull) isomorphism is compatible with the unit comparisons**: for an arbitrary
coefficient change `a`, `Lf^* ⋙ T ≅ T ⋙ Lf^*` carries the composite
`T(Lf^* Λ_Y) ⟶ T Λ_X ⟶ Λ'_X` of the unit comparisons to `Lf^*(T Λ_Y) ⟶ Lf^* Λ'_Y ⟶ Λ'_X`. -/
theorem derivedUpperStarExtendScalarsIso_hom_app_unit :
    letI := Mod.extendScalarsMonoidal (coefficientMap a X)
    letI := Mod.extendScalarsMonoidal (coefficientMap a Y)
    letI := (Mod.extendScalars (coefficientMap a X)).leftDerivedFunctorMonoidal
    letI := (Mod.extendScalars (coefficientMap a Y)).leftDerivedFunctorMonoidal
    (derivedUpperStarExtendScalarsIso a f).hom.app (𝟙_ _) ≫
        L((f)^*⟦Λ'⟧).map (η L(Mod.extendScalars (coefficientMap a Y))) ≫
        (leftDerivedUpperStarUnitIso Λ' f).hom =
      L(Mod.extendScalars (coefficientMap a X)).map (leftDerivedUpperStarUnitIso Λ f).hom ≫
        η L(Mod.extendScalars (coefficientMap a X)) := by
  let := Mod.extendScalarsMonoidal (coefficientMap a X)
  let := Mod.extendScalarsMonoidal (coefficientMap a Y)
  let := (Mod.extendScalars (coefficientMap a X)).leftDerivedFunctorMonoidal
  let := (Mod.extendScalars (coefficientMap a Y)).leftDerivedFunctorMonoidal
  have hX : η L(Mod.extendScalars (coefficientMap a X)) =
      (Mod.extendScalars (coefficientMap a X)).leftDerivedFunctorCounit.app (𝟙_ _) ≫
        DerivedCategory.Qh.map
          (η ((Mod.extendScalars (coefficientMap a X)).mapHomotopyCategory (.up ℤ))) := by
    have h := Functor.leftDerivedFunctorMonoidal_η (Mod.extendScalars (coefficientMap a X))
    erw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  have hY : η L(Mod.extendScalars (coefficientMap a Y)) =
      (Mod.extendScalars (coefficientMap a Y)).leftDerivedFunctorCounit.app (𝟙_ _) ≫
        DerivedCategory.Qh.map
          (η ((Mod.extendScalars (coefficientMap a Y)).mapHomotopyCategory (.up ℤ))) := by
    have h := Functor.leftDerivedFunctorMonoidal_η (Mod.extendScalars (coefficientMap a Y))
    erw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  rw [hX, hY, leftDerivedUpperStarUnitIso_hom_eq, leftDerivedUpperStarUnitIso_hom_eq,
    Functor.mapHomotopyCategorySingleHom_εIso_inv, Functor.mapHomotopyCategorySingleHom_εIso_inv]
  have h := Functor.app_unit_comp_map_comp_eq_of_counit_of_obj
    (Mod.extendScalars (coefficientMap a Y)).leftDerivedFunctorCounit
    ((f)^*⟦Λ'⟧).leftDerivedFunctorCounit
    ((f)^*⟦Λ⟧).leftDerivedFunctorCounit
    (Mod.extendScalars (coefficientMap a X)).leftDerivedFunctorCounit
    (η ((Mod.extendScalars (coefficientMap a Y)).mapHomotopyCategory (.up ℤ)))
    (η (((f)^*⟦Λ'⟧).mapHomotopyCategory (.up ℤ)))
    (η (((f)^*⟦Λ⟧).mapHomotopyCategory (.up ℤ)))
    (η ((Mod.extendScalars (coefficientMap a X)).mapHomotopyCategory (.up ℤ)))
    (derivedUpperStarExtendScalarsIso a f) (fun K ↦ (pullIsoHomotopy a f).app K)
    (derivedUpperStarExtendScalarsIsoFac a f) (pullIsoHomotopy_app_unit_comp_η a f)
  -- `exact h` is slow: the types of the two sides differ by `𝟙_ D` and `Qh.obj 𝟙_`
  refine Eq.trans ?_ (h.trans ?_) <;> rfl

end AlgebraicGeometry.ProEtale.CondensedRing
