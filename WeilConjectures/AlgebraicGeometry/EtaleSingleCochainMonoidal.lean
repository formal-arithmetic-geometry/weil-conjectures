/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.CategoryTheory.GrothendieckAbelian.HasColimitsOfSize
public import WeilConjectures.CategoryTheory.Monoidal.Instances.CochainComplex
public import WeilConjectures.FromJoel.Algebra.Homology.BifunctorSingle
import WeilConjectures.Mathlib.Algebra.Homology.Monoidal

/-! # The canonical monoidal structure on degree-zero cochain complexes

For objects `L`, `M` of a monoidal Grothendieck abelian category, the tensor product of the
complexes `L[0]` and `M[0]` is `(L ⊗ M)[0]` (`CochainComplex.singleTensorSingleIso`). -/

@[expose] public section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

universe u uB
open CategoryTheory MonoidalCategory

namespace CochainComplex

variable {C : Type uB} [Category.{u + 1} C] [Abelian C]
  [IsGrothendieckAbelian.{u + 1} C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalClosed C] [BraidedCategory C]

/-- The tensor product of the complexes `L[0]` and `M[0]` is `(L ⊗ M)[0]`
(Stacks, Tag 06YQ). -/
@[irreducible]
noncomputable def singleTensorSingleIso (L M : C) :
    (HomologicalComplex.single _ (.up ℤ) 0).obj L ⊗
      (HomologicalComplex.single _ (.up ℤ) 0).obj M ≅
        (HomologicalComplex.single _ (.up ℤ) 0).obj (L ⊗ M) :=
  ((CochainComplex.map₂HomologicalComplexObjSingleIso (curriedTensor _) L).app
    ((HomologicalComplex.single _ (.up ℤ) 0).obj M)) ≪≫
    ((HomologicalComplex.singleMapHomologicalComplex (tensorLeft L) (.up ℤ) 0).app M)

/-- The degree `0` component of the inverse of `singleTensorSingleIso`. -/
lemma singleTensorSingleIso_inv_f (L M : C) :
    (singleTensorSingleIso L M).inv.f 0 =
      HomologicalComplex.ιTensorObj
        ((HomologicalComplex.single _ (.up ℤ) 0).obj L)
        ((HomologicalComplex.single _ (.up ℤ) 0).obj M) 0 0 0 rfl := by
  simp [singleTensorSingleIso, CochainComplex.mapBifunctorSingle₁Iso_inv_f,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    HomologicalComplex.single, whiskerLeft_id]

/-- Naturality of `singleTensorSingleIso`. -/
@[reassoc]
lemma singleTensorSingleIso_hom_naturality {L L' M M' : C} (f : L ⟶ L') (g : M ⟶ M') :
    ((HomologicalComplex.single _ (.up ℤ) 0).map f ⊗ₘ
        (HomologicalComplex.single _ (.up ℤ) 0).map g) ≫
      (singleTensorSingleIso L' M').hom =
    (singleTensorSingleIso L M).hom ≫
      (HomologicalComplex.single _ (.up ℤ) 0).map (f ⊗ₘ g) := by
  apply (cancel_epi (singleTensorSingleIso L M).inv).1
  simp only [Iso.inv_hom_id_assoc]
  apply (cancel_mono (singleTensorSingleIso L' M').inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, singleTensorSingleIso_inv_f]
  simp only [tensorHom_def, HomologicalComplex.comp_f]
  erw [CochainComplex.Monoidal.ι_whiskerRight_assoc,
    CochainComplex.ιTensorObj_whiskerLeft_f]
  simp [HomologicalComplex.single, Category.assoc]

end CochainComplex

namespace AlgebraicGeometry.Etale

attribute [local instance] SymmetricCategory.toBraidedCategory

section Cochain

variable {C : Type uB} [Category.{u + 1} C] [Abelian C]
  [IsGrothendieckAbelian.{u + 1} C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [MonoidalClosed C]


private lemma singleTensorSingleIso_associativity
    (L M N : C) :
    (CochainComplex.singleTensorSingleIso L M).hom ▷
        ((HomologicalComplex.single _ (.up ℤ) 0).obj N) ≫
      (CochainComplex.singleTensorSingleIso (L ⊗ M) N).hom ≫
      (HomologicalComplex.single _ (.up ℤ) 0).map (α_ L M N).hom =
    (α_ ((HomologicalComplex.single _ (.up ℤ) 0).obj L)
        ((HomologicalComplex.single _ (.up ℤ) 0).obj M)
        ((HomologicalComplex.single _ (.up ℤ) 0).obj N)).hom ≫
      (HomologicalComplex.single _ (.up ℤ) 0).obj L ◁
        (CochainComplex.singleTensorSingleIso M N).hom ≫
      (CochainComplex.singleTensorSingleIso L (M ⊗ N)).hom := by
  let sg := HomologicalComplex.single C (.up ℤ) 0
  let el := tensorIso (CochainComplex.singleTensorSingleIso L M) (Iso.refl (sg.obj N)) ≪≫
    CochainComplex.singleTensorSingleIso (L ⊗ M) N
  let er := tensorIso (Iso.refl (sg.obj L)) (CochainComplex.singleTensorSingleIso M N) ≪≫
    CochainComplex.singleTensorSingleIso L (M ⊗ N)
  suffices el.hom ≫ sg.map (α_ L M N).hom = (α_ _ _ _).hom ≫ er.hom by
    simpa only [el, er, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_id, id_tensorHom, Category.assoc] using this
  apply (cancel_epi el.inv).1
  apply (cancel_mono er.inv).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  apply HomologicalComplex.from_single_hom_ext
  have h := CochainComplex.Monoidal.ι₁₂_associator_hom
    (sg.obj L) (sg.obj M) (sg.obj N) 0 0 0 0 (by simp)
  simp only [CochainComplex.Monoidal.ι₁₂_eq _ _ _ 0 0 0 0 0 rfl rfl,
    CochainComplex.Monoidal.ι₂₃_eq _ _ _ 0 0 0 0 0 rfl rfl] at h
  simpa [el, er, Iso.trans_inv, tensorIso_inv, Iso.refl_inv,
    tensorHom_id, id_tensorHom, HomologicalComplex.comp_f,
    HomologicalComplex.single_map_f_self, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id,
    CochainComplex.singleTensorSingleIso_inv_f, HomologicalComplex.single, Category.assoc,
    CochainComplex.Monoidal.ι_whiskerRight_assoc,
    CochainComplex.ιTensorObj_whiskerLeft_f, sg] using h.symm

private lemma singleTensorSingleIso_leftUnitor (L : C) :
    CochainComplex.singleTensorSingleIso (𝟙_ _) L ≪≫
      (HomologicalComplex.single _ (.up ℤ) 0).mapIso (λ_ L) =
    λ_ ((HomologicalComplex.single _ (.up ℤ) 0).obj L) := by
  apply Iso.ext_inv
  apply HomologicalComplex.from_single_hom_ext
  change _ = (HomologicalComplex.leftUnitor'
    ((HomologicalComplex.single C (.up ℤ) 0).obj L)).inv 0
  simp [Iso.trans_inv, Functor.mapIso_inv, HomologicalComplex.comp_f,
    CochainComplex.singleTensorSingleIso_inv_f,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    HomologicalComplex.single, HomologicalComplex.tensorUnit,
    HomologicalComplex.leftUnitor'_inv, id_whiskerRight]

private lemma singleTensorSingleIso_rightUnitor (L : C) :
    CochainComplex.singleTensorSingleIso L (𝟙_ _) ≪≫
      (HomologicalComplex.single _ (.up ℤ) 0).mapIso (ρ_ L) =
    ρ_ ((HomologicalComplex.single _ (.up ℤ) 0).obj L) := by
  apply Iso.ext_inv
  apply HomologicalComplex.from_single_hom_ext
  change _ = (HomologicalComplex.rightUnitor'
    ((HomologicalComplex.single C (.up ℤ) 0).obj L)).inv 0
  simp [Iso.trans_inv, Functor.mapIso_inv, HomologicalComplex.comp_f,
    CochainComplex.singleTensorSingleIso_inv_f,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    HomologicalComplex.single, HomologicalComplex.tensorUnit,
    HomologicalComplex.rightUnitor'_inv, whiskerLeft_id]

@[instance_reducible]
private noncomputable def cochainSingleMonoidal :
    (HomologicalComplex.single C (.up ℤ) 0).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := CochainComplex.singleTensorSingleIso
      μIso_hom_natural_left f M := by
        simpa only [(HomologicalComplex.single _ (.up ℤ) 0).map_id, tensorHom_id] using
          CochainComplex.singleTensorSingleIso_hom_naturality f (𝟙 M)
      μIso_hom_natural_right L f := by
        simpa only [(HomologicalComplex.single _ (.up ℤ) 0).map_id, id_tensorHom] using
          CochainComplex.singleTensorSingleIso_hom_naturality (𝟙 L) f
      associativity := singleTensorSingleIso_associativity
      left_unitality L := by
        simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.refl_hom,
          id_whiskerRight, Category.id_comp] using
          (congrArg Iso.hom (singleTensorSingleIso_leftUnitor L)).symm
      right_unitality L := by
        simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.refl_hom,
          whiskerLeft_id, Category.id_comp] using
          (congrArg Iso.hom (singleTensorSingleIso_rightUnitor L)).symm }

/-- The canonical degree-zero cochain tensorator extends to a strong monoidal structure
(Stacks, Tags 06YQ and 06YU). -/
theorem exists_singleCochainMonoidal :
    ∃ m : (HomologicalComplex.single C (.up ℤ) 0).Monoidal,
      ∀ L M : C, letI := m
        Functor.LaxMonoidal.μ (HomologicalComplex.single C (.up ℤ) 0) L M =
          (CochainComplex.singleTensorSingleIso L M).hom := by
  exact ⟨cochainSingleMonoidal, fun _ _ ↦ rfl⟩

/-- The canonical degree-zero cochain tensorator extends to a strong monoidal structure whose unit
morphism is the identity. -/
theorem exists_singleCochainMonoidal_ε :
    ∃ m : (HomologicalComplex.single C (.up ℤ) 0).Monoidal,
      (∀ L M : C, letI := m
        Functor.LaxMonoidal.μ (HomologicalComplex.single C (.up ℤ) 0) L M =
          (CochainComplex.singleTensorSingleIso L M).hom) ∧
      letI := m
      Functor.LaxMonoidal.ε (HomologicalComplex.single C (.up ℤ) 0) = 𝟙 _ :=
  ⟨cochainSingleMonoidal, fun _ _ ↦ rfl, rfl⟩

end Cochain

end AlgebraicGeometry.Etale
