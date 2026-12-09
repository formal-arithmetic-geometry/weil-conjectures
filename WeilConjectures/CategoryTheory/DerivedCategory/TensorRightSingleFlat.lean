/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.FlatModel
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Derived tensor product with a flat object

Let `L` be a flat object of a monoidal Grothendieck abelian category `C`. The derived tensor
product `- ⊗ᴸ L[0]` on `D(C)` is the functor induced by the exact functor `- ⊗ L`
(`DerivedCategory.tensorRightSingleFunctorObjIsoMapDerivedCategory`): the single complex `L[0]`
is K-flat, so the derived tensor product is computed termwise.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits MonoidalCategory

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasDerivedCategory.{w} C] [Abelian.HasFunctorialFlatResolution C]

/-- Tensoring on the right with a K-flat complex `P` commutes with the localization functor
`Q : C(C) ⥤ D(C)`. -/
noncomputable def QCompTensorRightQObjIsoOfKFlat (P : CochainComplex C ℤ)
    (hP : (HomologicalComplex.quasiIso C (.up ℤ)).kFlat P) :
    Q ⋙ tensorRight (Q.obj P) ≅ tensorRight P ⋙ Q :=
  NatIso.ofComponents (fun L ↦ QObjTensorQObjIsoOfKFlatRight L P hP)
    (fun f ↦ qObjTensorQObjIsoOfKFlatRight_hom_naturality f P hP)

/-- For a flat object `L`, the derived tensor product `- ⊗ᴸ L[0]` is the functor induced on
derived categories by the exact functor `- ⊗ L`. -/
noncomputable def tensorRightSingleFunctorObjIsoMapDerivedCategory (L : C)
    (hL : ObjectProperty.flat L) [PreservesFiniteLimits (tensorRight L)]
    [PreservesFiniteColimits (tensorRight L)] :
    tensorRight ((singleFunctor C 0).obj L) ≅ (tensorRight L).mapDerivedCategory :=
  (Localization.whiskeringLeftFunctor' Q (HomologicalComplex.quasiIso C (.up ℤ))
    (DerivedCategory C)).preimageIso
    (Functor.isoWhiskerLeft Q
        ((curriedTensor _).flip.mapIso ((singleFunctorIsoCompQ C 0).app L)) ≪≫
      QCompTensorRightQObjIsoOfKFlat _ ((CochainComplex.kFlat_single_obj_iff_flat L 0).2 hL) ≪≫
      Functor.isoWhiskerRight (NatIso.ofComponents
        (fun K ↦ (CochainComplex.map₂HomologicalComplexFlipObjSingleIso
          (curriedTensor C) L).app K)
        (fun f ↦ (CochainComplex.map₂HomologicalComplexFlipObjSingleIso
          (curriedTensor C) L).hom.naturality f) :
        tensorRight ((HomologicalComplex.single C (.up ℤ) 0).obj L) ≅
          (tensorRight L).mapHomologicalComplex _) Q ≪≫
      (tensorRight L).mapDerivedCategoryFactors.symm)

end DerivedCategory
