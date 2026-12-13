/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.EtaleSingleHomotopyTensorPullback
public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorHomotopyFactorization
public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorPullback
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.Monoidal
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlat

/-!
# Left derived functors and the degree-zero tensor comparison

Let `F : Sh(X_ét, B) ⥤ Sh(X'_ét, B')` be an additive strong monoidal left adjoint preserving the
flat sheaves, for instance the extension of scalars of étale sheaves of modules. On a flat sheaf
`P` placed in degree zero, the total left derived functor `L(F)` is computed by `F`:
`L(F)(P[0]) ≅ (F P)[0]` (`CategoryTheory.Functor.leftDerivedFunctorSingleFunctorIsoOfFlat`).

These identifications are compatible with the tensor comparison
`L(F)(K ⊗ᴸ M) ⟶ L(F) K ⊗ᴸ L(F) M` (`CategoryTheory.Functor.leftDerivedTensorComparison`) and the
degree-zero tensor comparisons `L[0] ⊗ᴸ M[0] ≅ (L ⊗ M)[0]`
(`AlgebraicGeometry.Etale.singleFunctorObjTensorIso`):
`AlgebraicGeometry.Etale.singleFunctorObjTensorIso_leftDerived`. This is the analogue for `L(F)` of
`AlgebraicGeometry.Etale.singleFunctorObjTensorIso_pullback`.
-/

@[expose] public section
set_option autoImplicit false

universe u uB uB'
open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Etale

attribute [local instance] SymmetricCategory.toBraidedCategory
attribute [local instance] sheafMonoidalCategory sheafBraidedCategory sheafMonoidalClosed

variable {B : Type uB} [Category.{u + 1} B] [Abelian B]
  [IsGrothendieckAbelian.{u + 1} B] [MonoidalCategory B] [MonoidalPreadditive B]
  [SymmetricCategory B] [MonoidalClosed B] [Abelian.HasFunctorialFlatResolution B]
  {B' : Type uB'} [Category.{u + 1} B'] [Abelian B']
  [IsGrothendieckAbelian.{u + 1} B'] [MonoidalCategory B'] [MonoidalPreadditive B']
  [SymmetricCategory B'] [MonoidalClosed B'] [Abelian.HasFunctorialFlatResolution B']
  {X X' : AlgebraicGeometry.Scheme.{u}}
  (F : Sheaf X.smallEtaleTopology B ⥤ Sheaf X'.smallEtaleTopology B') [F.Additive]
  [F.PreservesKFlatQuasiIso]

omit [MonoidalCategory B'] [MonoidalPreadditive B'] [SymmetricCategory B'] [MonoidalClosed B']
  [Abelian.HasFunctorialFlatResolution B'] in
/-- `L(F)(P[0]) ≅ (F P)[0]` is induced by the counit of `L(F)` at the complex `P[0]`. -/
lemma leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp {P : Sheaf X.smallEtaleTopology B}
    (hP : ObjectProperty.flat P) :
    (F.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom ≫ (singleFunctorObjIsoQh (F.obj P)).hom =
      F.leftDerivedFunctor.map (singleFunctorObjIsoQh P).hom ≫
        F.leftDerivedFunctorCounit.app ((HomotopyCategory.quotient _ (.up ℤ)).obj
          ((HomologicalComplex.single _ (.up ℤ) 0).obj P)) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app P)) := by
  simp only [Functor.leftDerivedFunctorSingleFunctorIsoOfFlat, Functor.comp_obj,
    HomotopyCategory.quotient_obj_singleFunctors_obj, Functor.mapIso_trans,
    Functor.mapHomotopyCategory_obj, Functor.mapHomotopyCategoryFactors,
    DerivedCategory.Q_obj_single_obj, Iso.trans_assoc, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom, asIso_hom, Quotient.lift.isLift_hom, singleFunctorObjIsoQh,
    Category.assoc, Iso.inv_hom_id_app_assoc, NatTrans.naturality, Functor.comp_map,
    Iso.hom_inv_id_app_assoc, Functor.map_comp]
  erw [DerivedCategory.Qh.map_id, Category.id_comp]


omit [MonoidalCategory B'] [MonoidalPreadditive B'] [SymmetricCategory B'] [MonoidalClosed B']
  [Abelian.HasFunctorialFlatResolution B'] in
/-- The identifications `L(F)(P[0]) ≅ (F P)[0]` are natural in the flat sheaf `P`. -/
@[reassoc]
lemma leftDerivedFunctorSingleFunctorIsoOfFlat_hom_naturality {P Q : Sheaf X.smallEtaleTopology B}
    (f : P ⟶ Q) (hP : ObjectProperty.flat P) (hQ : ObjectProperty.flat Q) :
    F.leftDerivedFunctor.map ((DerivedCategory.singleFunctor _ 0).map f) ≫
        (F.leftDerivedFunctorSingleFunctorIsoOfFlat hQ).hom =
      (F.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom ≫
        (DerivedCategory.singleFunctor _ 0).map (F.map f) := by
  rw [← cancel_mono (singleFunctorObjIsoQh (F.obj Q)).hom, Category.assoc,
    leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp, Category.assoc, single_isoQh_naturality,
    reassoc_of% leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp, ← Functor.map_comp_assoc,
    single_isoQh_naturality, Functor.map_comp_assoc]
  have hn := F.leftDerivedFunctorCounit.naturality
    ((HomotopyCategory.quotient _ (.up ℤ)).map ((HomologicalComplex.single _ (.up ℤ) 0).map f))
  have hc := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.naturality f
  dsimp at hn hc
  rw [reassoc_of% hn, ← DerivedCategory.Qh.map_comp, ← DerivedCategory.Qh.map_comp]
  congr 3
  rw [← Functor.map_comp, ← Functor.map_comp, hc]

/-- **The identifications `L(F)(P[0]) ≅ (F P)[0]` are compatible with the tensor comparisons**: for
flat sheaves `L` and `M`, `L(F)(L[0] ⊗ᴸ M[0]) ≅ L(F)((L ⊗ M)[0]) ≅ (F(L ⊗ M))[0] ⟶ (F L ⊗ F M)[0]`
is `L(F)(L[0] ⊗ᴸ M[0]) ⟶ L(F)(L[0]) ⊗ᴸ L(F)(M[0]) ≅ (F L)[0] ⊗ᴸ (F M)[0] ≅ (F L ⊗ F M)[0]`. -/
theorem singleFunctorObjTensorIso_leftDerived [F.PreservesFlat] [F.IsLeftAdjoint] [F.Monoidal]
    {L M : Sheaf X.smallEtaleTopology B} (hL : ObjectProperty.flat L)
    (hM : ObjectProperty.flat M) :
    F.leftDerivedFunctor.map (singleFunctorObjTensorIso L M hL).hom ≫
      (F.leftDerivedFunctorSingleFunctorIsoOfFlat (ObjectProperty.prop_tensor hL hM)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (Functor.OplaxMonoidal.δ F L M) =
    ((F.leftDerivedTensorComparison.app ((DerivedCategory.singleFunctor _ 0).obj L)).app
        ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
      ((F.leftDerivedFunctorSingleFunctorIsoOfFlat hL).hom ⊗ₘ
        (F.leftDerivedFunctorSingleFunctorIsoOfFlat hM).hom) ≫
      (singleFunctorObjTensorIso (F.obj L) (F.obj M) (Functor.PreservesFlat.flat_obj hL)).hom := by
  let H := F.mapHomotopyCategory (.up ℤ)
  let q := HomotopyCategory.quotient (Sheaf X.smallEtaleTopology B) (.up ℤ)
  let q' := HomotopyCategory.quotient (Sheaf X'.smallEtaleTopology B') (.up ℤ)
  let s := HomologicalComplex.single (Sheaf X.smallEtaleTopology B) (.up ℤ) 0
  let s' := HomologicalComplex.single (Sheaf X'.smallEtaleTopology B') (.up ℤ) 0
  let c := HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0
  rw [singleFunctorObjTensorIso_homotopy_factorization L M hL,
    singleFunctorObjTensorIso_homotopy_factorization (F.obj L) (F.obj M)
      (Functor.PreservesFlat.flat_obj hL)]
  apply tensor_comparison_transport DerivedCategory.Qh DerivedCategory.Qh H F.leftDerivedFunctor
    F.leftDerivedTensorComparison
    F.leftDerivedFunctorCounit (q.obj (s.obj L)) (q.obj (s.obj M))
    (q.obj (s.obj (L ⊗ M)))
    (q'.obj (s'.obj (F.obj L))) (q'.obj (s'.obj (F.obj M)))
    (q'.obj (s'.obj (F.obj L ⊗ F.obj M)))
    (q.map (singleCochainTensorIso L M).hom)
    (q'.map (singleCochainTensorIso (F.obj L) (F.obj M)).hom)
    (q'.map (c.hom.app L)) (q'.map (c.hom.app M))
    (q'.map (c.hom.app (L ⊗ M)) ≫ q'.map (s'.map (Functor.OplaxMonoidal.δ F L M)))
    (singleHomotopyTensorIso_pullback F L M)
    (F.leftDerivedTensorComparison_app_app_comp_tensorHom _ _)
    (singleFunctorObjIsoQh L) (singleFunctorObjIsoQh M) (singleFunctorObjIsoQh (L ⊗ M))
    (singleFunctorObjIsoQh (F.obj L)) (singleFunctorObjIsoQh (F.obj M))
    (singleFunctorObjIsoQh (F.obj L ⊗ F.obj M))
    (F.leftDerivedFunctorSingleFunctorIsoOfFlat hL).hom
    (F.leftDerivedFunctorSingleFunctorIsoOfFlat hM).hom
    ((F.leftDerivedFunctorSingleFunctorIsoOfFlat (ObjectProperty.prop_tensor hL hM)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (Functor.OplaxMonoidal.δ F L M))
    (leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp F hL)
    (leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp F hM)
  rw [Category.assoc, single_isoQh_naturality, ← Category.assoc,
    leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp F (ObjectProperty.prop_tensor hL hM)]
  simp only [Category.assoc, Functor.map_comp]
  rfl

end AlgebraicGeometry.Etale
