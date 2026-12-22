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
    (q.map (CochainComplex.singleTensorSingleIso L M).hom)
    (q'.map (CochainComplex.singleTensorSingleIso (F.obj L) (F.obj M)).hom)
    (q'.map (c.hom.app L)) (q'.map (c.hom.app M))
    (q'.map (c.hom.app (L ⊗ M)) ≫ q'.map (s'.map (Functor.OplaxMonoidal.δ F L M)))
    (singleHomotopyTensorIso_pullback F L M)
    (F.leftDerivedTensorComparison_app_app_comp_tensorHom _ _)
    (DerivedCategory.singleFunctorObjIsoQh L) (DerivedCategory.singleFunctorObjIsoQh M)
    (DerivedCategory.singleFunctorObjIsoQh (L ⊗ M))
    (DerivedCategory.singleFunctorObjIsoQh (F.obj L))
    (DerivedCategory.singleFunctorObjIsoQh (F.obj M))
    (DerivedCategory.singleFunctorObjIsoQh (F.obj L ⊗ F.obj M))
    (F.leftDerivedFunctorSingleFunctorIsoOfFlat hL).hom
    (F.leftDerivedFunctorSingleFunctorIsoOfFlat hM).hom
    ((F.leftDerivedFunctorSingleFunctorIsoOfFlat (ObjectProperty.prop_tensor hL hM)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (Functor.OplaxMonoidal.δ F L M))
    (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp F hL)
    (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp F hM)
  rw [Category.assoc, DerivedCategory.singleFunctorObjIsoQh_hom_naturality, ← Category.assoc,
    Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp F (ObjectProperty.prop_tensor hL hM)]
  simp only [Category.assoc, Functor.map_comp]
  rfl

end AlgebraicGeometry.Etale
