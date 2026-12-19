/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.RelativeMap
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.Braided
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.TensorShiftIso

/-!
# The tensor comparison of the derived pullback with a shifted sheaf on the left

Let `g : T' ⟶ T` be a morphism of schemes, `L` an étale sheaf on `T` and `eN : N ≅ L[a]`.
Tensoring on the left with `N` is identified with `M ↦ (M ⊗ᴸ L)[a]` through `eN`, the braiding
and the commutation of `M ⊗ᴸ -` with the shift
(`AlgebraicGeometry.Etale.derivedTensorLeftIsoShift`); similarly on `T'` for
`Lg^*N ≅ (g^*L)[a]`. Through these identifications, the tensor comparison
`δ_{N, M} : Lg^*(N ⊗ᴸ M) ⟶ Lg^*N ⊗ᴸ Lg^*M` is the map
`Lg^*((M ⊗ᴸ L)[a]) ≅ Lg^*(M ⊗ᴸ L)[a] ⟶ (Lg^*M ⊗ᴸ g^*L)[a]` given by the tensor comparison
`δ_{M, L}`.

## Main definitions

* `AlgebraicGeometry.Etale.derivedTensorRightIsoDerivedTensorObj`: the braiding
  `- ⊗ᴸ N ≅ N ⊗ᴸ -`.
* `AlgebraicGeometry.Etale.derivedTensorLeftIsoShift`: the comparison
  `N ⊗ᴸ - ≅ (- ⊗ᴸ L)[a]` given by `eN : N ≅ L[a]`.
* `AlgebraicGeometry.Etale.leftDerivedUpperStarMapShiftSingleIso`: the pullback
  `Lg^*N ≅ (g^*L)[a]` of `eN`.
* `AlgebraicGeometry.Etale.leftDerivedUpperStarTensorShiftMap`: the map
  `Lg^*((M ⊗ᴸ L)[a]) ⟶ (Lg^*M ⊗ᴸ g^*L)[a]`.

## Main statements

* `AlgebraicGeometry.Etale.leftDerivedUpperStarTensorComparison_comp_derivedTensorLeftIsoShift`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u' u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

-- As in `WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineKernelAssembly`.
attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory'

namespace AlgebraicGeometry.Etale

open Scheme

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]

section Braiding

variable (X : Scheme.{u})

/-- The braiding `M ⊗ᴸ N ≅ N ⊗ᴸ M` as a natural isomorphism `- ⊗ᴸ N ≅ N ⊗ᴸ -`. -/
def derivedTensorRightIsoDerivedTensorObj
    (N : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)) :
    derivedTensorRight A X N ≅ (derivedTensor A X).obj N :=
  NatIso.ofComponents (fun M ↦ ((derivedTensorBraiding A X).app M).app N)
    (fun f ↦ NatTrans.congr_app ((derivedTensorBraiding A X).hom.naturality f) N)

variable {A X}

/-- The components of the inverse of `derivedTensorRightIsoDerivedTensorObj`. -/
lemma derivedTensorRightIsoDerivedTensorObj_inv_app
    (N M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)) :
    (derivedTensorRightIsoDerivedTensorObj A X N).inv.app M =
      (((derivedTensorBraiding A X).app M).app N).inv :=
  rfl

/-- The braiding `- ⊗ᴸ N ≅ N ⊗ᴸ -` is natural in `N`. -/
@[reassoc]
lemma derivedTensorRightIsoDerivedTensorObj_inv_app_naturality
    {N N' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)} (φ : N ⟶ N')
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)) :
    ((derivedTensor A X).map φ).app M ≫ (derivedTensorRightIsoDerivedTensorObj A X N').inv.app M =
      (derivedTensorRightIsoDerivedTensorObj A X N).inv.app M ≫
        ((derivedTensor A X).obj M).map φ := by
  rw [derivedTensorRightIsoDerivedTensorObj_inv_app,
    derivedTensorRightIsoDerivedTensorObj_inv_app, Iso.app_inv, Iso.app_inv, Iso.app_inv,
    Iso.app_inv, ← Functor.flip_obj_map]
  exact ((derivedTensorBraiding A X).inv.app M).naturality φ

/-- The components of `derivedTensorRightShiftIso`. -/
lemma derivedTensorRightShiftIso_hom_app
    (N : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)) (a : ℤ)
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)) :
    (derivedTensorRightShiftIso A N a).hom.app M =
      (((derivedTensor A X).obj M).commShiftIso a).hom.app N :=
  rfl

/-- The isomorphism `M ⊗ᴸ N[a] ≅ (M ⊗ᴸ N)[a]` is natural in `N`. -/
@[reassoc]
lemma derivedTensorRightShiftIso_hom_app_naturality
    {N N' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)} (φ : N ⟶ N') (a : ℤ)
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)) :
    ((derivedTensor A X).obj M).map (φ⟦a⟧') ≫ (derivedTensorRightShiftIso A N' a).hom.app M =
      (derivedTensorRightShiftIso A N a).hom.app M ≫ (((derivedTensor A X).obj M).map φ)⟦a⟧' := by
  rw [derivedTensorRightShiftIso_hom_app, derivedTensorRightShiftIso_hom_app]
  exact Functor.commShiftIso_hom_naturality _ _ _

variable (A) in
/-- The comparison `N ⊗ᴸ M ≅ (M ⊗ᴸ L)[a]` given by an identification `eN : N ≅ L[a]`: the
braiding and the commutation of `M ⊗ᴸ -` with the shift. -/
def derivedTensorLeftIsoShift (N : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A))
    (Lsh : Sheaf X.smallEtaleTopology A) (a : ℤ)
    (eN : N ≅ ((_root_.DerivedCategory.singleFunctor _ 0).obj Lsh)⟦a⟧) :
    tensorLeft N ≅
      derivedTensorRight A X ((_root_.DerivedCategory.singleFunctor _ 0).obj Lsh) ⋙
        shiftFunctor _ a :=
  (derivedTensor A X).mapIso eN ≪≫ (derivedTensorRightIsoDerivedTensorObj A X _).symm ≪≫
    derivedTensorRightShiftIso A _ a

/-- The components of `derivedTensorLeftIsoShift`. -/
lemma derivedTensorLeftIsoShift_hom_app
    (N : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A))
    (Lsh : Sheaf X.smallEtaleTopology A) (a : ℤ)
    (eN : N ≅ ((_root_.DerivedCategory.singleFunctor _ 0).obj Lsh)⟦a⟧)
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)) :
    (derivedTensorLeftIsoShift A N Lsh a eN).hom.app M =
      ((derivedTensor A X).map eN.hom).app M ≫
        (derivedTensorRightIsoDerivedTensorObj A X _).inv.app M ≫
        (derivedTensorRightShiftIso A _ a).hom.app M :=
  rfl

end Braiding

variable {T T' : Scheme.{u}} (g : T' ⟶ T) [(g)^*[A].PreservesFlat]

set_option hygiene false in
/-- The derived pullback `Lg^*`. -/
local notation "𝐅" => L((g)^*[A])

set_option hygiene false in
/-- The complex `L[0]` on `T`. -/
local notation "𝐒" => (_root_.DerivedCategory.singleFunctor _ 0).obj Lsh

set_option hygiene false in
/-- The complex `(g^*L)[0]` on `T'`. -/
local notation "𝐒'" => (_root_.DerivedCategory.singleFunctor _ 0).obj (((g)^*[A]).obj Lsh)

/-- The pullback `Lg^*N ≅ (g^*L)[a]` of an identification `eN : N ≅ L[a]`: the commutation of
`Lg^*` with the shift and with the functor `single`. -/
def leftDerivedUpperStarMapShiftSingleIso
    {N : _root_.DerivedCategory (Sheaf T.smallEtaleTopology A)}
    {Lsh : Sheaf T.smallEtaleTopology A} {a : ℤ} (eN : N ≅ 𝐒⟦a⟧) : 𝐅.obj N ≅ 𝐒'⟦a⟧ :=
  𝐅.mapIso eN ≪≫ (𝐅.commShiftIso a).app _ ≪≫
    (shiftFunctor _ a).mapIso ((singleFunctorCompLeftDerivedUpperStarIso A g).app Lsh)

/-- The map `Lg^*((M ⊗ᴸ L)[a]) ⟶ (Lg^*M ⊗ᴸ g^*L)[a]`: the commutation of `Lg^*` with the shift,
followed by the tensor comparison `Lg^*(M ⊗ᴸ L) ⟶ Lg^*M ⊗ᴸ Lg^*L` and the commutation of `Lg^*`
with the functor `single`. -/
def leftDerivedUpperStarTensorShiftMap (Lsh : Sheaf T.smallEtaleTopology A) (a : ℤ)
    (X : _root_.DerivedCategory (Sheaf T.smallEtaleTopology A)) :
    𝐅.obj ((derivedTensorRight A T 𝐒).obj X⟦a⟧) ⟶
      ((derivedTensorRight A T' 𝐒').obj (𝐅.obj X))⟦a⟧ :=
  -- The object is written as `X ⊗ᴸ L[0]` so that the components match those of
  -- `derivedTensorRightShiftIso` syntactically.
  (𝐅.commShiftIso a).hom.app (((derivedTensor A T).obj X).obj 𝐒) ≫
    (((leftDerivedUpperStarTensorComparison A g).app X).app 𝐒 ≫
      ((derivedTensor A T').obj (𝐅.obj X)).map
        ((singleFunctorCompLeftDerivedUpperStarIso A g).hom.app Lsh))⟦a⟧'

/-- The tensor comparison of `Lg^*` is compatible with the braidings
`derivedTensorRightIsoDerivedTensorObj`. -/
@[reassoc]
lemma leftDerivedUpperStarTensorComparison_derivedTensorRightIsoDerivedTensorObj_inv
    (K M : _root_.DerivedCategory (Sheaf T.smallEtaleTopology A)) :
    ((leftDerivedUpperStarTensorComparison A g).app K).app M ≫
        (derivedTensorRightIsoDerivedTensorObj A T' (𝐅.obj K)).inv.app (𝐅.obj M) =
      𝐅.map ((derivedTensorRightIsoDerivedTensorObj A T K).inv.app M) ≫
        ((leftDerivedUpperStarTensorComparison A g).app M).app K := by
  have h : 𝐅.map (β_ M K).hom ≫ ((leftDerivedUpperStarTensorComparison A g).app K).app M =
      ((leftDerivedUpperStarTensorComparison A g).app M).app K ≫ (β_ (𝐅.obj M) (𝐅.obj K)).hom :=
    leftDerivedUpperStar_map_braiding_hom_δ A g M K
  rw [derivedTensorRightIsoDerivedTensorObj_inv_app,
    derivedTensorRightIsoDerivedTensorObj_inv_app, derivedTensorBraiding, derivedTensorBraiding,
    Iso.app_inv, Iso.app_inv, Iso.app_inv, Iso.app_inv,
    BraidedCategory.curriedBraidingNatIso_inv_app_app,
    BraidedCategory.curriedBraidingNatIso_inv_app_app, Iso.comp_inv_eq, Category.assoc, ← h,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The tensor comparison of `Lg^*` commutes with the shift of the second factor, through the
isomorphisms `derivedTensorRightShiftIso`. -/
@[reassoc]
lemma leftDerivedUpperStarTensorComparison_derivedTensorRightShiftIso
    (K M : _root_.DerivedCategory (Sheaf T.smallEtaleTopology A)) (a : ℤ) :
    𝐅.map ((derivedTensorRightShiftIso A K a).hom.app M) ≫
        (𝐅.commShiftIso a).hom.app (((derivedTensor A T).obj M).obj K) ≫
        (((leftDerivedUpperStarTensorComparison A g).app M).app K)⟦a⟧' =
      ((leftDerivedUpperStarTensorComparison A g).app M).app (K⟦a⟧) ≫
        ((derivedTensor A T').obj (𝐅.obj M)).map ((𝐅.commShiftIso a).hom.app K) ≫
        (derivedTensorRightShiftIso A (𝐅.obj K) a).hom.app (𝐅.obj M) := by
  rw [derivedTensorRightShiftIso_hom_app, derivedTensorRightShiftIso_hom_app]
  exact leftDerivedUpperStarTensorComparison_shift_right A g M K a

/-- **The tensor comparison of `Lg^*` with a shifted sheaf on the left.** Let `eN : N ≅ L[a]`.
Through the comparisons `derivedTensorLeftIsoShift` of `eN` and of its pullback
`leftDerivedUpperStarMapShiftSingleIso g eN : Lg^*N ≅ (g^*L)[a]`, the tensor comparison
`δ_{N, M}` of `Lg^*` is the map `leftDerivedUpperStarTensorShiftMap g L a M` given by the tensor
comparison `δ_{M, L}`. -/
theorem leftDerivedUpperStarTensorComparison_comp_derivedTensorLeftIsoShift
    (N : _root_.DerivedCategory (Sheaf T.smallEtaleTopology A))
    (Lsh : Sheaf T.smallEtaleTopology A) (a : ℤ) (eN : N ≅ 𝐒⟦a⟧)
    (X : _root_.DerivedCategory (Sheaf T.smallEtaleTopology A)) :
    ((leftDerivedUpperStarTensorComparison A g).app N).app X ≫
        (derivedTensorLeftIsoShift A (𝐅.obj N) (((g)^*[A]).obj Lsh) a
          (leftDerivedUpperStarMapShiftSingleIso A g eN)).hom.app (𝐅.obj X) =
      𝐅.map ((derivedTensorLeftIsoShift A N Lsh a eN).hom.app X) ≫
        leftDerivedUpperStarTensorShiftMap A g Lsh a X := by
  have h₁ : ((leftDerivedUpperStarTensorComparison A g).app N).app X ≫
      ((derivedTensor A T').map (𝐅.map eN.hom)).app (𝐅.obj X) =
      𝐅.map (((derivedTensor A T).map eN.hom).app X) ≫
        ((leftDerivedUpperStarTensorComparison A g).app (𝐒⟦a⟧)).app X :=
    (leftDerivedUpperStarTensorIso_hom_naturality_left g eN.hom X).symm
  rw [derivedTensorLeftIsoShift_hom_app, derivedTensorLeftIsoShift_hom_app,
    leftDerivedUpperStarMapShiftSingleIso, leftDerivedUpperStarTensorShiftMap]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, NatTrans.comp_app,
    Category.assoc]
  rw [reassoc_of% h₁,
    derivedTensorRightIsoDerivedTensorObj_inv_app_naturality_assoc,
    derivedTensorRightIsoDerivedTensorObj_inv_app_naturality_assoc,
    leftDerivedUpperStarTensorComparison_derivedTensorRightIsoDerivedTensorObj_inv_assoc,
    derivedTensorRightShiftIso_hom_app_naturality (N := 𝐅.obj 𝐒) (N' := 𝐒')
      ((singleFunctorCompLeftDerivedUpperStarIso A g).hom.app Lsh) a (𝐅.obj X),
    ← leftDerivedUpperStarTensorComparison_derivedTensorRightShiftIso_assoc]

end AlgebraicGeometry.Etale
