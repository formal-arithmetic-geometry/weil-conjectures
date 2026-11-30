/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
public import WeilConjectures.Algebra.Homology.KFlatFixedTensorTriangulated
public import WeilConjectures.FromJoel.Algebra.Homology.BifunctorTriangulated
public import WeilConjectures.FromJoel.Algebra.Homology.BifunctorCommShift
public import WeilConjectures.AlgebraicGeometry.RingedTopoiCanonicalTensorPullback

/-!
# Total tensor on the homotopy category of a site and its inverse image comparison

Source: Stacks Project, Tags 06YU, 07A4 and 0B56.

For a small site `T` and a commutative ring `A`, the sheaf tensor product of `A`-module
sheaves induces a total tensor bifunctor on the homotopy category of complexes. For a morphism
of sites `f : V → U` the canonical comparison `f^*(M ⊗ N) ≅ f^*M ⊗ f^*N` induces, for a fixed
complex `X`, an isomorphism `f^*(X ⊗ N) ≅ f^*X ⊗ f^*N` of functors of `N` on homotopy
categories, compatible with the shifts.

## Main definitions

- `Site.tensor`: the sheaf tensor product of `A`-module sheaves, as a curried bifunctor.
- `Site.homotopyTensor`: the induced total tensor on homotopy categories.
- `Morphism.tensorPullIso`: the canonical comparison `f^*(M ⊗ N) ≅ f^*M ⊗ f^*N`.
- `Morphism.complexTensorPullIso`: its total-complex version, natural in the second variable.
- `Morphism.homotopyTensorPullIso`: its homotopy-category version.

## Main statements

- `Morphism.homotopyTensorPullIso` commutes with the shifts.
- `Site.homotopyTensor_map_commShift`: tensoring with a fixed cochain map commutes with the
  shifts.
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.AdicSites

/-- The sheaf tensor product of `A`-module sheaves on a site, as a curried bifunctor. -/
abbrev Site.tensor (T : Site.{u}) (A : Type u) [CommRing A] :
    T.modules A ⥤ T.modules A ⥤ T.modules A :=
  SheafOfModules.KFlatFixedTensor.ordinaryTensor (T.ring A)

instance Site.tensor_additive (T : Site.{u}) (A : Type u) [CommRing A] :
    (T.tensor A).Additive :=
  SheafOfModules.KFlatFixedTensor.tensorAdditive _

instance Site.tensor_obj_additive (T : Site.{u}) (A : Type u) [CommRing A]
    (M : T.modules A) : ((T.tensor A).obj M).Additive :=
  SheafOfModules.KFlatFixedTensor.tensorObjAdditive _ M

instance Site.tensor_hasMapBifunctor (T : Site.{u}) (A : Type u) [CommRing A]
    (K L : CochainComplex (T.modules A) ℤ) : K.HasMapBifunctor L (T.tensor A) :=
  SheafOfModules.KFlatFixedTensor.tensorHasMapBifunctor _ K L

/-- The total tensor product on the homotopy category of `A`-module sheaves. -/
abbrev Site.homotopyTensor (T : Site.{u}) (A : Type u) [CommRing A] :
    HomotopyCategory (T.modules A) (.up ℤ) ⥤ HomotopyCategory (T.modules A) (.up ℤ) ⥤
      HomotopyCategory (T.modules A) (.up ℤ) :=
  (T.tensor A).bifunctorMapHomotopyCategory (.up ℤ) (.up ℤ) (.up ℤ)

/-- Tensoring with a fixed cochain map commutes with the shifts in the second variable. -/
instance Site.homotopyTensor_map_commShift (T : Site.{u}) (A : Type u) [CommRing A]
    {X Y : CochainComplex (T.modules A) ℤ} (φ : X ⟶ Y) :
    NatTrans.CommShift ((T.homotopyTensor A).map
      ((HomotopyCategory.quotient (T.modules A) (.up ℤ)).map φ)) ℤ := by
  sorry

/-- The finite quotient `A/I^(n+1)` as a module over the constant sheaf `A`. -/
abbrev Site.quotientModule (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    T.modules A :=
  (ConstantCompletion.res (ConstantCompletion.quotient T.topology A I n)).obj
    (SheafOfModules.unit _)

variable {V U : Site.{u}}

/-- The canonical tensor comparison of the module inverse image, unique by its pure-tensor
normalization. -/
def Morphism.canonicalTensorComparison (f : Morphism V U) (A : Type u) [CommRing A] :
    SheafOfModules.CanonicalRingedTensorComparison (V.ring A) (U.ring A)
      (f.algebra.rings.obj (V.ring A)) f.inverse (f.algebra.algebra (V.ring A))
      (ConstantCompletion.constantMap f.algebra A) (f.modulePull A) (fun _ ↦ rfl) :=
  Classical.choice (SheafOfModules.canonicalRingedTensorComparison_existsUnique _ _ _ _ _ _ _ _
    f.direct f.adjunction (fun g ↦ by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)).1

/-- The canonical comparison `f^*(M ⊗ N) ≅ f^*M ⊗ f^*N`, normalized on pure tensors. -/
def Morphism.tensorPullIso (f : Morphism V U) (A : Type u) [CommRing A] (M N : V.modules A) :
    (f.modulePull A).obj (((V.tensor A).obj M).obj N) ≅
      ((U.tensor A).obj ((f.modulePull A).obj M)).obj ((f.modulePull A).obj N) :=
  (f.canonicalTensorComparison A).mu M N

/-- The comparison `f^* 𝒪 ≅ 𝒪`, normalized by the tensor comparison and the right unitors. -/
def Morphism.unitPullIso (f : Morphism V U) (A : Type u) [CommRing A] :
    (f.modulePull A).obj (SheafOfModules.unit (siteModuleRings (V.ring A))) ≅
      SheafOfModules.unit (siteModuleRings (U.ring A)) :=
  (SheafOfModules.canonicalRingedTensorComparison_unit _ _ _ _ _ _ _ _ (fun g ↦ by
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    (f.canonicalTensorComparison A)).exists.choose

/-- The tensor comparison is compatible with the right unitors through `f^* 𝒪 ≅ 𝒪`. -/
theorem Morphism.tensorPullIso_unit (f : Morphism V U) (A : Type u) [CommRing A]
    (M : V.modules A) :
    (f.tensorPullIso A M (SheafOfModules.unit _)).hom ≫
        ((U.tensor A).obj ((f.modulePull A).obj M)).map (f.unitPullIso A).hom ≫
          ((SheafOfModules.monoidalCategory (U.ring A)).rightUnitor _).hom =
      (f.modulePull A).map ((SheafOfModules.monoidalCategory (V.ring A)).rightUnitor M).hom := by
  sorry

/-- The comparison `f^*(M ⊗ N) ≅ f^*M ⊗ f^*N` is natural in both variables. -/
theorem Morphism.tensorPullIso_naturality (f : Morphism V U) (A : Type u) [CommRing A]
    {M M' N N' : V.modules A} (a : M ⟶ M') (b : N ⟶ N') :
    (f.modulePull A).map (((V.tensor A).map a).app N ≫ ((V.tensor A).obj M').map b) ≫
        (f.tensorPullIso A M' N').hom =
      (f.tensorPullIso A M N).hom ≫
        (((U.tensor A).map ((f.modulePull A).map a)).app ((f.modulePull A).obj N) ≫
          ((U.tensor A).obj ((f.modulePull A).obj M')).map ((f.modulePull A).map b)) := by
  sorry

/-- The total-complex comparison `f^*(X ⊗ N) ≅ f^*X ⊗ f^*N`, natural in the complex `N`. -/
def Morphism.complexTensorPullIso (f : Morphism V U) (A : Type u) [CommRing A]
    (X : CochainComplex (V.modules A) ℤ) :
    (V.tensor A).map₂CochainComplex.obj X ⋙ (f.modulePull A).mapHomologicalComplex (.up ℤ) ≅
      (f.modulePull A).mapHomologicalComplex (.up ℤ) ⋙
        (U.tensor A).map₂CochainComplex.obj
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X) :=
  sorry

/-- On each summand `X^p ⊗ N^q` the total-complex comparison is the module comparison. -/
theorem Morphism.ι_complexTensorPullIso_hom (f : Morphism V U) (A : Type u) [CommRing A]
    (X N : CochainComplex (V.modules A) ℤ) (p q n : ℤ) (h : p + q = n) :
    (f.modulePull A).map (CochainComplex.ιMapBifunctor X N (V.tensor A) p q n h) ≫
        ((f.complexTensorPullIso A X).hom.app N).f n =
      (f.tensorPullIso A (X.X p) (N.X q)).hom ≫
        CochainComplex.ιMapBifunctor (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) (U.tensor A) p q n h := by
  sorry

/-- The homotopy-category comparison `f^*(X ⊗ N) ≅ f^*X ⊗ f^*N`, natural in `N`. -/
def Morphism.homotopyTensorPullIso (f : Morphism V U) (A : Type u) [CommRing A]
    (X : CochainComplex (V.modules A) ℤ) :
    (V.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj X) ⋙
        (f.modulePull A).mapHomotopyCategory (.up ℤ) ≅
      (f.modulePull A).mapHomotopyCategory (.up ℤ) ⋙
        (U.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)) :=
  sorry

/-- On complexes, the homotopy-category comparison is the total-complex comparison. -/
theorem Morphism.homotopyTensorPullIso_hom_app (f : Morphism V U) (A : Type u) [CommRing A]
    (X N : CochainComplex (V.modules A) ℤ) :
    (f.homotopyTensorPullIso A X).hom.app ((HomotopyCategory.quotient _ _).obj N) =
      (HomotopyCategory.quotient _ _).map ((f.complexTensorPullIso A X).hom.app N) := by
  sorry

/-- The homotopy-category comparison commutes with the shifts. -/
instance Morphism.homotopyTensorPullIso_commShift (f : Morphism V U) (A : Type u)
    [CommRing A] (X : CochainComplex (V.modules A) ℤ) :
    NatTrans.CommShift (f.homotopyTensorPullIso A X).hom ℤ := by
  sorry

end CategoryTheory.AdicSites
