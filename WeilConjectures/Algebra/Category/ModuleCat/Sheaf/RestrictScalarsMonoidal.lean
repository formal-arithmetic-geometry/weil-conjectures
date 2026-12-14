/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.ReductionExtendScalars
public import WeilConjectures.CategoryTheory.Sites.MonObj
public import WeilConjectures.CategoryTheory.ModuleObjects.ConstantRingSheafTensorProj

/-!
# Restriction of scalars of sheaves of modules and underlying abelian sheaves

Let `f : A →+* A'` be a morphism of commutative rings and `(C, J)` an essentially small site.
Taking underlying abelian sheaves of sheaves of `A'`-modules is the same as first restricting
scalars to `A`, and this identification is monoidal: the tensor map of the underlying abelian
sheaf functor of `A'`-modules is that of `A`-modules followed by the lax monoidal structure of
restriction of scalars
(`CategoryTheory.Sheaf.μ_sheafComposeForget₂_comp_map_μ_restrictScalars`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal

-- The instances of `CategoryTheory.Sheaf.monoidal_extendScalars`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall

namespace CategoryTheory.Sheaf

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {A A' : Type (u + 1)} [CommRing A] [CommRing A'] (f : A →+* A')

/-- The tensor map of the underlying abelian sheaves of sheaves of `A'`-modules is the tensor map
of the underlying abelian sheaves of their restrictions of scalars to `A`, followed by the lax
monoidal structure of restriction of scalars. -/
@[reassoc]
lemma μ_sheafComposeForget₂_comp_map_μ_restrictScalars (P Q : Sheaf J (ModuleCat.{u + 1} A')) :
    μ (sheafCompose J (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1}))
        ((restrictScalars J f).obj P) ((restrictScalars J f).obj Q) ≫
      (sheafCompose J (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})).map
        (μ (restrictScalars J f) P Q) =
    μ (sheafCompose J (forget₂ (ModuleCat.{u + 1} A') Ab.{u + 1})) P Q := by
  apply tensor_hom_ext
  have h₁ := Sheaf.μ_sheafToPresheaf_comp_map_μ_sheafCompose J
    (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1}) ((restrictScalars J f).obj P)
    ((restrictScalars J f).obj Q)
  have h₂ := Sheaf.μ_sheafToPresheaf_comp_map_μ_sheafCompose J
    (forget₂ (ModuleCat.{u + 1} A') Ab.{u + 1}) P Q
  have h := Sheaf.μ_sheafToPresheaf_comp_map_μ_sheafCompose J
    (ModuleCat.restrictScalars.{u + 1} f) P Q
  have e : ∀ {X Y : Sheaf J (ModuleCat.{u + 1} A)} (g : X ⟶ Y),
      (sheafToPresheaf J Ab.{u + 1}).map
          ((sheafCompose J (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})).map g) =
        ((Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})).map
          ((sheafToPresheaf J _).map g) := fun _ ↦ rfl
  rw [Functor.map_comp, reassoc_of% h₁]
  refine Eq.trans ?_ h₂.symm
  rw [e, ← Functor.map_comp, h, Functor.map_comp, ← Category.assoc]
  congr 1
  ext U : 2
  refine AddCommGrpCat.hom_ext_toIntLinearMap (TensorProduct.ext' fun x y ↦ ?_)
  exact ModuleCat.restrictScalars_μ_tmul f _ _ x y

end CategoryTheory.Sheaf
