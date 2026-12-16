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
(`CategoryTheory.Sheaf.μ_sheafComposeForget₂_comp_map_μ_restrictScalars`,
`CategoryTheory.Sheaf.ε_sheafComposeForget₂_comp_map_ε_restrictScalars`). Morphisms of sheaves of
modules out of the unit are determined by their underlying morphisms of abelian sheaves restricted
along the unit map `ℤ ⟶ A` (`CategoryTheory.Sheaf.unit_hom_ext_of_ε_sheafComposeForget₂`).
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


/-- The unit map of the underlying abelian sheaves of sheaves of `A'`-modules is that of `A`-modules
followed by the unit map of restriction of scalars. -/
@[reassoc]
lemma ε_sheafComposeForget₂_comp_map_ε_restrictScalars :
    ε (sheafCompose J (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})) ≫
      (sheafCompose J (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})).map
        (ε (restrictScalars J f)) =
    ε (sheafCompose J (forget₂ (ModuleCat.{u + 1} A') Ab.{u + 1})) := by
  apply unit_hom_ext
  have h₁ := Sheaf.ε_sheafToPresheaf_comp_map_ε_sheafCompose J
    (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})
  have h₂ := Sheaf.ε_sheafToPresheaf_comp_map_ε_sheafCompose J
    (forget₂ (ModuleCat.{u + 1} A') Ab.{u + 1})
  have h := Sheaf.ε_sheafToPresheaf_comp_map_ε_sheafCompose J
    (ModuleCat.restrictScalars.{u + 1} f)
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
  ext x
  simp only [Functor.whiskeringRight_obj_obj, Functor.comp_obj, Monoidal.tensorUnit_obj,
    ModuleCat.forget₂_obj, Functor.whiskeringRight_obj_map, NatTrans.comp_app,
    whiskeringRight_ε_app,
    Functor.whiskerRight_app, ModuleCat.forget₂_map, AddCommGrpCat.hom_comp,
    ConcreteCategory.hom_ofHom, AddMonoidHom.coe_comp, AddMonoidHom.coe_ofClass,
    Function.comp_apply, ModuleCat.restrictScalars_η]
  change f (x.down • (1 : A)) = x.down • (1 : A')
  rw [map_zsmul, map_one]

/-- Morphisms of sheaves of `A`-modules out of the unit are determined by their underlying
morphisms of abelian sheaves precomposed with the unit map `ℤ ⟶ A` of the underlying abelian
sheaf functor. -/
lemma unit_hom_ext_of_ε_sheafComposeForget₂ {M : Sheaf J (ModuleCat.{u + 1} A)}
    {a b : 𝟙_ (Sheaf J (ModuleCat.{u + 1} A)) ⟶ M}
    (h : ε (sheafCompose J (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})) ≫
        (sheafCompose J (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})).map a =
      ε (sheafCompose J (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})) ≫
        (sheafCompose J (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})).map b) : a = b := by
  have hε := Sheaf.ε_sheafToPresheaf_comp_map_ε_sheafCompose J
    (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})
  have h' := ε (sheafToPresheaf J Ab.{u + 1}) ≫= congrArg (sheafToPresheaf J Ab.{u + 1}).map h
  simp only [Functor.map_comp, reassoc_of% hε] at h'
  refine unit_hom_ext ?_
  ext U : 2
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  have h'' := congrArg (fun φ ↦ (φ.app U).hom
    (show ((𝟙_ (Cᵒᵖ ⥤ Ab.{u + 1})).obj U : Type (u + 1)) from ULift.up 1)) h'
  have e₁ : (ε (forget₂ (ModuleCat.{u + 1} A) Ab.{u + 1})).hom (ULift.up 1) = (1 : A) :=
    one_smul ℤ (1 : A)
  simp only [ObjectProperty.ι_obj, sheafCompose_obj_obj, Functor.comp_obj, ModuleCat.forget₂_obj,
    Monoidal.tensorUnit_obj, Functor.whiskeringRight_obj_obj, Functor.whiskeringRight_obj_map,
    ObjectProperty.ι_map, sheafCompose_map_hom, NatTrans.comp_app, whiskeringRight_ε_app,
    Functor.whiskerRight_app, ModuleCat.forget₂_map, AddCommGrpCat.hom_comp,
    ConcreteCategory.hom_ofHom, AddMonoidHom.coe_comp, AddMonoidHom.coe_ofClass,
    Function.comp_apply] at h''
  erw [e₁] at h''
  exact h''

end CategoryTheory.Sheaf
