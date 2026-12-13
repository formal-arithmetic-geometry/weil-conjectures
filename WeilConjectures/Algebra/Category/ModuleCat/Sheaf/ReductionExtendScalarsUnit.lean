/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.ReductionExtendScalars
public import WeilConjectures.CategoryTheory.Sites.MonoidalUnit
public import WeilConjectures.CategoryTheory.Sites.SheafComposeMonoidalPresheaf
public import WeilConjectures.SixFunctors.ProEtale.Adic.ForgetLaxMonoidal

/-!
# The unit maps of the extension and restriction of scalars of sheaves of modules

Let `(C, J)` be an essentially small site and `ρ : T →+* T'` a morphism of commutative rings.

* The unit of `T' ⊗_T - ⊣ Res`, followed by `Res` of the unit comparison `T' ⊗_T 𝟙 ≅ 𝟙`, is the
  unit `𝟙 ⟶ Res 𝟙` of the lax monoidal restriction of scalars
  (`CategoryTheory.Sheaf.extendScalarsAdjunction_unit_app_comp_map_η`).
* On underlying abelian sheaves, the unit `𝟙 ⟶ Res 𝟙` is compatible with the units
  `ℤ ⟶ T` and `ℤ ⟶ T'` of the forgetful functors
  (`CategoryTheory.Sheaf.ε_sheafCompose_forget₂_comp_map_ε_restrictScalars`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal

namespace CategoryTheory.Sheaf

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {T T' : Type (u + 1)} [CommRing T] [CommRing T'] (ρ : T →+* T')

attribute [local instance] Sheaf.monoidalCategory

/-- The unit of `T' ⊗_T - ⊣ Res` at the unit, followed by `Res` of the unit comparison
`T' ⊗_T 𝟙 ≅ 𝟙`, is the unit `𝟙 ⟶ Res 𝟙` of the restriction of scalars. -/
lemma extendScalarsAdjunction_unit_app_comp_map_η :
    (extendScalarsAdjunction J ρ).unit.app (𝟙_ _) ≫
      (restrictScalars J ρ).map (Functor.OplaxMonoidal.η (extendScalars J ρ)) =
      ε (restrictScalars J ρ) := by
  have h := ((extendScalarsAdjunction J ρ).homEquiv _ _).apply_symm_apply (ε (restrictScalars J ρ))
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- On underlying abelian sheaves, the unit `𝟙 ⟶ Res 𝟙` of the restriction of scalars along `ρ`
carries the unit `ℤ ⟶ T` of the sheaf `T` to the unit `ℤ ⟶ T'` of the sheaf `T'`. -/
lemma ε_sheafCompose_forget₂_comp_map_ε_restrictScalars :
    ε (sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})) ≫
      (sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).map
        (ε (restrictScalars J ρ)) =
      ε (sheafCompose J (forget₂ (ModuleCat.{u + 1} T') Ab.{u + 1})) := by
  apply ((sheafificationAdjunction J Ab.{u + 1}).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app,
    ← ε_sheafToPresheaf_eq_toSheafify, Functor.map_comp,
    reassoc_of% ε_sheafToPresheaf_comp_map_ε_sheafCompose,
    ε_sheafToPresheaf_comp_map_ε_sheafCompose]
  erw [show (sheafToPresheaf J Ab.{u + 1}).map
      ((sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).map
        (ε (restrictScalars J ρ))) =
      ((Functor.whiskeringRight Cᵒᵖ (ModuleCat.{u + 1} T) Ab.{u + 1}).obj
        (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).map
        ((sheafToPresheaf J (ModuleCat.{u + 1} T)).map (ε (restrictScalars J ρ))) from rfl]
  rw [← Functor.map_comp, ε_sheafToPresheaf_comp_map_ε_sheafCompose J (ModuleCat.restrictScalars ρ),
    Functor.map_comp, ← Category.assoc]
  congr 1
  ext U ⟨n⟩
  simp only [Functor.whiskeringRight_obj_map, NatTrans.comp_app, whiskeringRight_ε_app,
    Functor.whiskerRight_app, ModuleCat.forget₂_map, AddCommGrpCat.hom_comp,
    ConcreteCategory.hom_ofHom, AddMonoidHom.coe_comp, Function.comp_apply]
  refine (ModuleCat.restrictScalars_η ρ _).trans ?_
  change ρ (n • (1 : T)) = n • (1 : T')
  rw [map_zsmul, map_one]

end CategoryTheory.Sheaf
