/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.ConstantRingSheafTensorProj
public import WeilConjectures.CategoryTheory.Sites.MonObj
public import WeilConjectures.PoincareDuality.Biduality.EtaleReductionDualizingUnit

/-!
# The unit isomorphism of `modToSheafModule` on underlying abelian sheaves

Let `(C, J)` be an essentially small site and `T` a commutative ring. On underlying abelian
sheaves, the unit isomorphism `𝟙^♯ ≅ 𝟙` of `CategoryTheory.Sheaf.modToSheafModuleUnitIso` sends
the unit `1` of the constant ring sheaf `T` to the unit of the unit sheaf of `T`-modules: the
unit map of the underlying abelian sheaf functor followed by its inverse is the unit of the ring
object `T` (`CategoryTheory.Sheaf.ε_comp_map_modToSheafModuleUnitIso_inv`). This is the unit
counterpart of `CategoryTheory.Sheaf.tensorObjπ_comp_map_modToSheafModuleTensorIso_hom`.

We first record that the unit map of `sheafToPresheaf`, followed by the unit map of
sheafification, is the unit of sheafification
(`CategoryTheory.Sheaf.ε_sheafToPresheaf_comp_map_ε_presheafToSheaf`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory MonObj Opposite Limits Functor.LaxMonoidal

open scoped CategoryTheory.Obj

namespace CategoryTheory.Sheaf

section

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {A : Type*} [Category* A] [MonoidalCategory A] [(J.W (A := A)).IsMonoidal]
  [HasWeakSheafify J A]

attribute [local instance] monoidalCategory

/-- The unit map of `sheafToPresheaf`, followed by the unit map of sheafification, is the unit
of sheafification at the unit presheaf. -/
@[reassoc]
lemma ε_sheafToPresheaf_comp_map_ε_presheafToSheaf :
    ε (sheafToPresheaf J A) ≫ (sheafToPresheaf J A).map (ε (presheafToSheaf J A)) =
      toSheafify J (𝟙_ _) := by
  have hε : ε (sheafToPresheaf J A) =
      (sheafificationAdjunction J A).homEquiv _ _ (Functor.OplaxMonoidal.η (presheafToSheaf J A)) :=
    rfl
  rw [hε, Adjunction.homEquiv_unit, Category.assoc, ← Functor.map_comp, Functor.Monoidal.η_ε,
    Functor.map_id, sheafificationAdjunction_unit_app]
  exact Category.comp_id _

end

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) (T : Type (u + 1)) [CommRing T]

/-- On underlying abelian sheaves, the unit map of the underlying abelian sheaf functor followed by
the inverse of the unit isomorphism `modToSheafModuleUnitIso` is the unit of the constant ring
sheaf `T`. -/
@[reassoc]
lemma ε_comp_map_modToSheafModuleUnitIso_inv :
    ε (sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})) ≫
      (sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).map
        (modToSheafModuleUnitIso J T).inv =
    η[constRingSheaf J T] := by
  apply unit_hom_ext
  have hε := Sheaf.ε_sheafToPresheaf_comp_map_ε_sheafCompose J
    (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})
  rw [Functor.map_comp, reassoc_of% hε]
  simp only [modToSheafModuleUnitIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Functor.Monoidal.εIso_hom, Iso.app_inv, Functor.map_comp]
  have h₂ := toSheafify_comp_sheafifyModuleCompIso_hom_app J T (𝟙_ _)
  have h₂' : ((Functor.whiskeringRight Cᵒᵖ (ModuleCat.{u + 1} T) Ab.{u + 1}).obj
      (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).map (toSheafify J (𝟙_ _)) ≫
      (sheafToPresheaf J Ab.{u + 1}).map
        ((sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).map
          ((sheafifyModuleCompIso J T).inv.app (𝟙_ _))) =
      toSheafify J (𝟙_ (Cᵒᵖ ⥤ ModuleCat.{u + 1} T) ⋙ forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1}) := by
    rw [← h₂, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [Functor.map_id]
    exact Category.comp_id _
  have e : ∀ {X Y : Sheaf J (ModuleCat.{u + 1} T)} (g : X ⟶ Y),
      (sheafToPresheaf J Ab.{u + 1}).map
          ((sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).map g) =
        ((Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).map
          ((sheafToPresheaf J _).map g) := fun _ ↦ rfl
  simp only [Category.assoc]
  rw [e (ε (presheafToSheaf J (ModuleCat.{u + 1} T))), ← Functor.map_comp_assoc,
    ε_sheafToPresheaf_comp_map_ε_presheafToSheaf, reassoc_of% h₂', Functor.obj.η_def,
    Functor.map_comp,
    ε_sheafToPresheaf_comp_map_ε_presheafToSheaf_assoc]
  have hn : ∀ {P Q : Mod (Cᵒᵖ ⥤ Ab.{u + 1}) (Presheaf.constRingObj (C := C) T)} (x : P ⟶ Q),
      toSheafify J P.X ≫ (sheafToPresheaf J Ab.{u + 1}).map
        ((sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).map
          ((modToSheafModule J T).map (((presheafToSheaf J Ab.{u + 1}).mapMod _).map x))) =
        x.hom ≫ toSheafify J Q.X :=
    fun x ↦ (toSheafify_naturality J x.hom).symm
  erw [reassoc_of% (hn ((Presheaf.moduleToMod T).map (Presheaf.modToModuleUnitIso T).inv))]
  erw [reassoc_of% (hn (P := (Presheaf.moduleToMod T).obj ((Presheaf.modToModule T).obj (𝟙_ _)))
    (Q := 𝟙_ _) ((Presheaf.modConstRingEquivalence C T).unitIso.inv.app _))]
  have h₃ : (sheafToPresheaf J Ab.{u + 1}).map
      ((sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).map
        ((modToSheafModule J T).map (presheafToSheaf J Ab.{u + 1}).mapModUnitIso.inv)) = 𝟙 _ :=
    (sheafToPresheaf J Ab.{u + 1}).map_id _
  erw [h₃, Category.comp_id, ← toSheafify_naturality]
  simp only [← Category.assoc]
  congr 1
  ext U x
  rw [Presheaf.constRingObj_one_app]
  exact (zsmul_one (R := T) x.down).trans (AddCommGrpCat.ringMonObj_one_apply T x).symm

end CategoryTheory.Sheaf
