/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # Pasting the naturality of a transported class

A class `a⁻¹ ≫ T(∂) ≫ b` obtained by transporting the image of a morphism `∂` under a functor
`T` along identifications `a`, `b` is natural for any comparison `q : T ⋙ V ≅ F ⋙ T'`, once
`∂` is natural under `F` and the source identifications are compatible
(`transportedClass_paste`). Maps between shifted single complexes in the derived category come
from maps of objects (`exists_shift_single_eq`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.ProEtale

/-- Naturality of a transported class `a⁻¹ ≫ T(∂) ≫ b` under a comparison
`q : T ⋙ V ≅ F ⋙ T'`: the target comparison is read off from `q` and `b`, `b'`. -/
theorem transportedClass_paste {C C' E E' : Type*} [Category C] [Category C'] [Category E]
    [Category E'] (T : C ⥤ E) (T' : C' ⥤ E') (F : C ⥤ C') (V : E ⥤ E')
    (q : T ⋙ V ⟶ F ⋙ T') {S U : C} {S' U' : C'} (δ : S ⟶ U) (δ' : S' ⟶ U')
    {X Y : E} {X' Y' : E'} (a : T.obj S ≅ X) (b : T.obj U ≅ Y)
    (a' : T'.obj S' ≅ X') (b' : T'.obj U' ≅ Y')
    (s : F.obj S ⟶ S') (t : F.obj U ⟶ U') (hδ : F.map δ ≫ t = s ≫ δ')
    (σ : V.obj X ⟶ X') (hσ : V.map a.hom ≫ σ = (q.app S ≫ T'.map s) ≫ a'.hom) :
    V.map (a.inv ≫ T.map δ ≫ b.hom) ≫
        (V.map b.inv ≫ q.app U ≫ T'.map t ≫ b'.hom) =
      σ ≫ (a'.inv ≫ T'.map δ' ≫ b'.hom) := by
  have hσ' : σ = V.map a.inv ≫ q.app S ≫ T'.map s ≫ a'.hom := by
    rw [← cancel_epi (V.map a.hom), hσ, ← V.map_comp_assoc, a.hom_inv_id, V.map_id,
      Category.id_comp, Category.assoc]
  have hq := q.naturality δ
  dsimp only [Functor.comp_map] at hq
  have hb {Z : E'} (h : V.obj (T.obj U) ⟶ Z) : V.map b.hom ≫ V.map b.inv ≫ h = h := by
    rw [← V.map_comp_assoc, b.hom_inv_id, V.map_id, Category.id_comp]
  rw [hσ']
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc, hb]
  rw [reassoc_of% hq, ← T'.map_comp_assoc, hδ, T'.map_comp_assoc]

/-- A map from the image of a shifted single complex to a shifted single complex under the
derived functor of an exact functor `V` comes from a map of objects. -/
theorem exists_shift_single_eq {C C' : Type*} [Category C] [Abelian C] [Category C']
    [Abelian C'] [HasDerivedCategory C] [HasDerivedCategory C'] (V : C ⥤ C') [V.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] (n : ℤ) (H : C) (H' : C')
    (Φ : V.mapDerivedCategory.obj (((DerivedCategory.singleFunctor C 0).obj H)⟦n⟧) ⟶
      ((DerivedCategory.singleFunctor C' 0).obj H')⟦n⟧) :
    ∃ ρ : V.obj H ⟶ H',
      (V.mapDerivedCategory.commShiftIso n).hom.app ((DerivedCategory.singleFunctor C 0).obj H) ≫
        ((V.mapDerivedCategorySingleFunctor 0).hom.app H ≫
          (DerivedCategory.singleFunctor C' 0).map ρ)⟦n⟧' = Φ := by
  let c := (V.mapDerivedCategory.commShiftIso n).hom.app
      ((DerivedCategory.singleFunctor C 0).obj H) ≫
    ((V.mapDerivedCategorySingleFunctor 0).hom.app H)⟦n⟧'
  let Ψ := inv c ≫ Φ
  obtain ⟨ψ, hψ⟩ := (shiftFunctor (DerivedCategory C') n).map_surjective Ψ
  obtain ⟨ρ, hρ⟩ := (DerivedCategory.singleFunctor C' 0).map_surjective ψ
  refine ⟨ρ, ?_⟩
  rw [Functor.map_comp, hρ, hψ, ← Category.assoc]
  exact IsIso.hom_inv_id_assoc c Φ

/-- A naturality square of degree-one `Ext` classes under an exact functor `F`, read in the
derived categories through the canonical single-complex comparisons of `F`. -/
theorem ext_mapExactFunctor_square {C D : Type*} [Category C] [Abelian C] [Category D]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [HasExt C] [HasExt D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : C} {X' Y' : D} (κ : Abelian.Ext X Y 1) (κ' : Abelian.Ext X' Y' 1)
    (s : F.obj X ⟶ X') (t : F.obj Y ⟶ Y')
    (h : (Abelian.Ext.mk₀ s).comp κ' (zero_add 1) =
      (κ.mapExactFunctor F).comp (Abelian.Ext.mk₀ t) (add_zero 1)) :
    F.mapDerivedCategory.map κ.hom ≫
        (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app
          ((DerivedCategory.singleFunctor C 0).obj Y) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
          (DerivedCategory.singleFunctor D 0).map t)⟦(1 : ℤ)⟧' =
      ((F.mapDerivedCategorySingleFunctor 0).hom.app X ≫
        (DerivedCategory.singleFunctor D 0).map s) ≫ κ'.hom := by
  have h' := congrArg Abelian.Ext.hom h
  simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, Abelian.Ext.mapExactFunctor_hom,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at h'
  rw [Category.assoc, h']
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  rfl

end AlgebraicGeometry.ProEtale
