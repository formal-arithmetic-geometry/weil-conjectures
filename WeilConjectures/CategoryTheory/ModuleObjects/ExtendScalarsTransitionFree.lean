/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsTransitionComplex
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendChangeTransfer
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsCokernelPow
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsUnit

/-!
# The transition between extensions of scalars on free modules

Let `φ' : R ⟶ S'`, `ψ : S' ⟶ S` and `φ : R ⟶ S` be morphisms of commutative algebra objects with
`φ' ≫ ψ = φ`, and `t : S' ⊗_R - ⟶ ψ^* (S ⊗_R -)` the transition `Mod.extendScalarsTransition`.

* `t` is compatible with the units `M ⟶ S' ⊗_R M` and `M ⟶ S ⊗_R M`
  (`Mod.extendUnitHom_extendScalarsTransition_app_hom`);
* on a free module `R ⊗ X`, read through `S' ⊗_R (R ⊗ X) ≅ S' ⊗ X` and
  `S ⊗_R (R ⊗ X) ≅ S ⊗ X` (`Mod.freeFunctorCompExtendScalarsIso`), `t` is the map
  `S' ⊗ X ⟶ S ⊗ X` restricting to the unit `X ⟶ S ⊗ X`
  (`Mod.unit_app_comp_freeFunctorCompExtendScalarsIso_inv_app_comp_extendScalarsTransition`);
* `t` is compatible with the transitivity isomorphisms `extendScalarsCompIsoOfEq`
  (`Mod.extendScalarsCompIsoOfEq_hom_app_comp_extendScalarsTransition_app`);
* hence, for a module `A` with maps `π' : A ⟶ R ⊗ X'` and `π : A ⟶ R ⊗ X` such that
  `π = π' ≫ (R ⊗ p)`, if `e' : S' ⊗_{S₀} (S₀ ⊗_R A) ≅ S' ⊗ X'` and
  `e : S ⊗_{S₀} (S₀ ⊗_R A) ≅ S ⊗ X` are induced by `π'` and `π`, then the transition of
  `S₀ ⊗_R A`, read through `e'` and `e`, restricts along the unit to `p` followed by the unit
  (`Mod.unit_app_comp_inv_comp_extendScalarsTransition_app_comp_map_hom`).
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory MonObj Limits

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [SymmetricCategory C] [MonoidalClosed C] [IsGrothendieckAbelian.{v} C]

section Transition

variable {R S' S : C} [MonObj R] [MonObj S'] [MonObj S] [IsCommMonObj R] [IsCommMonObj S']
  [IsCommMonObj S] (φ' : R ⟶ S') [IsMonHom φ'] (ψ : S' ⟶ S) [IsMonHom ψ] (φ : R ⟶ S)
  [IsMonHom φ] (h : φ' ≫ ψ = φ)

omit [IsCommMonObj S] in
/-- The transition `S' ⊗_R M ⟶ S ⊗_R M` is compatible with the units: `m ↦ 1 ⊗ m ↦ 1 ⊗ m`. -/
@[reassoc]
lemma extendUnitHom_extendScalarsTransition_app_hom (M : Mod C R) :
    extendUnitHom φ' M ≫ ((extendScalarsTransition φ' ψ φ h).app M).hom = extendUnitHom φ M := by
  have e := extendUnitHom_extendScalarsCompIsoOfEq_hom_app h M
  simp only [extendScalarsTransition, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, comp_hom', comap_map_hom, extendRestrictAdjunction_unit_app_hom]
  exact e

/-- On free modules, the transition `S' ⊗ X ⟶ S ⊗ X` restricts along the unit `X ⟶ S' ⊗ X` to the
unit `X ⟶ S ⊗ X`. -/
@[reassoc]
lemma unit_app_comp_freeFunctorCompExtendScalarsIso_inv_app_comp_extendScalarsTransition
    (X : C) :
    (freeForgetAdjunction S').unit.app X ≫
        ((freeFunctorCompExtendScalarsIso φ').inv.app X ≫
          (extendScalarsTransition φ' ψ φ h).app ((freeFunctor R).obj X) ≫
          (comap ψ).map ((freeFunctorCompExtendScalarsIso φ).hom.app X)).hom =
      (freeForgetAdjunction S).unit.app X := by
  have u : ∀ {T : C} [MonObj T] [IsCommMonObj T] (χ : R ⟶ T) [IsMonHom χ],
      (freeForgetAdjunction R).unit.app X ≫ extendUnitHom χ ((freeFunctor R).obj X) ≫
        ((freeFunctorCompExtendScalarsIso χ).hom.app X).hom =
      (freeForgetAdjunction T).unit.app X := by
    intro T _ _ χ _
    have h' := Adjunction.unit_leftAdjointUniq_hom_app
      ((freeForgetAdjunction R).comp (extendRestrictAdjunction χ))
      ((freeForgetAdjunction T).ofNatIsoRight (Iso.refl _)) X
    simp only [Adjunction.comp_unit_app, Adjunction.ofNatIsoRight_unit, NatTrans.comp_app,
      Functor.whiskerLeft_app, Iso.refl_hom, NatTrans.id_app, Category.assoc] at h'
    refine Eq.trans ?_ (h'.trans (Category.comp_id _))
    simp only [Functor.comp_map, forget_map, comap_map_hom,
      extendRestrictAdjunction_unit_app_hom]
    rfl
  have hinv : (freeForgetAdjunction S').unit.app X ≫
      ((freeFunctorCompExtendScalarsIso φ').inv.app X).hom =
      (freeForgetAdjunction R).unit.app X ≫ extendUnitHom φ' ((freeFunctor R).obj X) := by
    have hi : ((freeFunctorCompExtendScalarsIso φ').hom.app X).hom ≫
        ((freeFunctorCompExtendScalarsIso φ').inv.app X).hom = 𝟙 _ := by
      exact congrArg Hom.hom ((freeFunctorCompExtendScalarsIso φ').hom_inv_id_app X)
    rw [← u φ', Category.assoc, Category.assoc, hi]
    erw [Category.comp_id]
  rw [comp_hom', reassoc_of% hinv, comp_hom', extendUnitHom_extendScalarsTransition_app_hom_assoc,
    comap_map_hom, u φ]

variable {S₀ : C} [MonObj S₀] [IsCommMonObj S₀] {ι : R ⟶ S₀} [IsMonHom ι] {red' : S₀ ⟶ S'}
  [IsMonHom red'] {red : S₀ ⟶ S} [IsMonHom red]

/-- Two maps out of `T ⊗_{S₀} (S₀ ⊗_R A)` agreeing along the composite unit are equal. -/
lemma extendScalars_extendScalars_hom_ext {T : C} [MonObj T] [IsCommMonObj T] (b : S₀ ⟶ T)
    [IsMonHom b] {A : Mod C R} {N : Mod C T}
    {f g : (extendScalars b).obj ((extendScalars ι).obj A) ⟶ N}
    (hfg : extendUnitHom ι A ≫ extendUnitHom b _ ≫ f.hom =
      extendUnitHom ι A ≫ extendUnitHom b _ ≫ g.hom) : f = g := by
  apply ((extendRestrictAdjunction b).homEquiv _ _).injective
  apply ((extendRestrictAdjunction ι).homEquiv _ _).injective
  apply Mod.hom_ext
  simp only [Adjunction.homEquiv_unit, comp_hom', comap_map_hom,
    extendRestrictAdjunction_unit_app_hom]
  exact hfg

omit [IsCommMonObj S] in
/-- The transition is compatible with the transitivity isomorphisms
`S' ⊗_{S₀} (S₀ ⊗_R -) ≅ S' ⊗_R -` and `S ⊗_{S₀} (S₀ ⊗_R -) ≅ S ⊗_R -`. -/
@[reassoc]
lemma extendScalarsCompIsoOfEq_hom_app_comp_extendScalarsTransition_app
    (hred : red' ≫ ψ = red) (h' : ι ≫ red' = φ') (h₀ : ι ≫ red = φ) (A : Mod C R) :
    (extendScalarsCompIsoOfEq h').hom.app A ≫ (extendScalarsTransition φ' ψ φ h).app A =
      (extendScalarsTransition red' ψ red hred).app ((extendScalars ι).obj A) ≫
        (comap ψ).map ((extendScalarsCompIsoOfEq h₀).hom.app A) := by
  apply extendScalars_extendScalars_hom_ext
  rw [comp_hom', extendUnitHom_extendScalarsCompIsoOfEq_hom_app_assoc,
    extendUnitHom_extendScalarsTransition_app_hom, comp_hom']
  erw [extendUnitHom_extendScalarsTransition_app_hom_assoc]
  rw [comap_map_hom, extendUnitHom_extendScalarsCompIsoOfEq_hom_app]

/-- **The transition of `S₀ ⊗_R A` read through free modules**: if `e'` and `e` identify
`S' ⊗_{S₀} (S₀ ⊗_R A)` and `S ⊗_{S₀} (S₀ ⊗_R A)` with `S' ⊗ X'` and `S ⊗ X` through maps
`π' : A ⟶ R ⊗ X'` and `π : A ⟶ R ⊗ X` with `π = π' ≫ (R ⊗ p)`, then the transition, read through
`e'` and `e`, restricts along the unit `X' ⟶ S' ⊗ X'` to `p` followed by the unit
`X ⟶ S ⊗ X`. -/
lemma unit_app_comp_inv_comp_extendScalarsTransition_app_comp_map_hom
    (hred : red' ≫ ψ = red) (h' : ι ≫ red' = φ') (h₀ : ι ≫ red = φ) {A : Mod C R} {X' X : C}
    (π' : A ⟶ (freeFunctor R).obj X') (π : A ⟶ (freeFunctor R).obj X) (p : X' ⟶ X)
    (hπ : π' ≫ (freeFunctor R).map p = π)
    (e' : (extendScalars red').obj ((extendScalars ι).obj A) ≅ (freeFunctor S').obj X')
    (he' : e'.hom = (extendScalarsCompIsoOfEq h').hom.app A ≫ (extendScalars φ').map π' ≫
      (freeFunctorCompExtendScalarsIso φ').hom.app X')
    (e : (extendScalars red).obj ((extendScalars ι).obj A) ≅ (freeFunctor S).obj X)
    (he : e.hom = (extendScalarsCompIsoOfEq h₀).hom.app A ≫ (extendScalars φ).map π ≫
      (freeFunctorCompExtendScalarsIso φ).hom.app X) :
    (freeForgetAdjunction S').unit.app X' ≫
        (e'.inv ≫ (extendScalarsTransition red' ψ red hred).app ((extendScalars ι).obj A) ≫
          (comap ψ).map e.hom).hom =
      p ≫ (freeForgetAdjunction S).unit.app X := by
  have h : φ' ≫ ψ = φ := by rw [← h', ← h₀, Category.assoc, hred]
  have key : (extendScalarsTransition red' ψ red hred).app ((extendScalars ι).obj A) ≫
      (comap ψ).map e.hom = e'.hom ≫ (freeFunctor S').map p ≫
        (freeFunctorCompExtendScalarsIso φ').inv.app X ≫
        (extendScalarsTransition φ' ψ φ h).app ((freeFunctor R).obj X) ≫
        (comap ψ).map ((freeFunctorCompExtendScalarsIso φ).hom.app X) := by
    subst hπ
    have nt := (extendScalarsTransition φ' ψ φ h).naturality π'
    have nt₂ := (extendScalarsTransition φ' ψ φ h).naturality ((freeFunctor R).map p)
    have nf := (freeFunctorCompExtendScalarsIso φ').hom.naturality p
    dsimp only [Functor.comp_obj, Functor.comp_map] at nt nt₂ nf
    rw [he, he']
    simp only [Functor.map_comp, Category.assoc]
    rw [← extendScalarsCompIsoOfEq_hom_app_comp_extendScalarsTransition_app_assoc φ' ψ φ h hred h'
      h₀, ← reassoc_of% nt, ← reassoc_of% nt₂, ← reassoc_of% nf, Iso.hom_inv_id_app_assoc]
  have nu : (freeForgetAdjunction S').unit.app X' ≫ ((freeFunctor S').map p).hom =
      p ≫ (freeForgetAdjunction S').unit.app X :=
    ((freeForgetAdjunction S').unit.naturality p).symm
  rw [key, Iso.inv_hom_id_assoc, comp_hom', ← Category.assoc, nu, Category.assoc,
    unit_app_comp_freeFunctorCompExtendScalarsIso_inv_app_comp_extendScalarsTransition]

end Transition

end CategoryTheory.Mod
