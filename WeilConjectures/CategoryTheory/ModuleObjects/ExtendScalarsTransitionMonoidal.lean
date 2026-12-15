/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsTransitionComplex
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsMonoidalComp

/-!
# The transition between extensions of scalars is monoidal

Let `φ' : R ⟶ S'`, `ψ : S' ⟶ S` and `φ : R ⟶ S` be morphisms of commutative algebra objects with
`φ' ≫ ψ = φ`. The transition `t : S' ⊗_R - ⟶ ψ^* (S ⊗_R -)` of `Mod.extendScalarsTransition` is
monoidal, for the strong monoidal structures `Mod.extendScalarsMonoidal` of the extensions of
scalars and the lax monoidal structure `Mod.comapLaxMonoidal` of `ψ^*`
(`Mod.extendScalarsTransition_app_tensor`, `Mod.extendScalarsTransition_app_unit`): `t` is the unit
of the monoidal adjunction `S ⊗_{S'} - ⊣ ψ^*` followed by `ψ^*` of the monoidal transitivity
isomorphism `S ⊗_{S'} (S' ⊗_R -) ≅ S ⊗_R -`.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory MonObj Limits

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [SymmetricCategory C] [MonoidalClosed C] [IsGrothendieckAbelian.{v} C]
  {R S' S : C} [MonObj R] [MonObj S'] [MonObj S] [IsCommMonObj R] [IsCommMonObj S']
  [IsCommMonObj S] (φ' : R ⟶ S') [IsMonHom φ'] (ψ : S' ⟶ S) [IsMonHom ψ] (φ : R ⟶ S)
  [IsMonHom φ] (h : φ' ≫ ψ = φ)
/-- The transitivity isomorphism `S ⊗_{S'} (S' ⊗_R -) ≅ S ⊗_R -` behind the transition is
monoidal. -/
lemma isMonoidal_extendScalarsComp_symm_trans_extendScalarsIsoOfEq_hom :
    letI := extendScalarsMonoidal φ'
    letI := extendScalarsMonoidal ψ
    letI := extendScalarsMonoidal φ
    NatTrans.IsMonoidal ((extendScalarsComp φ' ψ).symm ≪≫ extendScalarsIsoOfEq h).hom := by
  let := extendScalarsMonoidal φ'
  let := extendScalarsMonoidal ψ
  let := extendScalarsMonoidal φ
  let := extendScalarsMonoidal (φ' ≫ ψ)
  have : NatTrans.IsMonoidal (extendScalarsComp φ' ψ).hom :=
    isMonoidal_extendScalarsComp_hom φ' ψ
  have := isMonoidal_extendScalarsIsoOfEq_hom h
  have : NatTrans.IsMonoidal (extendScalarsComp φ' ψ).symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (extendScalarsComp φ' ψ).inv)
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((extendScalarsComp φ' ψ).symm.hom ≫ (extendScalarsIsoOfEq h).hom))

/-- **The transition `S' ⊗_R - ⟶ ψ^* (S ⊗_R -)` is monoidal** on tensor products. -/
lemma extendScalarsTransition_app_tensor (M N : Mod C R) :
    letI := extendScalarsMonoidal φ'
    letI := extendScalarsMonoidal φ
    letI := comapLaxMonoidal ψ
    (extendScalarsTransition φ' ψ φ h).app (M ⊗ N) =
      Functor.OplaxMonoidal.δ (extendScalars φ') M N ≫
        ((extendScalarsTransition φ' ψ φ h).app M ⊗ₘ (extendScalarsTransition φ' ψ φ h).app N) ≫
        Functor.LaxMonoidal.μ (comap ψ) _ _ ≫
        (comap ψ).map (Functor.LaxMonoidal.μ (extendScalars φ) M N) := by
  let := extendScalarsMonoidal φ'
  let := extendScalarsMonoidal ψ
  let := extendScalarsMonoidal φ
  let := comapLaxMonoidal ψ
  have := isMonoidal_extendRestrictAdjunction ψ
  have hi := NatTrans.IsMonoidal.tensor
    (τ := ((extendScalarsComp φ' ψ).symm ≪≫ extendScalarsIsoOfEq h).hom)
    (self := isMonoidal_extendScalarsComp_symm_trans_extendScalarsIsoOfEq_hom φ' ψ φ h) M N
  have hu := (extendRestrictAdjunction ψ).unit_app_tensor_comp_map_δ
    ((extendScalars φ').obj M) ((extendScalars φ').obj N)
  simp only [extendScalarsTransition, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, ← tensorHom_comp_tensorHom, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_assoc, ← Functor.map_comp, ← hi, Functor.LaxMonoidal.comp_μ]
  simp only [Functor.map_comp, Category.assoc]
  erw [← reassoc_of% hu]
  rw [← Functor.map_comp_assoc, Functor.Monoidal.δ_μ, Functor.map_id,
    Category.id_comp, Adjunction.unit_naturality_assoc, Functor.Monoidal.δ_μ_assoc]


/-- **The transition `S' ⊗_R - ⟶ ψ^* (S ⊗_R -)` is monoidal** on the unit. -/
lemma extendScalarsTransition_app_unit :
    letI := extendScalarsMonoidal φ'
    letI := extendScalarsMonoidal φ
    letI := comapLaxMonoidal ψ
    (extendScalarsTransition φ' ψ φ h).app (𝟙_ _) =
      Functor.OplaxMonoidal.η (extendScalars φ') ≫ Functor.LaxMonoidal.ε (comap ψ) ≫
        (comap ψ).map (Functor.LaxMonoidal.ε (extendScalars φ)) := by
  let := extendScalarsMonoidal φ'
  let := extendScalarsMonoidal ψ
  let := extendScalarsMonoidal φ
  let := comapLaxMonoidal ψ
  have := isMonoidal_extendRestrictAdjunction ψ
  have hi := NatTrans.IsMonoidal.unit
    (τ := ((extendScalarsComp φ' ψ).symm ≪≫ extendScalarsIsoOfEq h).hom)
    (self := isMonoidal_extendScalarsComp_symm_trans_extendScalarsIsoOfEq_hom φ' ψ φ h)
  simp only [extendScalarsTransition, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  rw [← hi, Functor.LaxMonoidal.comp_ε]
  simp only [Functor.map_comp]
  rw [← (extendRestrictAdjunction ψ).unit_app_unit_comp_map_η_assoc, Category.assoc,
    ← Functor.map_comp_assoc,
    Functor.Monoidal.η_ε, Functor.map_id, Category.id_comp]
  erw [Adjunction.unit_naturality_assoc]
  rw [Functor.Monoidal.η_ε_assoc]

end CategoryTheory.Mod
