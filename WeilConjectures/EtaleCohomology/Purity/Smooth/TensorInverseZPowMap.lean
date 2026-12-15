/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.IntTensorFamily

/-!
# Integer tensor powers under monoidal functors

Let `F : C ⥤ D` be a strong monoidal functor, `L ∈ C` with a tensor inverse `e` and `L' ∈ D` with
a tensor inverse `e'`. An isomorphism `F L ≅ L'` induces isomorphisms
`F(L^{⊗ m}) ≅ L'^{⊗ m}` for all `m ∈ ℤ`
(`CategoryTheory.MonoidalCategory.TensorInverse.zpowMapIso`): for `m ≥ 0` through the monoidal
structure of `F`, and for `m < 0` through the uniqueness of tensor inverses
(`CategoryTheory.MonoidalCategory.TensorInverse.objIso`), `F` sending the tensor inverse `e` of
`L` to a tensor inverse of `F L` (`CategoryTheory.MonoidalCategory.TensorInverse.map`).

For `m ≥ 0` these isomorphisms are natural in monoidal natural transformations
(`CategoryTheory.MonoidalCategory.TensorInverse.app_comp_tensorPowNatMapIso_hom`).
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.MonoidalCategory.TensorInverse

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- Tensor inverses are unique up to isomorphism:
`M ≅ M ⊗ 𝟙 ≅ M ⊗ (L ⊗ M') ≅ (M ⊗ L) ⊗ M' ≅ 𝟙 ⊗ M' ≅ M'`. -/
noncomputable def objIso {L : C} (e e' : TensorInverse L) : e.obj ≅ e'.obj :=
  (ρ_ e.obj).symm ≪≫ whiskerLeftIso e.obj e'.rightIso.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e.leftIso e'.obj ≪≫ λ_ e'.obj

/-- A tensor inverse of `L` is a tensor inverse of every object isomorphic to `L`. -/
noncomputable def ofIso {L L' : C} (e : TensorInverse L) (h : L ≅ L') : TensorInverse L' where
  obj := e.obj
  rightIso := whiskerRightIso h.symm e.obj ≪≫ e.rightIso
  leftIso := whiskerLeftIso e.obj h.symm ≪≫ e.leftIso

/-- A strong monoidal functor sends a tensor inverse `M` of `L` to the tensor inverse `F M` of
`F L`. -/
noncomputable def map {L : C} (e : TensorInverse L) (F : C ⥤ D) [F.Monoidal] :
    TensorInverse (F.obj L) where
  obj := F.obj e.obj
  rightIso := Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso e.rightIso ≪≫ (Functor.Monoidal.εIso F).symm
  leftIso := Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso e.leftIso ≪≫ (Functor.Monoidal.εIso F).symm

/-- A monoidal functor sending `L` to `L'` sends the tensor powers of `L` to those of `L'`. -/
noncomputable def tensorPowNatMapIso (F : C ⥤ D) [F.Monoidal] {L : C} {L' : D}
    (h : F.obj L ≅ L') : (n : ℕ) → F.obj (tensorPowNat L n) ≅ tensorPowNat L' n
  | 0 => (Functor.Monoidal.εIso F).symm
  | n + 1 => (Functor.Monoidal.μIso F _ _).symm ≪≫ tensorIso h (tensorPowNatMapIso F h n)

/-- The first tensor power of a monoidal functor sending `L` to `L'` is
`F(L ⊗ 𝟙) ≅ F L ≅ L' ≅ L' ⊗ 𝟙`. -/
lemma tensorPowNatMapIso_one (F : C ⥤ D) [F.Monoidal] {L : C} {L' : D} (h : F.obj L ≅ L') :
    tensorPowNatMapIso F h 1 = F.mapIso (ρ_ L) ≪≫ h ≪≫ (ρ_ L').symm := by
  ext
  simp only [tensorPowNatMapIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Functor.mapIso_hom, Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.map_rightUnitor, Category.assoc, rightUnitor_inv_naturality,
    Iso.hom_inv_id_assoc, tensorHom_def, whisker_exchange]
  rfl

/-- A monoidal functor `F` with `F L ≅ L'` sends the integer tensor powers of `L` to those of
`L'`, for any choice of tensor inverses `e` of `L` and `e'` of `L'`. -/
noncomputable def zpowMapIso {L : C} {L' : D} (e : TensorInverse L) (e' : TensorInverse L')
    (F : C ⥤ D) [F.Monoidal] (h : F.obj L ≅ L') : (m : ℤ) → F.obj (e.zpow m) ≅ e'.zpow m
  | .ofNat n => tensorPowNatMapIso F h n
  | .negSucc n => tensorPowNatMapIso F (((e.map F).ofIso h).objIso e') (n + 1)

/-- The first integer tensor power of a monoidal functor sending `L` to `L'` is
`F(L ⊗ 𝟙) ≅ F L ≅ L' ≅ L' ⊗ 𝟙`. -/
lemma zpowMapIso_one {L : C} {L' : D} (e : TensorInverse L) (e' : TensorInverse L') (F : C ⥤ D)
    [F.Monoidal] (h : F.obj L ≅ L') :
    e.zpowMapIso e' F h 1 = F.mapIso (ρ_ L) ≪≫ h ≪≫ (ρ_ L').symm :=
  tensorPowNatMapIso_one F h

@[simp]
lemma zpowMapIso_natCast {L : C} {L' : D} (e : TensorInverse L) (e' : TensorInverse L')
    (F : C ⥤ D) [F.Monoidal] (h : F.obj L ≅ L') (n : ℕ) :
    e.zpowMapIso e' F h n = tensorPowNatMapIso F h n :=
  rfl

section Naturality

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {D' : Type*} [Category D'] [MonoidalCategory D']

/-- A monoidal natural transformation `β : F ⋙ H ⟶ F'` carries the isomorphisms
`F(L^{⊗ n}) ≅ L'^{⊗ n}` induced by `h : F L ≅ L'` to those induced by `h' : F' L ≅ L''`, through
the isomorphisms `H(L'^{⊗ n}) ≅ L''^{⊗ n}` induced by `k : H L' ≅ L''`, if `β`, `h`, `h'` and `k`
are compatible. -/
lemma app_comp_tensorPowNatMapIso_hom (F : C ⥤ D) (H : D ⥤ D') (F' : C ⥤ D') [F.Monoidal]
    [H.Monoidal] [F'.Monoidal] (β : F ⋙ H ⟶ F') [hβ : NatTrans.IsMonoidal β] {L : C} {L' : D}
    {L'' : D'} (h : F.obj L ≅ L') (h' : F'.obj L ≅ L'') (k : H.obj L' ≅ L'')
    (hk : β.app L ≫ h'.hom = H.map h.hom ≫ k.hom) (n : ℕ) :
    β.app (tensorPowNat L n) ≫ (tensorPowNatMapIso F' h' n).hom =
      H.map (tensorPowNatMapIso F h n).hom ≫ (tensorPowNatMapIso H k n).hom := by
  induction n with
  | zero =>
    have hu := NatTrans.IsMonoidal.unit (τ := β)
    simp only [tensorPowNatMapIso, Iso.symm_hom, Functor.Monoidal.εIso_inv]
    change β.app (𝟙_ C) ≫ _ = _
    rw [← cancel_epi (ε (F ⋙ H)), reassoc_of% hu, Functor.Monoidal.ε_η]
    simp [← Functor.map_comp_assoc]
  | succ n ih =>
    have ht := NatTrans.IsMonoidal.tensor (τ := β) L (tensorPowNat L n)
    simp only [tensorPowNatMapIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
      tensorIso_hom]
    change β.app (L ⊗ tensorPowNat L n) ≫ _ = _
    rw [← cancel_epi (μ (F ⋙ H) L (tensorPowNat L n)), reassoc_of% ht,
      Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, hk, ih, ← tensorHom_comp_tensorHom]
    simp only [Functor.LaxMonoidal.comp_μ, Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc H (μ F _ _), Functor.Monoidal.μ_δ, Functor.map_id,
      Category.id_comp, ← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.μ_δ_assoc]

end Naturality

end CategoryTheory.MonoidalCategory.TensorInverse
