/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.IntTensorFamilyIso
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

If the tensor inverse `e` is *coherent* (`CategoryTheory.MonoidalCategory.TensorInverse.Coherent`:
its identifications `L ⊗ M ≅ 𝟙` and `M ⊗ L ≅ 𝟙` satisfy the triangle identity), these
identifications are compatible with the products `L^{⊗ a} ⊗ L^{⊗ b} ≅ L^{⊗ (a + b)}`
(`CategoryTheory.MonoidalCategory.TensorInverse.map_addIso_hom_comp_zpowMapIso_hom`). Without
coherence this fails in negative degrees: `zpowMapIso` uses `M ⊗ L ≅ 𝟙` and the products use
`L ⊗ M ≅ 𝟙`.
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

/-! ### Coherent tensor inverses -/

open Category

/-- A tensor inverse `M` of `L` is *coherent* if its identifications `r : L ⊗ M ≅ 𝟙` and
`l : M ⊗ L ≅ 𝟙` satisfy the triangle identity: the two identifications
`(L ⊗ M) ⊗ L ≅ L` given by `l` and by `r` agree. -/
def Coherent {L : C} (e : TensorInverse L) : Prop :=
  (α_ L e.obj L).hom ≫ L ◁ e.leftIso.hom ≫ (ρ_ L).hom = e.rightIso.hom ▷ L ≫ (λ_ L).hom

lemma Coherent.whiskerLeft_leftIso {L : C} {e : TensorInverse L} (he : e.Coherent) :
    L ◁ e.leftIso.hom =
      (α_ L e.obj L).inv ≫ e.rightIso.hom ▷ L ≫ (λ_ L).hom ≫ (ρ_ L).inv := by
  rw [← reassoc_of% he]
  simp

/-- The identification `M ≅ M'` of a coherent tensor inverse `M` of `L` with any other tensor
inverse `M'` is compatible with the identifications `L ⊗ M ≅ 𝟙` and `L ⊗ M' ≅ 𝟙`. -/
lemma whiskerLeft_objIso_hom_comp_rightIso {L : C} {e : TensorInverse L} (he : e.Coherent)
    (e' : TensorInverse L) :
    L ◁ (e.objIso e').hom ≫ e'.rightIso.hom = e.rightIso.hom := by
  simp only [objIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_assoc_symm, he.whiskerLeft_leftIso]
  have key : L ◁ (ρ_ e.obj).inv ≫ L ◁ e.obj ◁ e'.rightIso.inv ≫ L ◁ (α_ e.obj L e'.obj).inv ≫
      (α_ L (e.obj ⊗ L) e'.obj).inv ≫
        ((α_ L e.obj L).inv ≫ e.rightIso.hom ▷ L ≫ (λ_ L).hom ≫ (ρ_ L).inv) ▷ e'.obj ≫
          (α_ L (𝟙_ C) e'.obj).hom ≫ L ◁ (λ_ e'.obj).hom ≫ e'.rightIso.hom =
      (ρ_ (L ⊗ e.obj)).inv ≫ (L ⊗ e.obj) ◁ e'.rightIso.inv ≫ e.rightIso.hom ▷ (L ⊗ e'.obj) ≫
        (λ_ _).hom ≫ e'.rightIso.hom := by
    monoidal
  simp only [Category.assoc] at key ⊢
  rw [key, whisker_exchange_assoc, leftUnitor_naturality_assoc, Iso.inv_hom_id, comp_id,
    unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- A coherent tensor inverse of `L` is a coherent tensor inverse of every object isomorphic
to `L`. -/
lemma Coherent.ofIso {L L' : C} {e : TensorInverse L} (he : e.Coherent) (h : L ≅ L') :
    (e.ofIso h).Coherent := by
  change (α_ L' e.obj L').hom ≫ L' ◁ (e.obj ◁ h.inv ≫ e.leftIso.hom) ≫ (ρ_ L').hom =
    (h.inv ▷ e.obj ≫ e.rightIso.hom) ▷ L' ≫ (λ_ L').hom
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hα : (α_ L' e.obj L).hom ≫ L' ◁ e.leftIso.hom ≫ (ρ_ L').hom =
      (h.inv ▷ e.obj) ▷ L ≫ ((α_ L e.obj L).hom ≫ L ◁ e.leftIso.hom ≫ (ρ_ L).hom) ≫ h.hom := by
    rw [Category.assoc, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
      associator_naturality_left_assoc, inv_hom_whiskerRight_assoc]
  rw [← associator_naturality_right_assoc, hα, he]
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    whiskerLeft_inv_hom_assoc]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A strong monoidal functor sends a coherent tensor inverse to a coherent tensor inverse. -/
lemma Coherent.map {L : C} {e : TensorInverse L} (he : e.Coherent) (F : C ⥤ D) [F.Monoidal] :
    (e.map F).Coherent := by
  have h := congrArg F.map he
  simp only [F.map_comp, Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_rightUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc] at h
  simp only [Coherent, TensorInverse.map, Iso.trans_hom, Functor.Monoidal.μIso_hom,
    Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_epi (δ F (L ⊗ e.obj) L ≫ δ F L e.obj ▷ F.obj L)]
  simpa only [Category.assoc, ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ_assoc,
    id_whiskerRight, Category.id_comp] using h

/-! ### Compatibility of `zpowMapIso` with the products of the tensor powers -/

section ZPowMap

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {L : C} {L' : D} {e : TensorInverse L} (he : e.Coherent) (e' : TensorInverse L')
  (F : C ⥤ D) [F.Monoidal] (h : F.obj L ≅ L')

include he in
/-- The identification `F M ≅ M'` of the tensor inverses used by `zpowMapIso` in negative degrees
is compatible with the identifications `L ⊗ M ≅ 𝟙` and `L' ⊗ M' ≅ 𝟙`. -/
lemma δ_comp_tensorHom_objIso_hom_comp_rightIso :
    δ F L e.obj ≫ (h.hom ⊗ₘ (((e.map F).ofIso h).objIso e').hom) ≫ e'.rightIso.hom =
      F.map e.rightIso.hom ≫ η F := by
  rw [tensorHom_def, Category.assoc,
    whiskerLeft_objIso_hom_comp_rightIso ((he.map F).ofIso h) e']
  dsimp only [ofIso, TensorInverse.map]
  simp

include he in
/-- `F(L^{⊗ (a + 1)}) ≅ L'^{⊗ (a + 1)}` is `F(L^{⊗ (a + 1)}) ≅ F(L ⊗ L^{⊗ a}) ≅ F L ⊗ F(L^{⊗ a})
≅ L' ⊗ L'^{⊗ a} ≅ L'^{⊗ (a + 1)}`, for a coherent tensor inverse `e`. -/
lemma zpowMapIso_succ (a : ℤ) :
    (e.zpowMapIso e' F h (a + 1)).hom = F.map (e.succIso' a).hom ≫ δ F L (e.zpow a) ≫
      (h.hom ⊗ₘ (e.zpowMapIso e' F h a).hom) ≫ (e'.succIso' a).inv := by
  rcases a with n | _ | k
  · change (tensorPowNatMapIso F h (n + 1)).hom = F.map (𝟙 _) ≫ δ F L (tensorPowNat L n) ≫
      (h.hom ⊗ₘ (tensorPowNatMapIso F h n).hom) ≫ 𝟙 _
    simp [tensorPowNatMapIso]
  · change (Functor.Monoidal.εIso F).inv = F.map (e.rightIso.inv ≫ L ◁ (ρ_ e.obj).inv) ≫
      δ F L (e.obj ⊗ 𝟙_ C) ≫
        (h.hom ⊗ₘ (tensorPowNatMapIso F (((e.map F).ofIso h).objIso e') 1).hom) ≫
          L' ◁ (ρ_ e'.obj).hom ≫ e'.rightIso.hom
    have key := δ_comp_tensorHom_objIso_hom_comp_rightIso he e' F h
    rw [tensorHom_def, Category.assoc] at key
    rw [tensorPowNatMapIso_one]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, F.map_comp, Category.assoc,
      tensorHom_def, MonoidalCategory.whiskerLeft_comp]
    rw [← whisker_exchange_assoc, ← δ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, whiskerLeft_inv_hom_assoc, key,
      ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
    rfl
  · let K := ((e.map F).ofIso h).objIso e'
    let T := tensorPowNatMapIso F K (k + 1)
    change T.hom = _
    have key : ε F ≫ F.map e.rightIso.inv ≫ δ F L e.obj ≫ (h.hom ⊗ₘ K.hom) ≫ e'.rightIso.hom =
        𝟙 _ := by
      rw [δ_comp_tensorHom_objIso_hom_comp_rightIso he e' F h, ← F.map_comp_assoc,
        Iso.inv_hom_id, F.map_id, Category.id_comp, Functor.Monoidal.ε_η]
    have hT : T.hom = (λ_ _).inv ≫ ((ε F ≫ F.map e.rightIso.inv ≫ δ F L e.obj ≫
        (h.hom ⊗ₘ K.hom) ≫ e'.rightIso.hom) ⊗ₘ T.hom) ≫ (λ_ _).hom := by
      rw [key, id_tensorHom, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    conv_lhs => rw [hT]
    have hZ : (e.zpowMapIso e' F h (Int.negSucc (k + 1))).hom =
        δ F e.obj (tensorPowNat e.obj (k + 1)) ≫ (K.hom ⊗ₘ T.hom) := rfl
    have hs : (e.succIso' (Int.negSucc (k + 1))).hom =
        (λ_ _).inv ≫ e.rightIso.inv ▷ _ ≫ (α_ L e.obj (tensorPowNat e.obj (k + 1))).hom := by
      simp only [succIso', Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
      rfl
    have hs' : (e'.succIso' (Int.negSucc (k + 1))).inv =
        (α_ L' e'.obj (tensorPowNat e'.obj (k + 1))).inv ≫ e'.rightIso.hom ▷ _ ≫
          (λ_ _).hom := by
      simp only [succIso', Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Category.assoc]
      rfl
    rw [hZ, hs, hs']
    simp only [F.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Category.assoc, Functor.Monoidal.μ_δ_assoc]
    erw [Functor.Monoidal.map_leftUnitor_inv_assoc, Functor.Monoidal.μ_δ_assoc,
      Functor.Monoidal.μ_δ_assoc]
    have e₁ : (h.hom ⊗ₘ (δ F e.obj (tensorPowNat e.obj (k + 1)) ≫ (K.hom ⊗ₘ T.hom))) =
        F.obj L ◁ δ F _ _ ≫ (h.hom ⊗ₘ (K.hom ⊗ₘ T.hom)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [e₁, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, ← associator_naturality_assoc,
      Iso.hom_inv_id_assoc]
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [whisker_exchange_assoc]
    rfl

include he in
/-- `zpowMapIso_succ` for a successor `a'` of `a`. -/
lemma zpowMapIso_hom_of_succIso (a a' : ℤ) (ha : a + 1 = a') :
    (e.zpowMapIso e' F h a').hom = F.map (e.succIso a a' ha).hom ≫ δ F L (e.zpow a) ≫
      (h.hom ⊗ₘ (e.zpowMapIso e' F h a).hom) ≫ (e'.succIso a a' ha).inv := by
  subst ha
  simpa [succIso] using zpowMapIso_succ he e' F h a

private lemma map_comp_δ_comp_whiskerLeft {X Y : C} {Y' : D} (σ : X ⟶ L ⊗ 𝟙_ C)
    (z : F.obj Y ⟶ Y') :
    F.map (σ ▷ Y ≫ (α_ L (𝟙_ C) Y).hom ≫ L ◁ (λ_ Y).hom) ≫ δ F L Y ≫ h.hom ▷ F.obj Y ≫ L' ◁ z =
      δ F X Y ≫ F.map σ ▷ F.obj Y ≫ δ F L (𝟙_ C) ▷ F.obj Y ≫ (h.hom ▷ F.obj (𝟙_ C)) ▷ F.obj Y ≫
        (L' ◁ η F) ▷ F.obj Y ≫ (L' ⊗ 𝟙_ D) ◁ z ≫ (α_ L' (𝟙_ D) Y').hom ≫
          L' ◁ (λ_ Y').hom := by
  rw [F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_leftUnitor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, leftUnitor_naturality,
    MonoidalCategory.whiskerLeft_comp, associator_naturality_middle_assoc,
    associator_naturality_left_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
    ← whisker_exchange]

include he in
/-- `zpowMapIso` is compatible with the products `L ⊗ L^{⊗ a} ≅ L^{⊗ (1 + a)}`. -/
lemma map_addIso_one_hom_comp_zpowMapIso_hom (a c : ℤ) (hc : 1 + a = c) :
    F.map (e.addIso 1 a c hc).hom ≫ (e.zpowMapIso e' F h c).hom =
      δ F _ _ ≫ ((e.zpowMapIso e' F h 1).hom ⊗ₘ (e.zpowMapIso e' F h a).hom) ≫
        (e'.addIso 1 a c hc).hom := by
  have hc' : a + 1 = c := by omega
  rw [e.addIso_succ 0 1 a a c rfl (zero_add a) hc hc',
    e'.addIso_succ 0 1 a a c rfl (zero_add a) hc hc', e.addIso_zero_left, e'.addIso_zero_left,
    zpowMapIso_hom_of_succIso he e' F h a c hc', zpowMapIso_hom_of_succIso he e' F h 0 1 rfl]
  simp only [eqToHom_refl, Category.comp_id]
  rw [← F.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, tensorHom_def, comp_whiskerRight]
  rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
  have := map_comp_δ_comp_whiskerLeft F h (e.succIso 0 1 rfl).hom (e.zpowMapIso e' F h a).hom =≫
    (e'.succIso a c hc').inv
  simp only [Category.assoc] at this
  exact this

include he in
/-- **`zpowMapIso` is compatible with the products of the integer tensor powers**: for a coherent
tensor inverse `e` of `L`, the identifications `F(L^{⊗ m}) ≅ L'^{⊗ m}` induced by `F L ≅ L'`
are compatible with `L^{⊗ a} ⊗ L^{⊗ b} ≅ L^{⊗ c}` and `L'^{⊗ a} ⊗ L'^{⊗ b} ≅ L'^{⊗ c}`. -/
theorem map_addIso_hom_comp_zpowMapIso_hom (a b c : ℤ) (hc : a + b = c) :
    F.map (e.addIso a b c hc).hom ≫ (e.zpowMapIso e' F h c).hom =
      δ F _ _ ≫ ((e.zpowMapIso e' F h a).hom ⊗ₘ (e.zpowMapIso e' F h b).hom) ≫
        (e'.addIso a b c hc).hom := by
  subst hc
  let P := e.intTensorFamily
  let Q := e'.intTensorFamily
  have hs : ∀ m, e.zpowMapIso e' F h m =
      IntTensorFamily.iso (P.map F) Q (e.zpowMapIso e' F h 1) m := by
    refine IntTensorFamily.iso_unique_of_step (P.map F) Q _ _ ?_ ?_
    · ext
      simp [IntTensorFamily.map, P, Q, intTensorFamily, zpowMapIso, tensorPowNatMapIso]
    · intro m
      simp only [IntTensorFamily.step, IntTensorFamily.mulIso, IntTensorFamily.map, P, Q,
        intTensorFamily, Iso.trans_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom, eqToIso.hom]
      have k := map_addIso_one_hom_comp_zpowMapIso_hom he e' F h m (m + 1) (add_comm 1 m)
      rw [← e.addIso_hom_eqToHom rfl (add_comm 1 m), ← e'.addIso_hom_eqToHom rfl (add_comm 1 m),
        F.map_comp, eqToHom_map] at k
      rw [← cancel_epi (δ F _ _)]
      simpa using k
  have := IntTensorFamily.map_iso_mul_eq P F Q (e.zpowMapIso e' F h 1) a b (a + b) rfl
  simp only [← hs] at this
  simpa [IntTensorFamily.mulIso, P, Q, intTensorFamily, addIso_hom_eqToHom] using this

end ZPowMap

/-! ### Coherence from a faithful braided functor trivialising `L` -/

section Detect

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A tensor inverse of `L` is coherent if it is coherent as a tensor inverse of an object
isomorphic to `L`. -/
lemma Coherent.of_ofIso {L L' : C} {e : TensorInverse L} (h : L ≅ L') (he : (e.ofIso h).Coherent) :
    e.Coherent := by
  have : (α_ L e.obj L).hom ≫ L ◁ (e.obj ◁ h.symm.inv ≫ e.obj ◁ h.inv ≫ e.leftIso.hom) ≫
      (ρ_ L).hom = (h.symm.inv ▷ e.obj ≫ h.inv ▷ e.obj ≫ e.rightIso.hom) ▷ L ≫ (λ_ L).hom :=
    he.ofIso h.symm
  simpa [Coherent] using this

/-- The image of a tensor inverse under a strong monoidal functor `F` is coherent if and only if
`F` identifies the two sides of the triangle identity. -/
lemma coherent_map_iff {L : C} (e : TensorInverse L) (F : C ⥤ D) [F.Monoidal] :
    (e.map F).Coherent ↔ F.map ((α_ L e.obj L).hom ≫ L ◁ e.leftIso.hom ≫ (ρ_ L).hom) =
      F.map (e.rightIso.hom ▷ L ≫ (λ_ L).hom) := by
  simp only [F.map_comp, Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_rightUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  simp only [Coherent, TensorInverse.map, Iso.trans_hom, Functor.Monoidal.μIso_hom,
    Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_epi (δ F (L ⊗ e.obj) L ≫ δ F L e.obj ▷ F.obj L)]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ_assoc]

/-- A faithful strong monoidal functor reflects coherence. -/
lemma Coherent.of_map {L : C} {e : TensorInverse L} (F : C ⥤ D) [F.Monoidal] [F.Faithful]
    (he : (e.map F).Coherent) : e.Coherent :=
  F.map_injective ((coherent_map_iff e F).1 he)

section Braided

variable [BraidedCategory C] [BraidedCategory D]

/-- A tensor inverse of the unit whose left identification is the braiding followed by the right
identification is coherent. -/
lemma coherent_of_leftIso_hom_eq_of_unit {e : TensorInverse (𝟙_ C)}
    (hl : e.leftIso.hom = (β_ e.obj (𝟙_ C)).hom ≫ e.rightIso.hom) : e.Coherent := by
  unfold Coherent
  rw [hl, braiding_tensorUnit_right, ← unitors_equal]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftUnitor_naturality]
  rw [unitors_equal, rightUnitor_naturality]
  have : (α_ (𝟙_ C) e.obj (𝟙_ C)).hom ≫ 𝟙_ C ◁ (ρ_ e.obj).hom ≫ 𝟙_ C ◁ (λ_ e.obj).inv ≫
      (λ_ (𝟙_ C ⊗ e.obj)).hom = (ρ_ (𝟙_ C ⊗ e.obj)).hom := by monoidal
  rw [reassoc_of% this]

/-- Transporting a tensor inverse along `L ≅ L'` preserves the property that its left
identification is the braiding followed by the right identification. -/
lemma leftIso_ofIso_hom_eq {L L' : C} {e : TensorInverse L} (h : L ≅ L')
    (hl : e.leftIso.hom = (β_ e.obj L).hom ≫ e.rightIso.hom) :
    (e.ofIso h).leftIso.hom = (β_ e.obj L').hom ≫ (e.ofIso h).rightIso.hom := by
  dsimp only [ofIso]
  simp [hl, BraidedCategory.braiding_naturality_right_assoc]

/-- A braided monoidal functor preserves the property that the left identification of a tensor
inverse is the braiding followed by the right identification. -/
lemma leftIso_map_hom_eq {L : C} {e : TensorInverse L} (F : C ⥤ D) [F.Braided]
    (hl : e.leftIso.hom = (β_ e.obj L).hom ≫ e.rightIso.hom) :
    (e.map F).leftIso.hom = (β_ (F.obj e.obj) (F.obj L)).hom ≫ (e.map F).rightIso.hom := by
  dsimp only [TensorInverse.map]
  simp [hl]

/-- **Coherence of a tensor inverse detected by a trivialisation**: a tensor inverse `M` of `L`
whose identification `M ⊗ L ≅ 𝟙` is the braiding followed by `L ⊗ M ≅ 𝟙` is coherent as soon as
a faithful braided monoidal functor sends `L` to the unit. -/
theorem Coherent.of_braided {L : C} {e : TensorInverse L}
    (hl : e.leftIso.hom = (β_ e.obj L).hom ≫ e.rightIso.hom) (F : C ⥤ D) [F.Braided] [F.Faithful]
    (u : F.obj L ≅ 𝟙_ D) : e.Coherent :=
  Coherent.of_map F (Coherent.of_ofIso u
    (coherent_of_leftIso_hom_eq_of_unit (leftIso_ofIso_hom_eq u (leftIso_map_hom_eq F hl))))

end Braided

end Detect

end CategoryTheory.MonoidalCategory.TensorInverse
