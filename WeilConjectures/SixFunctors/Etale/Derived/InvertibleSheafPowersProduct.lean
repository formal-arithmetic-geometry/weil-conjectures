/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorAssociativity
public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorNaturality
public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorPullback
public import WeilConjectures.CategoryTheory.IntTensorFamilyIso
public import WeilConjectures.SixFunctors.Etale.Derived.InvertibleSheafPowers
public import WeilConjectures.SixFunctors.Etale.Derived.PullbackIntTensorFamily

/-!
# Products of the tensor powers of an invertible sheaf in the derived category

Let `L` be an `A`-valued étale sheaf with a tensor inverse `e`. The integer tensor powers of `L`,
placed in degree zero, form a coherent family in `D(X_ét)`
(`CategoryTheory.MonoidalCategory.TensorInverse.singleIntTensorFamily`), the products being
`L^{⊗ a}[0] ⊗ᴸ L^{⊗ b}[0] ≅ (L^{⊗ a} ⊗ L^{⊗ b})[0] ≅ L^{⊗ (a + b)}[0]`; its unit and
associativity laws are those of the degree-zero tensor comparisons
(`AlgebraicGeometry.Etale.singleFunctorObjTensorIso`).

The identifications `L[0]^{⊗ m} ≅ (L^{⊗ m})[0]`
(`CategoryTheory.MonoidalCategory.TensorInverse.zpowSingleFunctorIso`) are compatible with the
products (`CategoryTheory.MonoidalCategory.TensorInverse.addIso_hom_comp_zpowSingleFunctorIso_hom`):
they satisfy the successor equations, so they are the comparison of coherent families extending
the one in degree one (`CategoryTheory.MonoidalCategory.IntTensorFamily.iso_unique_of_step`).
-/

@[expose] public section

universe u' u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Etale

namespace CategoryTheory.MonoidalCategory.TensorInverse

variable {A : Type u'} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] {X : Scheme.{u}}
  {L : Sheaf X.smallEtaleTopology A} (e : TensorInverse L)

@[reassoc]
private lemma singleFunctorObjTensorIso_whiskerRight {L L' : Sheaf X.smallEtaleTopology A}
    (M : Sheaf X.smallEtaleTopology A) (f : L ⟶ L') (hL : ObjectProperty.flat L)
    (hL' : ObjectProperty.flat L') :
    (DerivedCategory.singleFunctor _ 0).map f ▷ (DerivedCategory.singleFunctor _ 0).obj M ≫
      (singleFunctorObjTensorIso L' M hL').hom =
    (singleFunctorObjTensorIso L M hL).hom ≫ (DerivedCategory.singleFunctor _ 0).map (f ▷ M) := by
  simpa using singleFunctorObjTensorIso_hom_naturality f (𝟙 M) hL hL'

@[reassoc]
private lemma singleFunctorObjTensorIso_whiskerLeft {M M' : Sheaf X.smallEtaleTopology A}
    (L : Sheaf X.smallEtaleTopology A) (g : M ⟶ M') (hL : ObjectProperty.flat L) :
    (DerivedCategory.singleFunctor _ 0).obj L ◁ (DerivedCategory.singleFunctor _ 0).map g ≫
      (singleFunctorObjTensorIso L M' hL).hom =
    (singleFunctorObjTensorIso L M hL).hom ≫ (DerivedCategory.singleFunctor _ 0).map (L ◁ g) := by
  simpa using singleFunctorObjTensorIso_hom_naturality (𝟙 L) g hL hL

omit [MonoidalPreadditive A] [Abelian.HasFunctorialFlatResolution A] in
/-- The tensor powers of a flat sheaf are flat. -/
lemma flat_tensorPowNat {F : Sheaf X.smallEtaleTopology A} (hF : ObjectProperty.flat F) :
    ∀ n : ℕ, ObjectProperty.flat (tensorPowNat F n)
  | 0 => ObjectProperty.prop_unit _
  | n + 1 => ObjectProperty.prop_tensor hF (flat_tensorPowNat hF n)

omit [MonoidalPreadditive A] [Abelian.HasFunctorialFlatResolution A] in
/-- The integer tensor powers of a sheaf with a tensor inverse are flat. -/
lemma flat_zpow : ∀ m : ℤ, ObjectProperty.flat (e.zpow m)
  | .ofNat n => flat_tensorPowNat e.flat n
  | .negSucc n => flat_tensorPowNat e.flat_obj (n + 1)

/-- The integer tensor powers of `L`, placed in degree zero, form a coherent family in `D(X_ét)`:
the products `L^{⊗ a}[0] ⊗ᴸ L^{⊗ b}[0] ≅ (L^{⊗ a} ⊗ L^{⊗ b})[0] ≅ L^{⊗ (a + b)}[0]`. -/
noncomputable def singleIntTensorFamily :
    IntTensorFamily (DerivedCategory (Sheaf X.smallEtaleTopology A)) where
  obj m := (DerivedCategory.singleFunctor _ 0).obj (e.zpow m)
  zeroIso := singleFunctorObjUnitIso A X
  addIso a b := singleFunctorObjTensorIso _ _ (e.flat_zpow a) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (e.addIso a b (a + b) rfl)
  zero_left m := by
    rw [← singleFunctorObjTensorIso_leftUnitor]
    simp only [Iso.trans_hom, Functor.mapIso_hom, e.addIso_zero_left, Functor.map_comp,
      eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  zero_right m := by
    rw [← singleFunctorObjTensorIso_rightUnitor _ (e.flat_zpow m)]
    simp only [Iso.trans_hom, Functor.mapIso_hom, e.addIso_zero_right, Functor.map_comp,
      eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  assoc a b c := by
    have h := congrArg (DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology A) 0).map
      (e.addIso_assoc a b c (a + b) (b + c) (a + b + c) rfl rfl rfl (by rw [add_assoc]))
    have hα := singleFunctorObjTensorIso_associativity (e.zpow a) (e.zpow b) (e.zpow c)
      (e.flat_zpow a) (e.flat_zpow b)
    rw [derivedTensorAssociator_eq] at hα
    simp only [Functor.map_comp] at h
    simp only [Iso.trans_hom, Functor.mapIso_hom, comp_whiskerRight, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    rw [singleFunctorObjTensorIso_whiskerRight_assoc _ _ (ObjectProperty.prop_tensor (e.flat_zpow a)
        (e.flat_zpow b)) (e.flat_zpow (a + b)), h, reassoc_of% hα,
      ← singleFunctorObjTensorIso_whiskerLeft_assoc _ _ (e.flat_zpow a),
      ← e.addIso_hom_eqToHom (c := a + (b + c)) rfl (add_assoc a b c).symm, Functor.map_comp,
      eqToHom_map]


/-- `L[0]^{⊗ (a + 1)} ≅ (L^{⊗ (a + 1)})[0]` is `L[0]^{⊗ (a + 1)} ≅ L[0] ⊗ L[0]^{⊗ a} ≅
L[0] ⊗ᴸ (L^{⊗ a})[0] ≅ (L ⊗ L^{⊗ a})[0] ≅ (L^{⊗ (a + 1)})[0]`. -/
lemma zpowSingleFunctorIso_succ (a : ℤ) :
    (e.zpowSingleFunctorIso (a + 1)).hom = (e.singleFunctor.succIso' a).hom ≫
      (DerivedCategory.singleFunctor _ 0).obj L ◁ (e.zpowSingleFunctorIso a).hom ≫
        (singleFunctorObjTensorIso L _ e.flat).hom ≫
          (DerivedCategory.singleFunctor _ 0).map (e.succIso' a).inv := by
  rcases a with n | _ | k
  · change (tensorPowNatSingleFunctorIso L e.flat (n + 1)).hom =
      𝟙 _ ≫ _ ◁ (tensorPowNatSingleFunctorIso L e.flat n).hom ≫
        (singleFunctorObjTensorIso L _ e.flat).hom ≫ (DerivedCategory.singleFunctor _ 0).map (𝟙 _)
    simp [tensorPowNatSingleFunctorIso]
  · have h₁ : (e.singleFunctor.succIso' (Int.negSucc 0)).hom = (singleFunctorObjUnitIso A X).inv ≫
        (DerivedCategory.singleFunctor _ 0).map e.rightIso.inv ≫
          (singleFunctorObjTensorIso L e.obj e.flat).inv ≫
            (DerivedCategory.singleFunctor _ 0).obj L ◁
              (ρ_ ((DerivedCategory.singleFunctor _ 0).obj e.obj)).inv := by
      simp [succIso', singleFunctor]
    have h₂ : (e.zpowSingleFunctorIso (Int.negSucc 0)).hom =
        (DerivedCategory.singleFunctor _ 0).obj e.obj ◁ (singleFunctorObjUnitIso A X).inv ≫
          (singleFunctorObjTensorIso e.obj (𝟙_ _) e.flat_obj).hom := by
      simp [zpowSingleFunctorIso, tensorPowNatSingleFunctorIso]
      rfl
    have h₃ : (e.succIso' (Int.negSucc 0)).inv = L ◁ (ρ_ e.obj).hom ≫ e.rightIso.hom := by
      simp [succIso']
    change (singleFunctorObjUnitIso A X).inv = _
    rw [h₁, h₂, h₃]
    simp only [Category.assoc, Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
    rw [← singleFunctorObjTensorIso_whiskerLeft_assoc _ _ e.flat,
      ← MonoidalCategory.whiskerLeft_comp_assoc _
        (singleFunctorObjTensorIso e.obj (𝟙_ _) e.flat_obj).hom,
      singleFunctorObjTensorIso_rightUnitor, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp
  · let T := tensorPowNatSingleFunctorIso e.obj e.flat_obj (k + 1)
    change T.hom = _
    have h₁ : (e.singleFunctor.succIso' (Int.negSucc (k + 1))).hom =
        (λ_ (tensorPowNat ((DerivedCategory.singleFunctor _ 0).obj e.obj) (k + 1))).inv ≫
          ((singleFunctorObjUnitIso A X).inv ≫
            (DerivedCategory.singleFunctor _ 0).map e.rightIso.inv ≫
            (singleFunctorObjTensorIso L e.obj e.flat).inv) ▷ _ ≫ (α_ _ _ _).hom := by
      simp [succIso', singleFunctor]
      rfl
    have h₂ : (e.zpowSingleFunctorIso (Int.negSucc (k + 1))).hom =
        (DerivedCategory.singleFunctor _ 0).obj e.obj ◁ T.hom ≫
          (singleFunctorObjTensorIso e.obj (tensorPowNat e.obj (k + 1)) e.flat_obj).hom := by
      simp [zpowSingleFunctorIso, tensorPowNatSingleFunctorIso, T]
    have h₃ : (e.succIso' (Int.negSucc (k + 1))).inv =
        (α_ L e.obj (tensorPowNat e.obj (k + 1))).inv ≫
        e.rightIso.hom ▷ _ ≫ (λ_ _).hom := by
      simp [succIso']
      rfl
    have hα := singleFunctorObjTensorIso_associativity L e.obj (tensorPowNat e.obj (k + 1))
      e.flat e.flat_obj
    rw [derivedTensorAssociator_eq] at hα
    have hα' : (DerivedCategory.singleFunctor _ 0).obj L ◁
          (singleFunctorObjTensorIso e.obj (tensorPowNat e.obj (k + 1)) e.flat_obj).hom ≫
        (singleFunctorObjTensorIso L _ e.flat).hom ≫
          (DerivedCategory.singleFunctor _ 0).map (α_ L e.obj (tensorPowNat e.obj (k + 1))).inv =
        (α_ _ _ _).inv ≫ (singleFunctorObjTensorIso L e.obj e.flat).hom ▷ _ ≫
          (singleFunctorObjTensorIso (L ⊗ e.obj) _
            (ObjectProperty.prop_tensor e.flat e.flat_obj)).hom := by
      rw [← cancel_epi (α_ _ _ _).hom, ← reassoc_of% hα]
      simp
    rw [h₁, h₂, h₃]
    simp only [Category.assoc, Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
    erw [reassoc_of% hα']
    rw [← singleFunctorObjTensorIso_whiskerRight_assoc _ _ _ (ObjectProperty.prop_unit _),
      singleFunctorObjTensorIso_leftUnitor, ← associator_naturality_right_assoc,
      Iso.hom_inv_id_assoc, ← whisker_exchange_assoc]
    simp only [← comp_whiskerRight_assoc, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    erw [leftUnitor_naturality, Iso.inv_hom_id_assoc]


/-- `zpowSingleFunctorIso_succ` for a successor `a'` of `a`. -/
lemma zpowSingleFunctorIso_hom_of_succIso (a a' : ℤ) (ha : a + 1 = a') :
    (e.zpowSingleFunctorIso a').hom = (e.singleFunctor.succIso a a' ha).hom ≫
      (DerivedCategory.singleFunctor _ 0).obj L ◁ (e.zpowSingleFunctorIso a).hom ≫
        (singleFunctorObjTensorIso L _ e.flat).hom ≫
          (DerivedCategory.singleFunctor _ 0).map (e.succIso a a' ha).inv := by
  subst ha
  simpa [succIso] using e.zpowSingleFunctorIso_succ a

/-- `zpowSingleFunctorIso` is compatible with the products `L ⊗ L^{⊗ a} ≅ L^{⊗ (1 + a)}`. -/
lemma addIso_one_hom_comp_zpowSingleFunctorIso_hom (a c : ℤ) (hc : 1 + a = c) :
    (e.singleFunctor.addIso 1 a c hc).hom ≫ (e.zpowSingleFunctorIso c).hom =
      ((e.zpowSingleFunctorIso 1).hom ⊗ₘ (e.zpowSingleFunctorIso a).hom) ≫
        (singleFunctorObjTensorIso _ _ (e.flat_zpow 1)).hom ≫
          (DerivedCategory.singleFunctor _ 0).map (e.addIso 1 a c hc).hom := by
  have hc' : a + 1 = c := by omega
  rw [e.addIso_succ 0 1 a a c rfl (zero_add a) hc hc',
    e.singleFunctor.addIso_succ 0 1 a a c rfl (zero_add a) hc hc', e.addIso_zero_left,
    e.singleFunctor.addIso_zero_left, e.zpowSingleFunctorIso_hom_of_succIso a c hc',
    e.zpowSingleFunctorIso_hom_of_succIso 0 1 rfl]
  simp only [eqToHom_refl, Category.comp_id, Category.assoc, Functor.map_comp]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc, tensorHom_def, comp_whiskerRight, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc, singleFunctorObjTensorIso_whiskerRight_assoc _ _
    (ObjectProperty.prop_tensor e.flat (e.flat_zpow 0)) (e.flat_zpow 1), ← Functor.map_comp_assoc,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, CategoryTheory.Functor.map_id,
    Category.id_comp, ← whisker_exchange_assoc]
  have hα := singleFunctorObjTensorIso_associativity L (e.zpow 0) (e.zpow a) e.flat (e.flat_zpow 0)
  rw [derivedTensorAssociator_eq] at hα
  rw [reassoc_of% hα, ← singleFunctorObjTensorIso_whiskerLeft _ _ e.flat,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hl : (singleFunctorObjTensorIso (e.zpow 0) (e.zpow a) (e.flat_zpow 0)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (λ_ (e.zpow a)).hom =
        (singleFunctorObjUnitIso A X).hom ▷ _ ≫ (λ_ _).hom :=
    singleFunctorObjTensorIso_leftUnitor (e.zpow a)
  rw [hl]
  have hz : (e.zpowSingleFunctorIso 0).hom = (singleFunctorObjUnitIso A X).inv := rfl
  rw [hz, associator_naturality_right_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, whisker_exchange_assoc, inv_hom_whiskerRight_assoc, leftUnitor_naturality]


/-- **The products of the tensor powers of `L[0]` are those of `L`, placed in degree zero**:
`L[0]^{⊗ a} ⊗ L[0]^{⊗ b} ≅ L[0]^{⊗ c}` is, through `L[0]^{⊗ m} ≅ (L^{⊗ m})[0]`
(`CategoryTheory.MonoidalCategory.TensorInverse.zpowSingleFunctorIso`), the comparison
`(L^{⊗ a})[0] ⊗ᴸ (L^{⊗ b})[0] ≅ (L^{⊗ a} ⊗ L^{⊗ b})[0]` followed by the product
`L^{⊗ a} ⊗ L^{⊗ b} ≅ L^{⊗ c}` placed in degree zero. -/
theorem addIso_hom_comp_zpowSingleFunctorIso_hom (a b c : ℤ) (hc : a + b = c) :
    (e.singleFunctor.addIso a b c hc).hom ≫ (e.zpowSingleFunctorIso c).hom =
      ((e.zpowSingleFunctorIso a).hom ⊗ₘ (e.zpowSingleFunctorIso b).hom) ≫
        (singleFunctorObjTensorIso _ _ (e.flat_zpow a)).hom ≫
          (DerivedCategory.singleFunctor _ 0).map (e.addIso a b c hc).hom := by
  subst hc
  let P := e.singleFunctor.intTensorFamily
  let Q := e.singleIntTensorFamily
  have hs : ∀ m, e.zpowSingleFunctorIso m =
      IntTensorFamily.iso P Q (e.zpowSingleFunctorIso 1) m := by
    refine IntTensorFamily.iso_unique_of_step P Q _ _ ?_ ?_
    · ext
      simp [P, Q, intTensorFamily, singleIntTensorFamily]
      rfl
    · intro m
      simp only [IntTensorFamily.step, IntTensorFamily.mulIso, P, Q, intTensorFamily,
        singleIntTensorFamily, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
      have k := e.addIso_one_hom_comp_zpowSingleFunctorIso_hom m (m + 1) (add_comm 1 m)
      rw [← e.addIso_hom_eqToHom rfl (add_comm 1 m),
        ← e.singleFunctor.addIso_hom_eqToHom rfl (add_comm 1 m), Functor.map_comp,
        eqToHom_map] at k
      simpa using k
  have := IntTensorFamily.iso_mul P Q (e.zpowSingleFunctorIso 1) a b (a + b) rfl
  simp only [← hs] at this
  simpa [IntTensorFamily.mulIso, P, Q, intTensorFamily, singleIntTensorFamily] using this

end CategoryTheory.MonoidalCategory.TensorInverse

namespace AlgebraicGeometry.Etale

open scoped CategoryTheory.Functor
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A : Type u'} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] [Etale.UpperStarPreservesFlat A]
  {S X : Scheme.{u}} {L : Sheaf S.smallEtaleTopology A} (e : TensorInverse L) (π : X ⟶ S)

/-- **The pulled back powers of an invertible sheaf placed in degree zero**: on the pullback
`Lπ^*(L[0]^{⊗ m})` of the tensor powers of `L[0]`, the identifications
`Lπ^*(L[0]^{⊗ m}) ≅ Lπ^*((L^{⊗ m})[0]) ≅ (π^*(L^{⊗ m}))[0]` carry the products of the pulled back
family to `(π^* L^{⊗ a})[0] ⊗ᴸ (π^* L^{⊗ b})[0] ≅ (π^* L^{⊗ a} ⊗ π^* L^{⊗ b})[0] ≅
(π^*(L^{⊗ a} ⊗ L^{⊗ b}))[0] ≅ (π^* L^{⊗ (a + b)})[0]`. -/
@[reassoc]
theorem pullbackIntTensorFamily_addIso_hom_comp (a b : ℤ) :
    ((pullbackIntTensorFamily A e.singleFunctor.intTensorFamily π).addIso a b).hom ≫
        L((π)^*[A]).map (e.zpowSingleFunctorIso (a + b)).hom ≫
          (singleFunctorCompLeftDerivedUpperStarIso A π).hom.app (e.zpow (a + b)) =
      ((L((π)^*[A]).map (e.zpowSingleFunctorIso a).hom ≫
            (singleFunctorCompLeftDerivedUpperStarIso A π).hom.app (e.zpow a)) ⊗ₘ
          (L((π)^*[A]).map (e.zpowSingleFunctorIso b).hom ≫
            (singleFunctorCompLeftDerivedUpperStarIso A π).hom.app (e.zpow b))) ≫
        (singleFunctorObjTensorIso _ _ (Functor.PreservesFlat.flat_obj (e.flat_zpow a))).hom ≫
          (DerivedCategory.singleFunctor _ 0).map
            (μ (π)^*[A] _ _ ≫ (π)^*[A].map (e.addIso a b (a + b) rfl).hom) := by
  let := leftDerivedUpperStarOplaxMonoidal A π
  have := isIso_leftDerivedUpperStarOplaxMonoidal_δ A π
  have hδ : ∀ K M, δ L((π)^*[A]) K M = ((leftDerivedUpperStarTensorComparison A π).app K).app M :=
    fun _ _ ↦ rfl
  have hP := singleFunctorObjTensorIso_pullback π (e.zpow a) (e.zpow b) (e.flat_zpow a)
  have hc := (singleFunctorCompLeftDerivedUpperStarIso A π).hom.naturality
    (e.addIso a b (a + b) rfl).hom
  simp only [Functor.comp_map] at hc
  simp only [pullbackIntTensorFamily, IntTensorFamily.map, TensorInverse.intTensorFamily,
    Iso.trans_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, TensorInverse.addIso_hom_comp_zpowSingleFunctorIso_hom,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hc]
  have hP' := hP =≫ (DerivedCategory.singleFunctor _ 0).map (μ (π)^*[A] (e.zpow a) (e.zpow b))
  simp only [Category.assoc, ← Functor.map_comp, Functor.Monoidal.δ_μ,
    CategoryTheory.Functor.map_id] at hP'
  rw [reassoc_of% hP', ← hδ, ← δ_natural_assoc, IsIso.inv_hom_id_assoc]
  simp only [tensorHom_comp_tensorHom_assoc, Functor.map_comp]

end AlgebraicGeometry.Etale
