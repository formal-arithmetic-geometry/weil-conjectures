/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorAssociativity
public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorNaturality
public import WeilConjectures.CategoryTheory.IntTensorFamilyIso
public import WeilConjectures.SixFunctors.Etale.Derived.InvertibleSheafPowers

/-!
# Products of the tensor powers of an invertible sheaf in the derived category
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
lemma flat_tensorPowNat {F : Sheaf X.smallEtaleTopology A} (hF : ObjectProperty.flat F) :
    ∀ n : ℕ, ObjectProperty.flat (tensorPowNat F n)
  | 0 => ObjectProperty.prop_unit _
  | n + 1 => ObjectProperty.prop_tensor hF (flat_tensorPowNat hF n)

omit [MonoidalPreadditive A] [Abelian.HasFunctorialFlatResolution A] in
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


lemma zpowSingleFunctorIso_succ (a : ℤ) :
    (e.zpowSingleFunctorIso (a + 1)).hom = (e.singleFunctor.succIso' a).hom ≫
      (DerivedCategory.singleFunctor _ 0).obj L ◁ (e.zpowSingleFunctorIso a).hom ≫
        (singleFunctorObjTensorIso L _ e.flat).hom ≫
          (DerivedCategory.singleFunctor _ 0).map (e.succIso' a).inv := by
  rcases a with n | _ | k
  · change (tensorPowNatSingleFunctorIso L e.flat (n + 1)).hom = _
    simp [tensorPowNatSingleFunctorIso, succIso']
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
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
      ← MonoidalCategory.whiskerLeft_comp_assoc _ (singleFunctorObjTensorIso e.obj (𝟙_ _) e.flat_obj).hom,
      singleFunctorObjTensorIso_rightUnitor, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp
  · let T := tensorPowNatSingleFunctorIso e.obj e.flat_obj (k + 1)
    change T.hom = _
    have h₁ : (e.singleFunctor.succIso' (Int.negSucc (k + 1))).hom =
        (λ_ (tensorPowNat ((DerivedCategory.singleFunctor _ 0).obj e.obj) (k + 1))).inv ≫
          ((singleFunctorObjUnitIso A X).inv ≫ (DerivedCategory.singleFunctor _ 0).map e.rightIso.inv ≫
            (singleFunctorObjTensorIso L e.obj e.flat).inv) ▷ _ ≫ (α_ _ _ _).hom := by
      simp [succIso', singleFunctor]
      rfl
    have h₂ : (e.zpowSingleFunctorIso (Int.negSucc (k + 1))).hom =
        (DerivedCategory.singleFunctor _ 0).obj e.obj ◁ T.hom ≫
          (singleFunctorObjTensorIso e.obj (tensorPowNat e.obj (k + 1)) e.flat_obj).hom := by
      simp [zpowSingleFunctorIso, tensorPowNatSingleFunctorIso, T]
    have h₃ : (e.succIso' (Int.negSucc (k + 1))).inv = (α_ L e.obj (tensorPowNat e.obj (k + 1))).inv ≫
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
          (singleFunctorObjTensorIso (L ⊗ e.obj) _ (ObjectProperty.prop_tensor e.flat e.flat_obj)).hom := by
      rw [← cancel_epi (α_ _ _ _).hom, ← reassoc_of% hα]
      simp
    rw [h₁, h₂, h₃]
    simp only [Category.assoc, Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
    erw [reassoc_of% hα']
    rw [← singleFunctorObjTensorIso_whiskerRight_assoc _ _ _ (ObjectProperty.prop_unit _),
      singleFunctorObjTensorIso_leftUnitor, ← associator_naturality_right_assoc,
      Iso.hom_inv_id_assoc, ← whisker_exchange_assoc]
    simp only [← comp_whiskerRight_assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    erw [leftUnitor_naturality, Iso.inv_hom_id_assoc]

end CategoryTheory.MonoidalCategory.TensorInverse
