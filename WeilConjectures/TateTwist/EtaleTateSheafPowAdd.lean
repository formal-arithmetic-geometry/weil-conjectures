/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorAssociativity
public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorNaturality
public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorPullback
public import WeilConjectures.CategoryTheory.Monoidal.BraidingSelfTrivial
public import WeilConjectures.SixFunctors.Etale.Derived.InvertibleSheafPowersProduct
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Surjective
public import WeilConjectures.Tactic.TransportExact
public import WeilConjectures.TateTwist.EtaleTateSheafPow

import WeilConjectures.Tactic.HEqCongr

/-!
# Additivity of the étale Tate sheaves and Tate twists of nonnegative weight

Let `Λ` be a commutative ring of positive characteristic `n` and `X` a scheme on which `n` is
invertible. The tensor powers `Λ_X(1)^{⊗ d}` of the Tate sheaf (`Etale.tateSheafPow`) satisfy
`P 0 = 𝟙` and `P (d + 1) = P d ⊗ Λ_X(1)`; this file constructs the additivity
`Λ_X(1)^{⊗ d} ⊗ Λ_X(1)^{⊗ e} ≅ Λ_X(1)^{⊗ (d + e)}` by induction on `e` with the right unitor and
the associators (`Etale.tateSheafPowAddIso`), and shows that, placed in degree zero, it is the
additivity `Λ_X(d) ⊗ᴸ Λ_X(e) ≅ Λ_X(d + e)` of the Tate twist datum `Etale.hasTateTwist`
(`Etale.twistObjectAddIso_hom_comp_tateObjectNatIsoSingleFunctor_hom`).

The Tate twists are pulled back from `S = Spec ℤ[1/n]`, where the product of the nonnegative
tensor powers of `Λ_S(1)` puts the new factors on the *left*, while `Λ_X(1)^{⊗ d}` puts them on the
right; the identifications `Etale.tateTwistSheafNatIso` reverse the order of the factors using
the braidings. They are compatible with the products because the self-braiding of `Λ_X(1)` is
trivial (`Etale.braiding_tateSheaf_self`): `Λ_X(1)` is trivialized on an étale cover
(`Etale.map_addIso_hom_comp_tateTwistSheafNatIso_hom`). The rest of the comparison is formal:
the products of the tensor powers of `L[0]` for a sheaf `L` with a tensor inverse are those of
`L` placed in degree zero
(`TensorInverse.addIso_hom_comp_zpowSingleFunctorIso_hom`),
and the derived pullback is compatible with the comparisons `F[0] ⊗ᴸ G[0] ≅ (F ⊗ G)[0]`.
-/

@[expose] public section

universe u' u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- Let `F` be a monoidal functor, and `f : A ⊗ B ⟶ AB`, `f₁ : B ⊗ T ⟶ BT`, `f₂ : AB ⊗ T ⟶ ABT`
and `f' : A ⊗ BT ⟶ ABT` be morphisms satisfying the associativity law, `f₁` being an isomorphism.
If `f`, `f₁` and `f₂` are compatible, through the tensor maps of `F`, with morphisms to objects
of the form `A' ⊗ B' ⟶ AB'`, `B' ⊗ (𝟙 ⊗ L) ⟶ B' ⊗ L` and `AB' ⊗ (𝟙 ⊗ L) ⟶ AB' ⊗ L` (the latter
two given by the right unitor), then `f'` is compatible with `A' ⊗ (B' ⊗ L) ⟶ AB' ⊗ L`. -/
lemma map_comp_eq_of_associator {A B T AB BT ABT : C} {A' B' AB' L : D}
    (f : A ⊗ B ⟶ AB) (f₁ : B ⊗ T ⟶ BT) (f₂ : AB ⊗ T ⟶ ABT) (f' : A ⊗ BT ⟶ ABT) [IsIso f₁]
    (hf : f ▷ T ≫ f₂ = (α_ A B T).hom ≫ A ◁ f₁ ≫ f')
    (add : A' ⊗ B' ⟶ AB') (rA : F.obj A ⟶ A') (rB : F.obj B ⟶ B') (rAB : F.obj AB ⟶ AB')
    (rT : F.obj T ⟶ 𝟙_ D ⊗ L) (rBT : F.obj BT ⟶ B' ⊗ L) (rABT : F.obj ABT ⟶ AB' ⊗ L)
    (h : F.map f ≫ rAB = δ F A B ≫ (rA ⊗ₘ rB) ≫ add)
    (h₁ : F.map f₁ ≫ rBT = δ F B T ≫ (rB ⊗ₘ rT) ≫ (α_ _ _ _).inv ≫ (ρ_ B').hom ▷ L)
    (h₂ : F.map f₂ ≫ rABT = δ F AB T ≫ (rAB ⊗ₘ rT) ≫ (α_ _ _ _).inv ≫ (ρ_ AB').hom ▷ L) :
    F.map f' ≫ rABT = δ F A BT ≫ (rA ⊗ₘ rBT) ≫ (α_ _ _ _).inv ≫ add ▷ L := by
  rw [← cancel_epi (F.map ((α_ A B T).hom ≫ A ◁ f₁)), ← F.map_comp_assoc, Category.assoc,
    ← hf, F.map_comp_assoc, h₂, F.map_comp_assoc, ← δ_natural_right_assoc,
    ← δ_natural_left_assoc, MonoidalCategory.whiskerRight_comp_tensorHom_assoc, h,
    MonoidalCategory.whiskerLeft_comp_tensorHom_assoc, h₁,
    ← MonoidalCategory.whiskerRight_comp_tensorHom_assoc,
    ← MonoidalCategory.whiskerLeft_comp_tensorHom_assoc, ← OplaxMonoidal.associativity_assoc]
  congr 2
  monoidal

/-- Let `F` be a monoidal functor to a braided category, `f : M ⊗ T ⟶ MT` be compatible, through
the tensor maps of `F`, with the morphism `P ⊗ (𝟙 ⊗ L) ⟶ P ⊗ L` given by the right unitor, and
`L` have trivial self-braiding. Then, for `u : F ℓ ⟶ L`, the morphism
`(ℓ ⊗ M) ⊗ T ⟶ ℓ ⊗ MT` given by the associator and `f` is compatible with
`(P ⊗ L) ⊗ (𝟙 ⊗ L) ⟶ (P ⊗ L) ⊗ L`, where `F (ℓ ⊗ M) ⟶ P ⊗ L` and `F (ℓ ⊗ MT) ⟶ (P ⊗ L) ⊗ L`
are built from `u` and the braidings. -/
lemma map_comp_braiding_eq [BraidedCategory D] {ℓ M T MT : C} {L P : D} (f : M ⊗ T ⟶ MT)
    (u : F.obj ℓ ⟶ L) (rM : F.obj M ⟶ P) (rT : F.obj T ⟶ 𝟙_ D ⊗ L) (rMT : F.obj MT ⟶ P ⊗ L)
    (hβ : (β_ L L).hom = 𝟙 _)
    (h : F.map f ≫ rMT = δ F M T ≫ (rM ⊗ₘ rT) ≫ (α_ _ _ _).inv ≫ (ρ_ P).hom ▷ L) :
    F.map ((α_ ℓ M T).hom ≫ ℓ ◁ f) ≫ δ F ℓ MT ≫ (u ⊗ₘ rMT) ≫ (β_ L (P ⊗ L)).hom =
      δ F (ℓ ⊗ M) T ≫ ((δ F ℓ M ≫ (u ⊗ₘ rM) ≫ (β_ L P).hom) ⊗ₘ rT) ≫ (α_ _ _ _).inv ≫
        (ρ_ (P ⊗ L)).hom ▷ L := by
  rw [F.map_comp_assoc, ← δ_natural_right_assoc, MonoidalCategory.whiskerLeft_comp_tensorHom_assoc,
    h, ← MonoidalCategory.whiskerLeft_comp_tensorHom_assoc, ← OplaxMonoidal.associativity_assoc,
    ← MonoidalCategory.whiskerRight_comp_tensorHom_assoc]
  congr 2
  have e₁ : ((u ⊗ₘ rM) ≫ (β_ L P).hom ⊗ₘ rT) = ((u ⊗ₘ rM) ⊗ₘ rT) ≫ (β_ L P).hom ▷ _ := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id]
  have e₂ : (u ⊗ₘ (rM ⊗ₘ rT) ≫ (α_ P (𝟙_ D) L).inv ≫ (ρ_ P).hom ▷ L) =
      (u ⊗ₘ (rM ⊗ₘ rT)) ≫ L ◁ ((α_ P (𝟙_ D) L).inv ≫ (ρ_ P).hom ▷ L) := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id]
  rw [e₁, e₂, Category.assoc, BraidedCategory.braiding_naturality_right,
    ← associator_naturality_assoc, Category.assoc]
  congr 1
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom L,
    hβ, braiding_tensorUnit_right]
  monoidal

/-- Let `c : S' ⋙ L ⟶ P ⋙ S` be a natural transformation, with `L` and `P` oplax monoidal, and
let `a : U ⊗ U' ⟶ U''` be identified through `z`, `z'`, `z''` with `S' f` composed with a tensor
comparison `T'`, for `f : A ⊗ A' ⟶ A''`. If `P f` is identified through `τ`, `τ'`, `τ''` with
`g : Q ⊗ Q' ⟶ Q''`, and the tensor comparisons `T'`, `T_P`, `T_Q` are compatible with `c` and with
`τ`, `τ'`, then `L a` is identified with `g` through the composites `L z ≫ c ≫ S τ`. -/
lemma map_comp_map_comp_app_comp_map_eq {C' C D' D : Type*} [Category* C'] [Category* C]
    [Category* D'] [Category* D] [MonoidalCategory C'] [MonoidalCategory C] [MonoidalCategory D']
    [MonoidalCategory D] (P : C' ⥤ C) [P.OplaxMonoidal] (S' : C' ⥤ D') (S : C ⥤ D)
    (L : D' ⥤ D) [L.OplaxMonoidal] (c : S' ⋙ L ⟶ P ⋙ S)
    {U U' U'' : D'} {A A' A'' : C'} {Q Q' Q'' : C}
    (a : U ⊗ U' ⟶ U'') (z : U ⟶ S'.obj A) (z' : U' ⟶ S'.obj A') (z'' : U'' ⟶ S'.obj A'')
    (T' : S'.obj A ⊗ S'.obj A' ⟶ S'.obj (A ⊗ A')) (f : A ⊗ A' ⟶ A'')
    (ha : a ≫ z'' = (z ⊗ₘ z') ≫ T' ≫ S'.map f)
    (τ : P.obj A ⟶ Q) (τ' : P.obj A' ⟶ Q') (τ'' : P.obj A'' ⟶ Q'') (g : Q ⊗ Q' ⟶ Q'')
    (hf : P.map f ≫ τ'' = δ P A A' ≫ (τ ⊗ₘ τ') ≫ g)
    (TP : S.obj (P.obj A) ⊗ S.obj (P.obj A') ⟶ S.obj (P.obj A ⊗ P.obj A'))
    (hT : L.map T' ≫ c.app (A ⊗ A') ≫ S.map (δ P A A') =
      δ L (S'.obj A) (S'.obj A') ≫ (c.app A ⊗ₘ c.app A') ≫ TP)
    (TQ : S.obj Q ⊗ S.obj Q' ⟶ S.obj (Q ⊗ Q'))
    (hn : (S.map τ ⊗ₘ S.map τ') ≫ TQ = TP ≫ S.map (τ ⊗ₘ τ')) :
    L.map a ≫ L.map z'' ≫ c.app A'' ≫ S.map τ'' =
      δ L U U' ≫ ((L.map z ≫ c.app A ≫ S.map τ) ⊗ₘ (L.map z' ≫ c.app A' ≫ S.map τ')) ≫
        TQ ≫ S.map g := by
  have hc := c.naturality f
  simp only [Functor.comp_obj, Functor.comp_map] at hc
  rw [← L.map_comp_assoc, ha, L.map_comp_assoc, L.map_comp_assoc, reassoc_of% hc,
    ← S.map_comp, hf, S.map_comp, S.map_comp, reassoc_of% hT, ← reassoc_of% hn,
    ← δ_natural_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

end CategoryTheory.Functor

namespace CategoryTheory.MonoidalCategory.TensorInverse

section SuccIso

variable {C : Type*} [Category* C] [MonoidalCategory C] {L : C} (e : TensorInverse L)

/-- For nonnegative indices, the successor isomorphism `L^{⊗ (k + 1)} ≅ L ⊗ L^{⊗ k}` is the
identity. -/
lemma succIso_natCast_hom (k : ℕ) (h : (k : ℤ) + 1 = (k + 1 : ℕ)) :
    (e.succIso k (k + 1 : ℕ) h).hom = 𝟙 _ := by
  simp only [succIso, succIso', Iso.trans_hom, eqToIso.hom, Iso.refl_hom]
  exact (Category.comp_id _).trans (eqToHom_refl _ _)

/-- For nonnegative indices, the successor isomorphism `L^{⊗ (k + 1)} ≅ L ⊗ L^{⊗ k}` is the
identity; inverse version. -/
lemma succIso_natCast_inv (k : ℕ) (h : (k : ℤ) + 1 = (k + 1 : ℕ)) :
    (e.succIso k (k + 1 : ℕ) h).inv = 𝟙 _ := by
  simp only [succIso, succIso', Iso.trans_inv, eqToIso.inv, Iso.refl_inv]
  exact (Category.id_comp _).trans (eqToHom_refl _ _)

end SuccIso

end CategoryTheory.MonoidalCategory.TensorInverse

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] (X : Scheme.{u})

/-- The additivity `Λ_X(1)^{⊗ d} ⊗ Λ_X(1)^{⊗ e} ≅ Λ_X(1)^{⊗ (d + e)}` of the tensor powers of the
étale Tate sheaf: the right unitor for `e = 0`, and for `e + 1` the associator followed by the
identification for `e`. -/
noncomputable def tateSheafPowAddIso (d : ℕ) :
    (e : ℕ) → tateSheafPow Λ X d ⊗ tateSheafPow Λ X e ≅ tateSheafPow Λ X (d + e)
  | 0 => ρ_ _
  | e + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (tateSheafPowAddIso d e) _

lemma tateSheafPowAddIso_zero (d : ℕ) : tateSheafPowAddIso Λ X d 0 = ρ_ _ := rfl

lemma tateSheafPowAddIso_succ (d e : ℕ) :
    tateSheafPowAddIso Λ X d (e + 1) =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (tateSheafPowAddIso Λ X d e) _ := rfl

variable [NeZero (ringChar Λ)]

/-- The self-braiding of the Tate sheaf `Λ_S(1)` of `S = Spec ℤ[1/n]` is trivial: it becomes
the constant sheaf on the étale cover `V ⟶ S` adjoining a primitive `n`-th root of unity, and the
pullback along `V ⟶ S` is faithful and braided. -/
lemma braiding_tateSheaf_invertibleExponentBase_self :
    (β_ (tateSheaf Λ (invertibleExponentBase.{u} Λ))
      (tateSheaf Λ (invertibleExponentBase.{u} Λ))).hom = 𝟙 _ := by
  let F := (tateCover Λ)^*[ModuleCat.{u + 1} Λ]
  have : F.Faithful := faithful_upperStar_of_surjective Λ _ (surjective_tateCover Λ)
  have : F.Braided := { }
  apply F.map_injective
  rw [(F.braiding_obj_self_eq_id_iff _).1
    (braiding_self_eq_id_of_iso_tensorUnit (upperStarTateCoverTateSheafIso Λ)),
    CategoryTheory.Functor.map_id]

/-- **The self-braiding of the Tate sheaf `Λ_X(1)` is trivial**, for `X` on which the
characteristic of `Λ` is invertible: `Λ_X(1)` is the pullback of the Tate sheaf of
`Spec ℤ[1/n]`, whose self-braiding is trivial, and the pullback is compatible with the
braidings. -/
lemma braiding_tateSheaf_self [HasInvertibleExponent Λ X] :
    (β_ (tateSheaf Λ X) (tateSheaf Λ X)).hom = 𝟙 _ := by
  let g := toInvertibleExponentBase (Λ := Λ) X
  have hb := Adjunction.map_braiding_comp_δ (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
    (tateSheaf Λ (invertibleExponentBase.{u} Λ)) (tateSheaf Λ (invertibleExponentBase.{u} Λ))
  rw [braiding_tateSheaf_invertibleExponentBase_self, CategoryTheory.Functor.map_id,
    Category.id_comp] at hb
  refine braiding_self_eq_id_of_iso (upperStarTateSheafIso Λ X).symm ?_
  rw [← cancel_epi (Functor.OplaxMonoidal.δ (g)^*[ModuleCat.{u + 1} Λ] _ _), ← hb,
    Category.comp_id]


variable [HasInvertibleExponent Λ X]

/-- The products `Λ_S(1)^{⊗ a} ⊗ Λ_S(1)^{⊗ b} ≅ Λ_S(1)^{⊗ (a + b)}` of the tensor powers of the
Tate sheaf of `S = Spec ℤ[1/n]`, pulled back to `X`, are the additivity of the tensor powers of
the Tate sheaf of `X`, through the identifications `tateTwistSheafNatIso`. -/
theorem map_addIso_hom_comp_tateTwistSheafNatIso_hom (a b : ℕ) :
    (toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ].map
        ((tateSheafTensorInverse Λ).addIso a b (a + b : ℕ) (Nat.cast_add a b).symm).hom ≫
      (tateTwistSheafNatIso Λ X (a + b)).hom =
    δ _ _ _ ≫ ((tateTwistSheafNatIso Λ X a).hom ⊗ₘ (tateTwistSheafNatIso Λ X b).hom) ≫
      (tateSheafPowAddIso Λ X a b).hom := by
  let F := (toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]
  let e := tateSheafTensorInverse Λ
  let T := tateTwistSheafNatIso Λ X
  have h₀ : ∀ a : ℕ, F.map (e.addIso a 0 (a + 0 : ℕ) (Nat.cast_add a 0).symm).hom ≫
      (T (a + 0)).hom = δ F _ _ ≫ ((T a).hom ⊗ₘ (T 0).hom) ≫ (tateSheafPowAddIso Λ X a 0).hom := by
    intro a
    rw [e.addIso_zero_right, F.map_comp, eqToHom_map, eqToHom_refl, Category.comp_id,
      Functor.Monoidal.map_rightUnitor, Category.assoc, Category.assoc]
    congr 1
    change _ = (T a).hom ▷ _ ≫ _ ◁ (Functor.Monoidal.εIso F).inv ≫ (ρ_ _).hom
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
    rfl
  have h₁ : ∀ m : ℕ, F.map (e.addIso m 1 (m + 1 : ℕ) (Nat.cast_add m 1).symm).hom ≫
      (T (m + 1)).hom = δ F _ _ ≫ ((T m).hom ⊗ₘ (T 1).hom) ≫
        (tateSheafPowAddIso Λ X m 1).hom := by
    intro m
    induction m with
    | zero =>
      erw [e.addIso_zero_left]
      rw [F.map_comp, eqToHom_map, eqToHom_refl, Category.comp_id,
        Functor.Monoidal.map_leftUnitor, Category.assoc, Category.assoc]
      congr 1
      change _ = ((Functor.Monoidal.εIso F).inv ⊗ₘ (T 1).hom) ≫ (α_ _ _ _).inv ≫ (ρ_ _).hom ▷ _
      rw [MonoidalCategory.tensorHom_def, Category.assoc]
      erw [← leftUnitor_naturality]
      congr 2
      monoidal
    | succ m ih =>
      rw [e.addIso_succ m (m + 1 : ℕ) 1 (m + 1 : ℕ) (m + 1 + 1 : ℕ) (Nat.cast_succ m).symm
        (Nat.cast_add m 1).symm _ (Nat.cast_succ (m + 1)).symm, e.succIso_natCast_hom,
        e.succIso_natCast_inv, id_whiskerRight, Category.id_comp, Category.comp_id]
      exact F.map_comp_braiding_eq (e.addIso m 1 (m + 1 : ℕ) (Nat.cast_add m 1).symm).hom
        (upperStarTateSheafIso Λ X).hom (T m).hom (T 1).hom (T (m + 1)).hom
        (braiding_tateSheaf_self Λ X) ih
  induction b with
  | zero => exact h₀ a
  | succ b ih =>
    exact F.map_comp_eq_of_associator (e.addIso a b (a + b : ℕ) (Nat.cast_add a b).symm).hom
      (e.addIso b 1 (b + 1 : ℕ) (Nat.cast_add b 1).symm).hom
      (e.addIso (a + b : ℕ) 1 (a + b + 1 : ℕ) (Nat.cast_add (a + b) 1).symm).hom
      (e.addIso a (b + 1 : ℕ) (a + (b + 1) : ℕ) (Nat.cast_add a (b + 1)).symm).hom
      (e.addIso_assoc _ _ _ _ _ _ _ _ _ _) _ (T a).hom (T b).hom (T (a + b)).hom (T 1).hom
      (T (b + 1)).hom (T (a + b + 1)).hom ih (h₁ b) (h₁ (a + b))

end AlgebraicGeometry.Etale

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [NeZero (ringChar Λ)] (X : Scheme.{u})
  [HasInvertibleExponent Λ X]

/-- The tensor powers of the Tate sheaf are flat. -/
lemma flat_tateSheafPow (d : ℕ) : ObjectProperty.flat (tateSheafPow Λ X d) :=
  ObjectProperty.prop_of_iso _ (tateTwistSheafNatIso Λ X d) (flat_tateTwistSheaf Λ X d)

omit [NeZero (ringChar Λ)] [HasInvertibleExponent Λ X] in
/-- The tensor maps of the oplax monoidal derived pullback are the tensor comparisons
`leftDerivedUpperStarTensorComparison`. -/
lemma leftDerivedUpperStarOplaxMonoidal_δ {Y : Scheme.{u}} (g : X ⟶ Y)
    (K M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    letI := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ) g
    δ L((g)^*[ModuleCat.{u + 1} Λ]) K M =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g).app K).app M :=
  rfl

/-- On `S = Spec ℤ[1/n]`, the product `Λ_S(a) ⊗ᴸ Λ_S(b) ≅ Λ_S(a + b)`, `a, b ∈ ℕ`, of the integer
tensor powers of `Λ_S(1)[0]`, pulled back along `g : X ⟶ S`, is the additivity
`Λ_X(1)^{⊗ a} ⊗ Λ_X(1)^{⊗ b} ≅ Λ_X(1)^{⊗ (a + b)}` placed in degree zero, through the
identifications `Lg^* (Λ_S(1)[0]^{⊗ m}) ≅ (Λ_X(1)^{⊗ m})[0]` and the tensor maps. -/
lemma leftDerivedUpperStar_map_singleFunctor_addIso_hom_comp (d e : ℕ) :
    letI := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ)
      (toInvertibleExponentBase (Λ := Λ) X)
    L((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]).map
        ((tateSheafTensorInverse Λ).singleFunctor.addIso d e (d + e) rfl).hom ≫
      L((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]).map
        ((tateSheafTensorInverse Λ).zpowSingleFunctorIso (d + e : ℕ)).hom ≫
      (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ)
        (toInvertibleExponentBase (Λ := Λ) X)).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map (tateTwistSheafNatIso Λ X (d + e)).hom =
    δ _ _ _ ≫ ((L((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]).map
        ((tateSheafTensorInverse Λ).zpowSingleFunctorIso d).hom ≫
      (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ)
        (toInvertibleExponentBase (Λ := Λ) X)).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map (tateTwistSheafNatIso Λ X d).hom) ⊗ₘ
      (L((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]).map
        ((tateSheafTensorInverse Λ).zpowSingleFunctorIso e).hom ≫
      (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ)
        (toInvertibleExponentBase (Λ := Λ) X)).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map (tateTwistSheafNatIso Λ X e).hom)) ≫
      (singleFunctorObjTensorIso _ _ (flat_tateSheafPow Λ X d)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (tateSheafPowAddIso Λ X d e).hom := by
  let := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ)
    (toInvertibleExponentBase (Λ := Λ) X)
  have hpb := singleFunctorObjTensorIso_pullback (toInvertibleExponentBase (Λ := Λ) X)
    ((tateSheafTensorInverse Λ).zpow d) ((tateSheafTensorInverse Λ).zpow e)
    ((tateSheafTensorInverse Λ).flat_zpow d)
  rw [← leftDerivedUpperStarOplaxMonoidal_δ] at hpb
  fo_apply Functor.map_comp_map_comp_app_comp_map_eq using _, _, _, _, _, _, _, _, _, _, _,
    ((tateSheafTensorInverse Λ).addIso_hom_comp_zpowSingleFunctorIso_hom d e (d + e : ℕ) rfl),
    _, _, _, _, (map_addIso_hom_comp_tateTwistSheafNatIso_hom Λ X d e), _, hpb, _,
    (singleFunctorObjTensorIso_hom_naturality (tateTwistSheafNatIso Λ X d).hom
      (tateTwistSheafNatIso Λ X e).hom
      (Functor.PreservesFlat.flat_obj ((tateSheafTensorInverse Λ).flat_zpow d))
      (flat_tateSheafPow Λ X d))

/-- `twistObjectAddIso_hom_comp_tateObjectNatIsoSingleFunctor_hom` for a copy of the pulled back
family of the Tate twists along an arbitrary equality `F = Lg^* Λ_S(-)`. -/
lemma copy_addIso_hom_comp_tateTwistSheafNatIso_hom (d e : ℕ)
    (F : ℤ → DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (hF : F = (pullbackIntTensorFamily (ModuleCat.{u + 1} Λ) (tateIntTensorFamily Λ)
        (toInvertibleExponentBase (Λ := Λ) X)).obj) :
    (((pullbackIntTensorFamily (ModuleCat.{u + 1} Λ) (tateIntTensorFamily Λ)
        (toInvertibleExponentBase (Λ := Λ) X)).copy F hF).addIso d e).hom ≫
      eqToHom (congrArg F (Nat.cast_add d e).symm) ≫
      ((eqToHom (congrFun hF ((d + e : ℕ) : ℤ)) ≫
        L((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]).map
          ((tateSheafTensorInverse Λ).zpowSingleFunctorIso (d + e : ℕ)).hom ≫
        (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ)
          (toInvertibleExponentBase (Λ := Λ) X)).hom.app _) ≫
      (DerivedCategory.singleFunctor _ 0).map (tateTwistSheafNatIso Λ X (d + e)).hom) =
    (((eqToHom (congrFun hF d) ≫
        L((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]).map
          ((tateSheafTensorInverse Λ).zpowSingleFunctorIso d).hom ≫
        (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ)
          (toInvertibleExponentBase (Λ := Λ) X)).hom.app _) ≫
      (DerivedCategory.singleFunctor _ 0).map (tateTwistSheafNatIso Λ X d).hom) ⊗ₘ
      ((eqToHom (congrFun hF e) ≫
        L((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]).map
          ((tateSheafTensorInverse Λ).zpowSingleFunctorIso e).hom ≫
        (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ)
          (toInvertibleExponentBase (Λ := Λ) X)).hom.app _) ≫
      (DerivedCategory.singleFunctor _ 0).map (tateTwistSheafNatIso Λ X e).hom)) ≫
      (singleFunctorObjTensorIso _ _ (flat_tateSheafPow Λ X d)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (tateSheafPowAddIso Λ X d e).hom := by
  subst hF
  simp only [IntTensorFamily.copy_addIso, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Category.assoc]
  let := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ)
    (toInvertibleExponentBase (Λ := Λ) X)
  have := isIso_leftDerivedUpperStarOplaxMonoidal_δ (ModuleCat.{u + 1} Λ)
    (toInvertibleExponentBase (Λ := Λ) X)
  have hP : ((pullbackIntTensorFamily (ModuleCat.{u + 1} Λ) (tateIntTensorFamily Λ)
      (toInvertibleExponentBase (Λ := Λ) X)).addIso d e).hom =
      inv (δ L((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]) _ _) ≫
        L((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]).map
          ((tateSheafTensorInverse Λ).singleFunctor.addIso d e (d + e) rfl).hom := rfl
  rw [hP, Category.assoc, IsIso.inv_comp_eq]
  exact leftDerivedUpperStar_map_singleFunctor_addIso_hom_comp Λ X d e

/-- **The additivity of the étale Tate twists of nonnegative weight.** Through the
identifications `Λ_X(d) ≅ (Λ_X(1)^{⊗ d})[0]` (`tateObjectNatIsoSingleFunctor`) and the comparison
`F[0] ⊗ᴸ G[0] ≅ (F ⊗ G)[0]` for the flat sheaf `F = Λ_X(1)^{⊗ d}` (`singleFunctorObjTensorIso`),
the additivity `Λ_X(d) ⊗ᴸ Λ_X(e) ≅ Λ_X(d + e)` of the Tate twist datum
(`HasTateTwist.twistObjectAddIso`) is the additivity of the tensor powers of the Tate sheaf
(`tateSheafPowAddIso`) placed in degree zero. -/
theorem twistObjectAddIso_hom_comp_tateObjectNatIsoSingleFunctor_hom (d e : ℕ) :
    (HasTateTwist.twistObjectAddIso (Λ := Λ) X d e).hom ≫
      eqToHom (congrArg (tateObject Λ X) (Nat.cast_add d e).symm) ≫
      (tateObjectNatIsoSingleFunctor Λ X (d + e)).hom =
    ((tateObjectNatIsoSingleFunctor Λ X d).hom ⊗ₘ (tateObjectNatIsoSingleFunctor Λ X e).hom) ≫
      (singleFunctorObjTensorIso _ _ (flat_tateSheafPow Λ X d)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (tateSheafPowAddIso Λ X d e).hom := by
  dsimp only [tateObjectNatIsoSingleFunctor, tateTwistObjectIsoSingleFunctor, Iso.trans_hom,
    eqToIso.hom, Functor.mapIso_hom, Iso.app_hom]
  refine (?_ : _ = _).mp (copy_addIso_hom_comp_tateTwistSheafNatIso_hom Λ X d e
    (tateTwistObject Λ X) (tateTwistObject_eq Λ X))
  heq_congr

end AlgebraicGeometry.Etale
