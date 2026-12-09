/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ClosedImmersion
public import WeilConjectures.SixFunctors.Etale.Derived.Triangulated

/-!
# Functoriality of the external product

For morphisms `f : X ⟶ B` and `g : Y ⟶ B`, the external product `K ⊠ L = Lp^* K ⊗ᴸ Lq^* L` on
`X ×_B Y` is a bifunctor (`AlgebraicGeometry.Etale.externalProductMap`): it preserves identities
and composition, its two variables commute, it is additive in each variable, and `- ⊠ L` maps
distinguished triangles to distinguished triangles
(`AlgebraicGeometry.Etale.exists_distTriang_externalProductMap`).
-/

@[expose] public section

universe u' u

open CategoryTheory Limits MonoidalCategory Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

variable {A : Type u'} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]

namespace Etale

variable {B X Y : Scheme.{u}} (f : X ⟶ B) (g : Y ⟶ B)
  {K K' K'' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)}
  {L L' L'' : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A)}

/-- The external product of a morphism with an identity in the second variable. -/
lemma externalProductMap_id_right (a : K ⟶ K') :
    externalProductMap A f g a (𝟙 L) =
      ((derivedTensor A (pullback f g)).map ((L((pullback.fst f g)^*[A])).map a)).app _ := by
  rw [externalProductMap, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The external product of an identity with a morphism in the second variable. -/
lemma externalProductMap_id_left (b : L ⟶ L') :
    externalProductMap A f g (𝟙 K) b =
      ((derivedTensor A (pullback f g)).obj _).map ((L((pullback.snd f g)^*[A])).map b) := by
  rw [externalProductMap, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    NatTrans.id_app]
  exact Category.id_comp _

@[simp]
lemma externalProductMap_id : externalProductMap A f g (𝟙 K) (𝟙 L) = 𝟙 _ := by
  rw [externalProductMap_id_left, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- The two variables of the external product commute. -/
lemma externalProductMap_exchange (a : K ⟶ K') (b : L ⟶ L') :
    externalProductMap A f g a (𝟙 L) ≫ externalProductMap A f g (𝟙 K') b =
      externalProductMap A f g (𝟙 K) b ≫ externalProductMap A f g a (𝟙 L') := by
  rw [externalProductMap_id_right, externalProductMap_id_left, externalProductMap_id_left,
    externalProductMap_id_right]
  exact (((derivedTensor A (pullback f g)).map ((L((pullback.fst f g)^*[A])).map a)).naturality
    ((L((pullback.snd f g)^*[A])).map b)).symm

/-- The external product preserves composition in both variables. -/
lemma externalProductMap_comp (a : K ⟶ K') (a' : K' ⟶ K'') (b : L ⟶ L') (b' : L' ⟶ L'') :
    externalProductMap A f g (a ≫ a') (b ≫ b') =
      externalProductMap A f g a b ≫ externalProductMap A f g a' b' := by
  have := ((derivedTensor A (pullback f g)).map ((L((pullback.fst f g)^*[A])).map a')).naturality
    ((L((pullback.snd f g)^*[A])).map b)
  dsimp only [externalProductMap, externalProduct] at this ⊢
  simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% this]

/-- The external product with the zero morphism in the second variable vanishes. -/
@[simp]
lemma externalProductMap_zero_right (a : K ⟶ K') :
    externalProductMap A f g a (0 : L ⟶ L') = 0 := by
  dsimp only [externalProductMap, externalProduct]
  rw [CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_zero]
  exact comp_zero

/-- The external product with the zero morphism in the first variable vanishes. -/
@[simp]
lemma externalProductMap_zero_left (b : L ⟶ L') :
    externalProductMap A f g (0 : K ⟶ K') b = 0 := by
  dsimp only [externalProductMap]
  rw [CategoryTheory.Functor.map_zero]
  change ((derivedTensor A (pullback f g)).flip.obj _).map 0 ≫ _ = 0
  rw [CategoryTheory.Functor.map_zero]
  exact zero_comp

/-- The external product is additive in the first variable. -/
lemma externalProductMap_add_left (a a' : K ⟶ K') (b : L ⟶ L') :
    externalProductMap A f g (a + a') b =
      externalProductMap A f g a b + externalProductMap A f g a' b := by
  dsimp only [externalProductMap]
  rw [CategoryTheory.Functor.map_add]
  change ((derivedTensor A (pullback f g)).flip.obj _).map (_ + _) ≫ _ =
    ((derivedTensor A (pullback f g)).flip.obj _).map _ ≫ _ +
      ((derivedTensor A (pullback f g)).flip.obj _).map _ ≫ _
  rw [CategoryTheory.Functor.map_add, Preadditive.add_comp]

/-- The external product is additive in the second variable. -/
lemma externalProductMap_add_right (a : K ⟶ K') (b b' : L ⟶ L') :
    externalProductMap A f g a (b + b') =
      externalProductMap A f g a b + externalProductMap A f g a b' := by
  dsimp only [externalProductMap]
  rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_add, Preadditive.comp_add]

/-- The external product with a fixed second factor maps a distinguished triangle to a
distinguished triangle. -/
lemma exists_distTriang_externalProductMap {a : K' ⟶ K} {b : K ⟶ K''}
    {δ : K'' ⟶ K'⟦(1 : ℤ)⟧} (hT : Triangle.mk a b δ ∈ distTriang _) (N : _root_.DerivedCategory
      (Sheaf Y.smallEtaleTopology A)) :
    ∃ δ', Triangle.mk (externalProductMap A f g a (𝟙 N)) (externalProductMap A f g b (𝟙 N)) δ' ∈
      distTriang _ := by
  have := (L((pullback.fst f g)^*[A]) ⋙ (derivedTensor A (pullback f g)).flip.obj
    ((L((pullback.snd f g)^*[A])).obj N)).map_distinguished _ hT
  simp only [Functor.mapTriangle_obj, Triangle.mk_mor₁, Triangle.mk_mor₂, Triangle.mk_mor₃,
    Functor.comp_map, Functor.flip_obj_map] at this
  rw [externalProductMap_id_right, externalProductMap_id_right]
  exact ⟨_, this⟩

end Etale

end AlgebraicGeometry
