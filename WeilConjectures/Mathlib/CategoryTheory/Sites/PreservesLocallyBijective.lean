/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Local bijectivity detected on a cover-dense subcategory

If `G : C ⥤ D` is cover-dense for a Grothendieck topology `K` on `D`, a morphism of presheaves
on `D` which is injective (resp. surjective) on all objects `G.obj X` is locally injective
(resp. locally surjective) for `K`.
-/

@[expose] public section

namespace CategoryTheory

open Opposite

namespace Functor.IsCoverDense

variable {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
  (K : GrothendieckTopology D) [G.IsCoverDense K]
  {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]

/-- A morphism of presheaves which is injective on the objects in the image of a cover-dense
functor is locally injective. -/
lemma isLocallyInjective_of_injective {P Q : Dᵒᵖ ⥤ A} (φ : P ⟶ Q)
    (h : ∀ X : C, Function.Injective (φ.app (op (G.obj X)))) :
    Presheaf.IsLocallyInjective K φ where
  equalizerSieve_mem {U} x y hxy := by
    refine K.superset_covering ?_ (G.is_cover_of_isCoverDense K U.unop)
    rintro V f ⟨s⟩
    rw [← s.fac]
    simp only [Presheaf.equalizerSieve_apply, op_comp, Functor.map_comp,
      ConcreteCategory.comp_apply]
    refine congrArg _ (h s.obj ?_)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]

/-- A morphism of presheaves which is surjective on the objects in the image of a cover-dense
functor is locally surjective. -/
lemma isLocallySurjective_of_surjective {P Q : Dᵒᵖ ⥤ A} (φ : P ⟶ Q)
    (h : ∀ X : C, Function.Surjective (φ.app (op (G.obj X)))) :
    Presheaf.IsLocallySurjective K φ where
  imageSieve_mem {U} s := by
    refine K.superset_covering ?_ (G.is_cover_of_isCoverDense K U)
    rintro V f ⟨c⟩
    obtain ⟨t, ht⟩ := h c.obj (Q.map c.map.op s)
    refine ⟨P.map c.lift.op t, ?_⟩
    rw [NatTrans.naturality_apply, ht, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, c.fac]

end Functor.IsCoverDense

end CategoryTheory
