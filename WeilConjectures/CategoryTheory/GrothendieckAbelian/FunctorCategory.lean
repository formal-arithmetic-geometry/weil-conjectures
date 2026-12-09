/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Diagrams in a Grothendieck abelian category

If `A` is a Grothendieck abelian category, so is the category of functors `K ⥤ A` from a small
category `K`: filtered colimits are exact since they are computed pointwise, and the images of a
separator of `A` under the left adjoints of the evaluation functors form a separating family.
In particular inverse systems `ℕᵒᵖ ⥤ A` form a Grothendieck abelian category.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.IsGrothendieckAbelian

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- Functors from a small category to a Grothendieck abelian category form a Grothendieck abelian
category. -/
instance functorCategory (K : Type w) [SmallCategory K] : IsGrothendieckAbelian.{w} (K ⥤ A) := by
  let G := separator A
  have hG := isSeparator_separator A
  have hS : ObjectProperty.IsSeparating
      (.ofObj fun j : K ↦ (evaluationLeftAdjoint A j).obj G) := by
    intro F F' f g hfg
    apply NatTrans.ext
    funext j
    apply hG.def
    intro a
    let adj := evaluationAdjunctionRight A j
    apply (adj.homEquiv G F').symm.injective
    have h := hfg _ (ObjectProperty.ofObj_apply _ j) ((adj.homEquiv G F).symm a)
    exact (adj.homEquiv_naturality_right_symm a f).trans
      (h.trans (adj.homEquiv_naturality_right_symm a g).symm)
  let : HasSeparator (K ⥤ A) := ⟨_, hS.isSeparator_coproduct⟩
  let : HasFilteredColimitsOfSize.{w, w} (K ⥤ A) := ⟨fun _ _ _ ↦ inferInstance⟩
  let : AB5OfSize.{w, w} (K ⥤ A) := ⟨fun _ _ _ ↦ inferInstance⟩
  exact {}

/-- Inverse systems in a Grothendieck abelian category form a Grothendieck abelian category. -/
instance natOpFunctor : IsGrothendieckAbelian.{w} (ℕᵒᵖ ⥤ A) :=
  IsGrothendieckAbelian.of_equivalence
    (Equivalence.congrLeft (AsSmall.equiv : ℕᵒᵖ ≌ AsSmall.{w} ℕᵒᵖ).symm)

end CategoryTheory.IsGrothendieckAbelian
