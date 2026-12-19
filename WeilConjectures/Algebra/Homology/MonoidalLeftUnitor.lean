/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.Monoidal

/-!
# The left unitor of homological complexes on summands

On the summand of degree `(0, i)` of the tensor product `𝟙 ⊗ K`, the left unitor of homological
complexes is the left unitor of `K.X i`, after the identification of the degree zero term of the
unit complex with `𝟙`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
  [(curriedTensor C).Additive] [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]

/-- On the summand of degree `(0, i)`, the left unitor of `K` is the left unitor of `K.X i`. -/
@[reassoc]
lemma ιTensorObj_leftUnitor_hom_f (K : HomologicalComplex C c) (i : I) :
    ιTensorObj (tensorUnit C c) K 0 i i (zero_add i) ≫ (leftUnitor K).hom.f i =
      ((singleObjXSelf c 0 (𝟙_ C)).hom ▷ K.X i) ≫ (λ_ (K.X i)).hom := by
  rw [← cancel_epi ((singleObjXSelf c 0 (𝟙_ C)).inv ▷ K.X i), ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, ← cancel_epi (λ_ (K.X i)).inv,
    Iso.inv_hom_id, ← Category.assoc, ← Category.assoc, Category.assoc _ _ (ιTensorObj _ _ _ _ _ _),
    ← leftUnitor'_inv]
  exact congr_fun (leftUnitor' K).inv_hom_id i

end HomologicalComplex
