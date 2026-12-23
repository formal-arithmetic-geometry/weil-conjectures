/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Homology.BifunctorSingleComparison
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Summands of `mapBifunctor` with a single complex, and the complexes `c[0]⟦n⟧`

On the summand of degree `(0, m)` (resp. `(m, 0)`), the identification
`CochainComplex.mapBifunctorSingle₁Iso` (resp. `CochainComplex.mapBifunctorSingle₂Iso`) of
`mapBifunctor` with a single complex `c[0]` is induced by the identification of the degree zero
term of `c[0]` with `c`. We also introduce the complex `c[0]⟦n⟧`, whose term of degree `-n` is `c`.

## Main definitions

* `CochainComplex.singleShift`: the complex `c[0]⟦n⟧`.
* `CochainComplex.singleShiftXIso`: its term of degree `-n` is `c`.

## Main statements

* `CochainComplex.ι_mapBifunctorSingle₁Iso_hom_f`, `CochainComplex.ι_mapBifunctorSingle₂Iso_hom_f`
-/

@[expose] public section

open CategoryTheory Limits

namespace CochainComplex

section

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D] [HasZeroObject D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
  [∀ X₁ : C₁, (F.obj X₁).PreservesZeroMorphisms]

/-- On the summand `X[0]^0 ⊗ K^p`, the identification `X[0] ⊗ K ≅ X ⊗ K` is induced by
`X[0]^0 ≅ X`. -/
@[reassoc]
theorem ι_mapBifunctorSingle₁Iso_hom_f [HasZeroObject C₁] (X₁ : C₁) (K₂ : CochainComplex C₂ ℤ)
    (p : ℤ) (h : 0 + p = p) :
    HomologicalComplex.ιMapBifunctor ((HomologicalComplex.single C₁ (.up ℤ) 0).obj X₁) K₂ F
        (.up ℤ) 0 p p h ≫ (mapBifunctorSingle₁Iso F X₁ K₂).hom.f p =
      (F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X₁).hom).app (K₂.X p) := by
  rw [← cancel_epi ((F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X₁).inv).app (K₂.X p)),
    ← NatTrans.comp_app, ← F.map_comp, Iso.inv_hom_id, F.map_id, NatTrans.id_app]
  refine Eq.trans ?_ (congrArg (fun φ ↦ φ.f p) (mapBifunctorSingle₁Iso F X₁ K₂).inv_hom_id)
  rw [HomologicalComplex.comp_f, mapBifunctorSingle₁Iso_inv_f, Category.assoc]

/-- On the summand `K^p ⊗ X[0]^0`, the identification `K ⊗ X[0] ≅ K ⊗ X` is induced by
`X[0]^0 ≅ X`. -/
@[reassoc]
theorem ι_mapBifunctorSingle₂Iso_hom_f [HasZeroObject C₂] (X₂ : C₂) (K₁ : CochainComplex C₁ ℤ)
    (p : ℤ) (h : p + 0 = p) :
    HomologicalComplex.ιMapBifunctor K₁ ((HomologicalComplex.single C₂ (.up ℤ) 0).obj X₂) F
        (.up ℤ) p 0 p h ≫ (mapBifunctorSingle₂Iso F X₂ K₁).hom.f p =
      (F.obj (K₁.X p)).map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X₂).hom := by
  have hi := mapBifunctorSingle₂Iso_inv_f F X₂ K₁ p
  rw [← cancel_epi ((F.obj (K₁.X p)).map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X₂).inv),
    ← Category.assoc, ← hi, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]
  rfl

end

section

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]

/-- The complex `c[0]⟦n⟧`, the object `c` placed in degree `-n`. -/
noncomputable def singleShift (c : C) (n : ℤ) : CochainComplex C ℤ :=
  ((HomologicalComplex.single C (.up ℤ) 0).obj c)⟦n⟧

/-- The term of degree `-n` of `c[0]⟦n⟧` is `c`. -/
noncomputable def singleShiftXIso (c : C) (n : ℤ) : (singleShift c n).X (-n) ≅ c :=
  shiftFunctorObjXIso _ n (-n) 0 (neg_add_cancel n).symm ≪≫
    HomologicalComplex.singleObjXSelf (.up ℤ) 0 c

end

end CochainComplex
