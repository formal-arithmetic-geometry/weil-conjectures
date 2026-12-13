/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates and conjugates through equivalences

Let `E : C ≌ D` and `E' : C' ≌ D'` be equivalences and `L₁ ⊣ R₁`, `L₂ ⊣ R₂` adjunctions, with
`L₁ : C ⥤ C'` and `L₂ : D ⥤ D'`. A commutation `E ⋙ L₂ ≅ L₁ ⋙ E'` of the left adjoints is often
constructed as the conjugate, along the composite adjunctions `L₁ ⋙ E' ⊣ E'⁻¹ ⋙ R₁` and
`E ⋙ L₂ ⊣ R₂ ⋙ E⁻¹`, of a commutation `i : R₁ ⋙ E ≅ E' ⋙ R₂` of the right adjoints transported
along the equivalences. This file shows that it is then the mate of `i`, for both ways of
transporting `i`:

* `CategoryTheory.mateEquiv_conjugateIsoEquiv_symm_isoCompInverse`;
* `CategoryTheory.mateEquiv_conjugateIsoEquiv_symm_inverseCompIso`.
-/

@[expose] public section

namespace CategoryTheory

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  {L₁ : C ⥤ C'} {R₁ : C' ⥤ C} {L₂ : D ⥤ D'} {R₂ : D' ⥤ D}

/-- Let `E : C ≌ D` and `E' : C' ≌ D'` be equivalences and `L₁ ⊣ R₁`, `L₂ ⊣ R₂` adjunctions. The
commutation `E ⋙ L₂ ≅ L₁ ⋙ E'` conjugate, along the composite adjunctions, to an isomorphism
`R₁ ⋙ E ≅ E' ⋙ R₂` transported to `E'⁻¹ ⋙ R₁ ≅ R₂ ⋙ E⁻¹` is the mate of this isomorphism. -/
lemma mateEquiv_conjugateIsoEquiv_symm_isoCompInverse (E : C ≌ D) (E' : C' ≌ D')
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (i : R₁ ⋙ E.functor ≅ E'.functor ⋙ R₂) :
    mateEquiv adj₁ adj₂ ((conjugateIsoEquiv (adj₁.comp E'.toAdjunction)
      (E.toAdjunction.comp adj₂)).symm (Iso.isoCompInverse (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft E'.inverse i ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight E'.counitIso _ ≪≫ Functor.leftUnitor _))).hom = i.hom := by
  apply (mateEquiv E'.toAdjunction E.toAdjunction).injective
  rw [iterated_mateEquiv_conjugateEquiv]
  erw [Equiv.apply_symm_apply]
  ext K
  simp [mateEquiv_apply, Iso.isoCompInverse]

/-- The commutation `E ⋙ L₂ ≅ L₁ ⋙ E'` conjugate, along the composite adjunctions, to an
isomorphism `i : R₁ ⋙ E ≅ E' ⋙ R₂` transported to `R₁ ≅ E' ⋙ R₂ ⋙ E⁻¹` is the mate of `i`. -/
lemma mateEquiv_conjugateIsoEquiv_symm_inverseCompIso (E : C ≌ D) (E' : C' ≌ D')
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (i : R₁ ⋙ E.functor ≅ E'.functor ⋙ R₂) :
    mateEquiv adj₁ adj₂ ((conjugateIsoEquiv (adj₁.comp E'.toAdjunction)
      (E.toAdjunction.comp adj₂)).symm (Iso.inverseCompIso (Iso.isoCompInverse i ≪≫
        Functor.associator _ _ _))).hom = i.hom := by
  apply (mateEquiv E'.toAdjunction E.toAdjunction).injective
  rw [iterated_mateEquiv_conjugateEquiv]
  erw [Equiv.apply_symm_apply]
  ext K
  simp [mateEquiv_apply, Iso.isoCompInverse, Iso.inverseCompIso]

end CategoryTheory
