/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SquareCompatibleMate

/-!
# Transporting mate squares along isomorphisms of adjoints

Let `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂` be adjunctions with isomorphisms `iL : L₁ ≅ L₂` and
`iR : R₁ ≅ R₂` compatible with the units (for instance `iR` the conjugate of `iL⁻¹`), and similarly
on a second level. If the commutation square `σ₂` of the right adjoints `R₂`, `R₂'` is the mate of
a commutation square `ρ₂` of the left adjoints `L₂`, `L₂'`, then for any commutation square `χ` of
`L₁`, `L₁'` carried to `ρ₂` by `iL`, `iL'`, the mate of `χ` is `σ₂` transported along `iR`, `iR'`
(`CategoryTheory.Adjunction.IsMateSquare.transport`).
-/

@[expose] public section

namespace CategoryTheory

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {T₁ : A ⥤ A'} {T₂ : B ⥤ B'} {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A} {L₁' L₂' : A' ⥤ B'}
  {R₁' R₂' : B' ⥤ A'}

/-- The units of adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂` differ by isomorphisms `iL : L₁ ≅ L₂` and
`iR : R₁ ≅ R₂` compatible with them. -/
lemma Adjunction.unit_eq_of_iso {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D}
    {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (iL : L₁ ≅ L₂) (iR : R₁ ≅ R₂)
    (hR : ∀ c, adj₁.unit.app c ≫ iR.hom.app (L₁.obj c) = adj₂.unit.app c ≫ R₂.map (iL.inv.app c)) :
    adj₁.unit = adj₂.unit ≫ Functor.whiskerRight iL.inv R₂ ≫ Functor.whiskerLeft L₁ iR.inv := by
  ext c
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [← reassoc_of% (hR c), Iso.hom_inv_id_app, Category.comp_id]

/-- **Transport of mate squares**: let `iL : L₁ ≅ L₂`, `iR : R₁ ≅ R₂` be compatible with the
units of `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂`, and similarly `iL'`, `iR'`. If `σ₂` is the mate of
`ρ₂` and `χ` is carried to `ρ₂` by `iL`, `iL'`, then the mate of `χ` is
`iR ▷ T₁ ≪≫ σ₂ ≪≫ T₂ ◁ iR'⁻¹`. -/
lemma Adjunction.IsMateSquare.transport (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₁' : L₁' ⊣ R₁')
    (adj₂' : L₂' ⊣ R₂') (iL : L₁ ≅ L₂) (iR : R₁ ≅ R₂) (iL' : L₁' ≅ L₂') (iR' : R₁' ≅ R₂')
    (hR : ∀ c, adj₁.unit.app c ≫ iR.hom.app (L₁.obj c) = adj₂.unit.app c ≫ R₂.map (iL.inv.app c))
    (hR' : ∀ c, adj₁'.unit.app c ≫ iR'.hom.app (L₁'.obj c) =
      adj₂'.unit.app c ≫ R₂'.map (iL'.inv.app c))
    {ρ₂ : L₂ ⋙ T₂ ≅ T₁ ⋙ L₂'} {σ₂ : R₂ ⋙ T₁ ≅ T₂ ⋙ R₂'} (h₂ : adj₂.IsMateSquare adj₂' ρ₂ σ₂)
    (χ : L₁ ⋙ T₂ ≅ T₁ ⋙ L₁') (hχ : NatTrans.SquareCompatible χ ρ₂ iL.hom iL'.hom) :
    adj₁.IsMateSquare adj₁' χ
      (Functor.isoWhiskerRight iR T₁ ≪≫ σ₂ ≪≫ Functor.isoWhiskerLeft T₂ iR'.symm) := by
  have hσ : NatTrans.SquareCompatible σ₂
      (Functor.isoWhiskerRight iR T₁ ≪≫ σ₂ ≪≫ Functor.isoWhiskerLeft T₂ iR'.symm)
      iR.inv iR'.inv := by
    intro K
    simp
  refine Adjunction.IsMateSquare.of_unit ?_
  refine NatTrans.SquareCompatible.of_eq_natTrans
    (((NatTrans.SquareCompatible.unit h₂).comp
      (NatTrans.SquareCompatible.whiskerRight σ₂ hχ.inv)).comp
      (NatTrans.SquareCompatible.whiskerLeft χ hσ)) ?_ ?_
  · rw [Adjunction.unit_eq_of_iso adj₁ adj₂ iL iR hR, Category.assoc]
  · rw [Adjunction.unit_eq_of_iso adj₁' adj₂' iL' iR' hR', Category.assoc]

end CategoryTheory
