/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Exchange maps inverse to mates, along invertible units

If the units of two adjunctions are invertible, a left inverse of the mate of a square of right
adjoints restricts, along the inverse units, to the inverse of that square
(`map_app_comp_inv_unit_app_of_mateEquiv_symm_comp`).
-/

@[expose] public section

namespace CategoryTheory

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]

/-- Let `S : R₁ ⋙ G ≅ H ⋙ R₂` be a square of right adjoints and `ex` a left inverse of its mate.
If both units are invertible, `R₂ ex` followed by the inverse unit is the inverse of `S` followed
by the inverse unit. -/
theorem map_app_comp_inv_unit_app_of_mateEquiv_symm_comp {G : A ⥤ C} {H : B ⥤ D}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (S : R₁ ⋙ G ≅ H ⋙ R₂) (ex : L₁ ⋙ H ⟶ G ⋙ L₂)
    (hex : (mateEquiv adj₁ adj₂).symm S.hom ≫ ex = 𝟙 _) [IsIso adj₁.unit] [IsIso adj₂.unit]
    (K : A) :
    R₂.map (ex.app K) ≫ inv (adj₂.unit.app (G.obj K)) =
      S.inv.app (L₁.obj K) ≫ G.map (inv (adj₁.unit.app K)) := by
  have hu := unit_mateEquiv_symm adj₁ adj₂ S.hom K
  have hm : ((mateEquiv adj₁ adj₂).symm S.hom).app K ≫ ex.app K = 𝟙 _ := by
    simpa using NatTrans.congr_app hex K
  have hu' : adj₂.unit.app (G.obj K) =
      G.map (adj₁.unit.app K) ≫ S.hom.app (L₁.obj K) ≫ R₂.map (ex.app K) := by
    simp only [Functor.id_obj, Functor.comp_obj] at hu hm
    rw [← Category.assoc, hu, Category.assoc, ← Functor.map_comp, hm,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [IsIso.comp_inv_eq, hu']
  simp only [Functor.comp_obj, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Unit-mates commute with a cube of comparisons. Let `T` be functors relating two pairs of
adjunctions `JE ⊣ RE`, `JE' ⊣ RE'` and `JF ⊣ RF`, `JF' ⊣ RF'`, commuting with the horizontal
functors (`σg`, `σgu`) and the right adjoints (`σj`, `σj'`). If the squares `SE`, `SF` of right
adjoints are compatible with these comparisons, then so are their unit-mates, the comparisons
of the left adjoints being the unit-mates of `σj` and `σj'`. -/
theorem mateEquiv_symm_cube
    {AU AU' AZ AZ' BU BU' BZ BZ' : Type*} [Category AU] [Category AU'] [Category AZ]
    [Category AZ'] [Category BU] [Category BU'] [Category BZ] [Category BZ']
    {JE : AU ⥤ AZ} {RE : AZ ⥤ AU} (adjE : JE ⊣ RE)
    {JE' : AU' ⥤ AZ'} {RE' : AZ' ⥤ AU'} (adjE' : JE' ⊣ RE')
    {JF : BU ⥤ BZ} {RF : BZ ⥤ BU} (adjF : JF ⊣ RF)
    {JF' : BU' ⥤ BZ'} {RF' : BZ' ⥤ BU'} (adjF' : JF' ⊣ RF')
    {GE : AZ ⥤ AZ'} {GuE : AU ⥤ AU'} {GF : BZ ⥤ BZ'} {GuF : BU ⥤ BU'}
    {TU : AU ⥤ BU} {TU' : AU' ⥤ BU'} {TZ : AZ ⥤ BZ} {TZ' : AZ' ⥤ BZ'}
    (σg : TZ ⋙ GF ≅ GE ⋙ TZ') (σgu : TU ⋙ GuF ≅ GuE ⋙ TU')
    (σj : TZ ⋙ RF ≅ RE ⋙ TU) (σj' : TZ' ⋙ RF' ≅ RE' ⋙ TU')
    (SE : RE ⋙ GuE ⟶ GE ⋙ RE') (SF : RF ⋙ GuF ⟶ GF ⋙ RF')
    (hC : ∀ M, σgu.hom.app (RE.obj M) ≫ TU'.map (SE.app M) ≫ σj'.inv.app (GE.obj M) =
      GuF.map (σj.inv.app M) ≫ SF.app (TZ.obj M) ≫ RF'.map (σg.hom.app M))
    (K : AU) :
    JF'.map (σgu.hom.app K) ≫ ((mateEquiv adjE' adjF').symm σj'.inv).app (GuE.obj K) ≫
        TZ'.map (((mateEquiv adjE adjE').symm SE).app K) =
      ((mateEquiv adjF adjF').symm SF).app (TU.obj K) ≫
        GF.map (((mateEquiv adjE adjF).symm σj.inv).app K) ≫ σg.hom.app (JE.obj K) := by
  apply (adjF'.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  have h1 := adjF'.unit.naturality (σgu.hom.app K)
  have h2 := unit_mateEquiv_symm adjE' adjF' σj'.inv (GuE.obj K)
  have h3 := σj'.inv.naturality (((mateEquiv adjE adjE').symm SE).app K)
  have h4 := unit_mateEquiv_symm adjE adjE' SE K
  have h5 := σgu.hom.naturality (adjE.unit.app K)
  have h6 := unit_mateEquiv_symm adjF adjF' SF (TU.obj K)
  have h7 := SF.naturality (((mateEquiv adjE adjF).symm σj.inv).app K)
  have h8 := unit_mateEquiv_symm adjE adjF σj.inv K
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h1 h3 h5 h7
  dsimp only [Functor.id_obj] at h2 h4 h6 h8
  dsimp only [Functor.comp_obj]
  rw [← reassoc_of% h1, ← reassoc_of% h2, ← h3, ← TU'.map_comp_assoc, ← h4,
    TU'.map_comp, Category.assoc, ← reassoc_of% h5, hC, ← reassoc_of% h6, ← reassoc_of% h7,
    ← GuF.map_comp_assoc, h8, GuF.map_comp]
  simp only [Category.assoc]

/-- Naturality of the mates correspondence in the two outer functors: a morphism of
2-squares induces a morphism of their mates. -/
theorem mateEquiv_app_naturality {C D E F : Type*} [Category C] [Category D] [Category E]
    [Category F] {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {G G' : C ⥤ E} {H H' : D ⥤ F}
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare G' L₁ L₂ H') (u : G ⟶ G') (v : H ⟶ H')
    (h : ∀ X : C, L₂.map (u.app X) ≫ β.app X = α.app X ≫ v.app (L₁.obj X)) (Y : D) :
    (mateEquiv adj₁ adj₂ α).app Y ≫ R₂.map (v.app Y) =
      u.app (R₁.obj Y) ≫ (mateEquiv adj₁ adj₂ β).app Y := by
  simp only [Functor.comp_obj, mateEquiv_apply, NatTrans.comp_app, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp, Category.assoc,
    NatTrans.naturality_map]
  rw [← adj₂.unit_naturality_assoc]
  simp only [← R₂.map_comp, reassoc_of% (h (R₁.obj Y))]

/-- The components of the inverse of the mates correspondence are the adjoint transposes of
the unit followed by the square. -/
theorem mateEquiv_symm_app_eq_homEquiv_symm {C D E F : Type*} [Category C] [Category D]
    [Category E] [Category F] {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C}
    {L₂ : E ⥤ F} {R₂ : F ⥤ E} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : R₁ ⋙ G ⟶ H ⋙ R₂)
    (M : C) :
    ((mateEquiv adj₁ adj₂).symm α).app M =
      (adj₂.homEquiv _ _).symm (G.map (adj₁.unit.app M) ≫ α.app (L₁.obj M)) := by
  apply (adj₂.homEquiv _ _).injective
  erw [Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_unit]
  exact (unit_mateEquiv_symm adj₁ adj₂ α M).symm

end CategoryTheory
