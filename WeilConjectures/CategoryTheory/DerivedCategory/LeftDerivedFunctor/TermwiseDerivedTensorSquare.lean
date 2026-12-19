/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate

/-!
# Squares of left derived functors of exact functors

Let `e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂` be an isomorphism of exact functors, and let `LF₁`, `LF₂`, `LG₁`,
`LG₂` be left derived functors of them (through their counits), identified with the functors
`D(F₁)`, … induced on derived categories, compatibly with the counits. Then the natural
transformation `LF₁ ⋙ LF₂ ⟶ LG₁ ⋙ LG₂` induced by `e` on the left derived functors is the
isomorphism `D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)` induced by `e`
(`CategoryTheory.Functor.leftDerivedNatTrans_app_eq_mapDerivedCategorySquareIso`).

All the data are arbitrary, so that the kernel checks this diagram chase once, without unfolding
the concrete categories and functors it is applied to.
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {A B B' E : Type*} [Category* A] [Category* B] [Category* B'] [Category* E] [Abelian A]
  [Abelian B] [Abelian B'] [Abelian E] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory B'] [HasDerivedCategory E]
  {F₁ : A ⥤ B} {F₂ : B ⥤ E} {G₁ : A ⥤ B'} {G₂ : B' ⥤ E}
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
  {LF₁ : DerivedCategory A ⥤ DerivedCategory B} {LF₂ : DerivedCategory B ⥤ DerivedCategory E}
  {LG₁ : DerivedCategory A ⥤ DerivedCategory B'} {LG₂ : DerivedCategory B' ⥤ DerivedCategory E}

/-- The isomorphism `D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)` induced by `e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂`, read
through identifications `LF ≅ D(F)` compatible with counits `cF` of left derived functors, is
compatible with these counits: it is induced by `e` on the homotopy categories. -/
lemma mapDerivedCategorySquareIso_hom_app_Qh_obj_comp_leftDerivedCounit
    (cF₁ : DerivedCategory.Qh ⋙ LF₁ ⟶ F₁.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (ιF₁ : LF₁ ≅ F₁.mapDerivedCategory)
    (hιF₁ : ∀ K, ιF₁.hom.app (DerivedCategory.Qh.obj K) ≫
      F₁.mapDerivedCategoryFactorsh.hom.app K = cF₁.app K)
    (cF₂ : DerivedCategory.Qh ⋙ LF₂ ⟶ F₂.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (ιF₂ : LF₂ ≅ F₂.mapDerivedCategory)
    (hιF₂ : ∀ K, ιF₂.hom.app (DerivedCategory.Qh.obj K) ≫
      F₂.mapDerivedCategoryFactorsh.hom.app K = cF₂.app K)
    (cG₁ : DerivedCategory.Qh ⋙ LG₁ ⟶ G₁.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (ιG₁ : LG₁ ≅ G₁.mapDerivedCategory)
    (hιG₁ : ∀ K, ιG₁.hom.app (DerivedCategory.Qh.obj K) ≫
      G₁.mapDerivedCategoryFactorsh.hom.app K = cG₁.app K)
    (cG₂ : DerivedCategory.Qh ⋙ LG₂ ⟶ G₂.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (ιG₂ : LG₂ ≅ G₂.mapDerivedCategory)
    (hιG₂ : ∀ K, ιG₂.hom.app (DerivedCategory.Qh.obj K) ≫
      G₂.mapDerivedCategoryFactorsh.hom.app K = cG₂.app K)
    (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) (K : HomotopyCategory A (.up ℤ)) :
    (ιF₂.hom.app (LF₁.obj (DerivedCategory.Qh.obj K)) ≫
        F₂.mapDerivedCategory.map (ιF₁.hom.app (DerivedCategory.Qh.obj K)) ≫
        (mapDerivedCategorySquareIso e).hom.app (DerivedCategory.Qh.obj K) ≫
        ιG₂.inv.app (G₁.mapDerivedCategory.obj (DerivedCategory.Qh.obj K)) ≫
        LG₂.map (ιG₁.inv.app (DerivedCategory.Qh.obj K))) ≫
      LG₂.map (cG₁.app K) ≫ cG₂.app ((G₁.mapHomotopyCategory (.up ℤ)).obj K) =
    LF₂.map (cF₁.app K) ≫ cF₂.app ((F₁.mapHomotopyCategory (.up ℤ)).obj K) ≫
      DerivedCategory.Qh.map ((mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app K ≫
        (NatTrans.mapHomotopyCategory e.hom (.up ℤ)).app K ≫
        (mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).inv.app K) := by
  have hsq := mapDerivedCategorySquareIso_hom_app_Qh_obj e K
  have hsq' : (mapDerivedCategorySquareIso e).hom.app (DerivedCategory.Qh.obj K) ≫
      G₂.mapDerivedCategory.map (G₁.mapDerivedCategoryFactorsh.hom.app K) ≫
      G₂.mapDerivedCategoryFactorsh.hom.app ((G₁.mapHomotopyCategory (.up ℤ)).obj K) =
      F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactorsh.hom.app K) ≫
      F₂.mapDerivedCategoryFactorsh.hom.app ((F₁.mapHomotopyCategory (.up ℤ)).obj K) ≫
      DerivedCategory.Qh.map ((mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app K ≫
        (NatTrans.mapHomotopyCategory e.hom (.up ℤ)).app K ≫
        (mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).inv.app K) := by
    rw [← hsq]
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app,
      Functor.map_id, Category.id_comp]
  generalize mapDerivedCategorySquareIso e = s at hsq' ⊢
  have hG₂ := ιG₂.inv.naturality (G₁.mapDerivedCategoryFactorsh.hom.app K)
  have hF₂ := ιF₂.hom.naturality (cF₁.app K)
  dsimp only [Functor.comp_obj] at hG₂ hF₂
  rw [← hιG₁, ← hιG₂, ← hιF₂]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]
  rw [← reassoc_of% hG₂, Iso.inv_hom_id_app_assoc, hsq', ← Functor.map_comp_assoc,
    hιF₁, ← reassoc_of% hF₂]

/-- **The natural transformation induced on left derived functors by a square of exact functors
is the square of the induced functors on derived categories.** Let `e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂` be
an isomorphism of exact functors, and let `LF₁`, … be left derived functors of `F₁`, …
identified with `D(F₁)`, … compatibly with their counits. Then the natural transformation
`LF₁ ⋙ LF₂ ⟶ LG₁ ⋙ LG₂` induced by `e` is the isomorphism `D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)`
induced by `e`. -/
theorem leftDerivedNatTrans_app_eq_mapDerivedCategorySquareIso
    (cF₁ : DerivedCategory.Qh ⋙ LF₁ ⟶ F₁.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (ιF₁ : LF₁ ≅ F₁.mapDerivedCategory)
    (hιF₁ : ∀ K, ιF₁.hom.app (DerivedCategory.Qh.obj K) ≫
      F₁.mapDerivedCategoryFactorsh.hom.app K = cF₁.app K)
    (cF₂ : DerivedCategory.Qh ⋙ LF₂ ⟶ F₂.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (ιF₂ : LF₂ ≅ F₂.mapDerivedCategory)
    (hιF₂ : ∀ K, ιF₂.hom.app (DerivedCategory.Qh.obj K) ≫
      F₂.mapDerivedCategoryFactorsh.hom.app K = cF₂.app K)
    (cG₁ : DerivedCategory.Qh ⋙ LG₁ ⟶ G₁.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (ιG₁ : LG₁ ≅ G₁.mapDerivedCategory)
    (hιG₁ : ∀ K, ιG₁.hom.app (DerivedCategory.Qh.obj K) ≫
      G₁.mapDerivedCategoryFactorsh.hom.app K = cG₁.app K)
    (cG₂ : DerivedCategory.Qh ⋙ LG₂ ⟶ G₂.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (ιG₂ : LG₂ ≅ G₂.mapDerivedCategory)
    (hιG₂ : ∀ K, ιG₂.hom.app (DerivedCategory.Qh.obj K) ≫
      G₂.mapDerivedCategoryFactorsh.hom.app K = cG₂.app K)
    [(LG₁ ⋙ LG₂).IsLeftDerivedFunctor
      (Functor.whiskerRight cG₁ LG₂ ≫ Functor.whiskerLeft (G₁.mapHomotopyCategory (.up ℤ)) cG₂)
      (HomotopyCategory.quasiIso A (.up ℤ))]
    (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) (X : DerivedCategory A) :
    (leftDerivedNatTrans (LF₁ ⋙ LF₂) (LG₁ ⋙ LG₂)
      (Functor.whiskerRight cF₁ LF₂ ≫ Functor.whiskerLeft (F₁.mapHomotopyCategory (.up ℤ)) cF₂)
      (Functor.whiskerRight cG₁ LG₂ ≫ Functor.whiskerLeft (G₁.mapHomotopyCategory (.up ℤ)) cG₂)
      (HomotopyCategory.quasiIso A (.up ℤ))
      (Functor.whiskerRight ((mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom ≫
        NatTrans.mapHomotopyCategory e.hom (.up ℤ) ≫
        (mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).inv) DerivedCategory.Qh)).app X =
      ιF₂.hom.app (LF₁.obj X) ≫ F₂.mapDerivedCategory.map (ιF₁.hom.app X) ≫
        (mapDerivedCategorySquareIso e).hom.app X ≫
        ιG₂.inv.app (G₁.mapDerivedCategory.obj X) ≫ LG₂.map (ιG₁.inv.app X) := by
  let Ψ : LF₁ ⋙ LF₂ ⟶ LG₁ ⋙ LG₂ :=
    { app X := ιF₂.hom.app (LF₁.obj X) ≫ F₂.mapDerivedCategory.map (ιF₁.hom.app X) ≫
        (mapDerivedCategorySquareIso e).hom.app X ≫
        ιG₂.inv.app (G₁.mapDerivedCategory.obj X) ≫ LG₂.map (ιG₁.inv.app X)
      naturality X Y f := by
        have h₁ := ιF₂.hom.naturality (LF₁.map f)
        have h₂ := ιF₁.hom.naturality f
        have h₃ := (mapDerivedCategorySquareIso e).hom.naturality f
        have h₄ := ιG₂.inv.naturality (G₁.mapDerivedCategory.map f)
        have h₅ := ιG₁.inv.naturality f
        dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂ h₃ h₄ h₅ ⊢
        rw [reassoc_of% h₁, ← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc,
          reassoc_of% h₃, reassoc_of% h₄, ← Functor.map_comp, h₅, Functor.map_comp]
        simp only [Category.assoc] }
  refine congr_app (leftDerived_ext (LG₁ ⋙ LG₂)
    (Functor.whiskerRight cG₁ LG₂ ≫ Functor.whiskerLeft (G₁.mapHomotopyCategory (.up ℤ)) cG₂)
    (HomotopyCategory.quasiIso A (.up ℤ)) (LF₁ ⋙ LF₂) _ Ψ ?_) X
  ext K
  rw [leftDerivedNatTrans_fac]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.assoc]
  exact (mapDerivedCategorySquareIso_hom_app_Qh_obj_comp_leftDerivedCounit cF₁ ιF₁ hιF₁ cF₂ ιF₂
    hιF₂ cG₁ ιG₁ hιG₁ cG₂ ιG₂ hιG₂ e K).symm

end CategoryTheory.Functor
