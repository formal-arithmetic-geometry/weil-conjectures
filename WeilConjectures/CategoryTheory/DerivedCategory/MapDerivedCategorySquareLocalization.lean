/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareChainMap

/-!
# Pasting of squares of exact functors on derived categories

An isomorphism `e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂` of exact functors induces an isomorphism
`Functor.mapDerivedCategorySquareIso e : D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)`. On the image of a complex
it is the termwise square `Functor.squareChainMap e.hom`, read through the
factorizations of the derived functors through the localization functors
(`Functor.mapDerivedCategorySquareIso_hom_app_Q`). We deduce that an identity between a square
whiskered by an exact functor and a pasting of squares descends to derived categories
(`Functor.mapDerivedCategorySquareIso_hom_app_obj_eq`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

section Factors

variable {A B E H : Type*} [Category A] [Category B] [Category E] [Category H]
  [Abelian A] [Abelian B] [Abelian E] [Abelian H] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory E] [HasDerivedCategory H]
  (F₁ : A ⥤ B) (F₂ : B ⥤ E) (F₃ : E ⥤ H)
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [F₃.Additive] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]

/-- The factorization `D(F₂) (D(F₁) (Q K)) ≅ Q (F₂ (F₁ K))` of a composite of two derived functors
through the localization functors. -/
abbrev mapDerivedCategoryFactors₂ (K : CochainComplex A ℤ) :
    F₂.mapDerivedCategory.obj (F₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≅
      DerivedCategory.Q.obj ((F₂.mapHomologicalComplex _).obj
        ((F₁.mapHomologicalComplex _).obj K)) :=
  F₂.mapDerivedCategory.mapIso (F₁.mapDerivedCategoryFactors.app K) ≪≫
    F₂.mapDerivedCategoryFactors.app _

/-- The factorization `D(F₃) (D(F₂) (D(F₁) (Q K))) ≅ Q (F₃ (F₂ (F₁ K)))` of a composite of three
derived functors through the localization functors. -/
abbrev mapDerivedCategoryFactors₃ (K : CochainComplex A ℤ) :
    F₃.mapDerivedCategory.obj (F₂.mapDerivedCategory.obj
        (F₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K))) ≅
      DerivedCategory.Q.obj ((F₃.mapHomologicalComplex _).obj ((F₂.mapHomologicalComplex _).obj
        ((F₁.mapHomologicalComplex _).obj K))) :=
  F₃.mapDerivedCategory.mapIso (mapDerivedCategoryFactors₂ F₁ F₂ K) ≪≫
    F₃.mapDerivedCategoryFactors.app _

/-- `mapDerivedCategoryFactors₃` through `mapDerivedCategoryFactors₂` of the last two functors. -/
lemma mapDerivedCategoryFactors₃_hom (K : CochainComplex A ℤ) :
    (mapDerivedCategoryFactors₃ F₁ F₂ F₃ K).hom =
      F₃.mapDerivedCategory.map (F₂.mapDerivedCategory.map
          (F₁.mapDerivedCategoryFactors.hom.app K)) ≫
        (mapDerivedCategoryFactors₂ F₂ F₃ ((F₁.mapHomologicalComplex _).obj K)).hom := by
  simp

end Factors

section Square

variable {A B B' E : Type*} [Category A] [Category B] [Category B'] [Category E] [Abelian A]
  [Abelian B] [Abelian B'] [Abelian E] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory B'] [HasDerivedCategory E]
  {F₁ : A ⥤ B} {F₂ : B ⥤ E} {G₁ : A ⥤ B'} {G₂ : B' ⥤ E}
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]

omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory B'] [HasDerivedCategory E]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁] [PreservesFiniteLimits F₂]
  [PreservesFiniteColimits F₂] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂] in
/-- The levelwise squares of `e.hom` and `e.inv` are inverse. -/
@[reassoc (attr := simp)]
lemma squareChainMap_hom_inv_id (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) (K : CochainComplex A ℤ) :
    squareChainMap e.hom K ≫ squareChainMap e.inv K = 𝟙 _ := by
  ext i
  simp

/-- `Functor.mapDerivedCategorySquareIso_hom_app_Q` with the factorizations on the right-hand
side. -/
lemma mapDerivedCategorySquareIso_hom_app_Q_eq (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂)
    (K : CochainComplex A ℤ) :
    (mapDerivedCategorySquareIso e).hom.app (DerivedCategory.Q.obj K) =
      (mapDerivedCategoryFactors₂ F₁ F₂ K).hom ≫
        DerivedCategory.Q.map (squareChainMap e.hom K) ≫
        (mapDerivedCategoryFactors₂ G₁ G₂ K).inv := by
  rw [← cancel_mono (mapDerivedCategoryFactors₂ G₁ G₂ K).hom]
  simpa using mapDerivedCategorySquareIso_hom_app_Q e K

/-- `Functor.mapDerivedCategorySquareIso_inv_app_Q` with the factorizations on the right-hand
side. -/
lemma mapDerivedCategorySquareIso_inv_app_Q_eq (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂)
    (K : CochainComplex A ℤ) :
    (mapDerivedCategorySquareIso e).inv.app (DerivedCategory.Q.obj K) =
      (mapDerivedCategoryFactors₂ G₁ G₂ K).hom ≫
        DerivedCategory.Q.map (squareChainMap e.inv K) ≫
        (mapDerivedCategoryFactors₂ F₁ F₂ K).inv := by
  rw [← cancel_mono (mapDerivedCategoryFactors₂ F₁ F₂ K).hom]
  simpa using mapDerivedCategorySquareIso_inv_app_Q e K

section Whisker

variable {A₀ : Type*} [Category A₀] [Abelian A₀] [HasDerivedCategory A₀]
  {H : Type*} [Category H] [Abelian H] [HasDerivedCategory H]

/-- `Functor.mapDerivedCategorySquareIso_hom_app_Q` after an exact functor `F₃`. -/
lemma map_mapDerivedCategorySquareIso_hom_app_Q (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) (F₃ : E ⥤ H)
    [F₃.Additive] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
    (K : CochainComplex A ℤ) :
    F₃.mapDerivedCategory.map ((mapDerivedCategorySquareIso e).hom.app (DerivedCategory.Q.obj K)) =
      (mapDerivedCategoryFactors₃ F₁ F₂ F₃ K).hom ≫
        DerivedCategory.Q.map ((F₃.mapHomologicalComplex _).map
          (squareChainMap e.hom K)) ≫
        (mapDerivedCategoryFactors₃ G₁ G₂ F₃ K).inv := by
  have hn : F₃.mapDerivedCategory.map
      (DerivedCategory.Q.map (squareChainMap e.hom K)) =
      F₃.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map
        ((F₃.mapHomologicalComplex _).map (squareChainMap e.hom K)) ≫
        F₃.mapDerivedCategoryFactors.inv.app _ := by
    rw [← cancel_mono (F₃.mapDerivedCategoryFactors.hom.app _),
      mapDerivedCategoryFactors_hom_naturality]
    simp
  rw [mapDerivedCategorySquareIso_hom_app_Q_eq, Functor.map_comp, Functor.map_comp, hn]
  simp

/-- The inverse form of `Functor.map_mapDerivedCategorySquareIso_hom_app_Q`. -/
lemma map_mapDerivedCategorySquareIso_inv_app_Q (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) (F₃ : E ⥤ H)
    [F₃.Additive] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
    (K : CochainComplex A ℤ) :
    F₃.mapDerivedCategory.map ((mapDerivedCategorySquareIso e).inv.app (DerivedCategory.Q.obj K)) =
      (mapDerivedCategoryFactors₃ G₁ G₂ F₃ K).hom ≫
        DerivedCategory.Q.map ((F₃.mapHomologicalComplex _).map
          (squareChainMap e.inv K)) ≫
        (mapDerivedCategoryFactors₃ F₁ F₂ F₃ K).inv := by
  rw [← cancel_epi (F₃.mapDerivedCategory.map
      ((mapDerivedCategorySquareIso e).hom.app (DerivedCategory.Q.obj K))),
    ← F₃.mapDerivedCategory.map_comp, Iso.hom_inv_id_app, F₃.mapDerivedCategory.map_id,
    map_mapDerivedCategorySquareIso_hom_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← DerivedCategory.Q.map_comp_assoc,
    ← Functor.map_comp, squareChainMap_hom_inv_id]
  simp

/-- `Functor.mapDerivedCategorySquareIso_hom_app_Q` on the image of a complex under a derived
functor `D(F₀)`. -/
lemma mapDerivedCategorySquareIso_hom_app_obj_Q (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) (F₀ : A₀ ⥤ A)
    [F₀.Additive] [PreservesFiniteLimits F₀] [PreservesFiniteColimits F₀]
    (K : CochainComplex A₀ ℤ) :
    (mapDerivedCategorySquareIso e).hom.app (F₀.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
      (mapDerivedCategoryFactors₃ F₀ F₁ F₂ K).hom ≫
        DerivedCategory.Q.map (squareChainMap e.hom
          ((F₀.mapHomologicalComplex _).obj K)) ≫
        (mapDerivedCategoryFactors₃ F₀ G₁ G₂ K).inv := by
  have h := (mapDerivedCategorySquareIso e).hom.naturality (F₀.mapDerivedCategoryFactors.hom.app K)
  simp only [Functor.comp_map] at h
  rw [← cancel_mono ((G₁.mapDerivedCategory ⋙ G₂.mapDerivedCategory).map
      (F₀.mapDerivedCategoryFactors.hom.app K))]
  refine h.symm.trans ?_
  erw [mapDerivedCategorySquareIso_hom_app_Q_eq]
  simp

/-- The inverse form of `Functor.mapDerivedCategorySquareIso_hom_app_obj_Q`. -/
lemma mapDerivedCategorySquareIso_inv_app_obj_Q (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) (F₀ : A₀ ⥤ A)
    [F₀.Additive] [PreservesFiniteLimits F₀] [PreservesFiniteColimits F₀]
    (K : CochainComplex A₀ ℤ) :
    (mapDerivedCategorySquareIso e).inv.app (F₀.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
      (mapDerivedCategoryFactors₃ F₀ G₁ G₂ K).hom ≫
        DerivedCategory.Q.map (squareChainMap e.inv
          ((F₀.mapHomologicalComplex _).obj K)) ≫
        (mapDerivedCategoryFactors₃ F₀ F₁ F₂ K).inv := by
  rw [← cancel_epi ((mapDerivedCategorySquareIso e).hom.app
      (F₀.mapDerivedCategory.obj (DerivedCategory.Q.obj K))),
    Iso.hom_inv_id_app, mapDerivedCategorySquareIso_hom_app_obj_Q]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← DerivedCategory.Q.map_comp_assoc,
    squareChainMap_hom_inv_id]
  simp

end Whisker

end Square

section Pasting

variable {S₁ S₂ M₁ M₂ : Type*} [Category S₁] [Category S₂] [Category M₁] [Category M₂]
  [Abelian S₁] [Abelian S₂] [Abelian M₁] [Abelian M₂] [HasDerivedCategory S₁]
  [HasDerivedCategory S₂] [HasDerivedCategory M₁] [HasDerivedCategory M₂]
  {e₁ : S₁ ⥤ M₁} {e₂ : S₂ ⥤ M₂} {t₁ : S₁ ⥤ S₁} {t₂ : S₂ ⥤ S₂} {q : S₁ ⥤ S₂} {p : M₁ ⥤ M₂}
  {l₁ : M₁ ⥤ M₁} {l₂ : M₂ ⥤ M₂}
  [e₁.Additive] [PreservesFiniteLimits e₁] [PreservesFiniteColimits e₁]
  [e₂.Additive] [PreservesFiniteLimits e₂] [PreservesFiniteColimits e₂]
  [t₁.Additive] [PreservesFiniteLimits t₁] [PreservesFiniteColimits t₁]
  [t₂.Additive] [PreservesFiniteLimits t₂] [PreservesFiniteColimits t₂]
  [q.Additive] [PreservesFiniteLimits q] [PreservesFiniteColimits q]
  [p.Additive] [PreservesFiniteLimits p] [PreservesFiniteColimits p]
  [l₁.Additive] [PreservesFiniteLimits l₁] [PreservesFiniteColimits l₁]
  [l₂.Additive] [PreservesFiniteLimits l₂] [PreservesFiniteColimits l₂]

/-- **Pasting of squares on derived categories.** Let `a₁ : t₁ ⋙ e₁ ≅ e₁ ⋙ l₁`,
`a₂ : t₂ ⋙ e₂ ≅ e₂ ⋙ l₂`, `o : q ⋙ e₂ ≅ e₁ ⋙ p` and `w : t₁ ⋙ q ≅ q ⋙ t₂` be isomorphisms of exact
functors, and `τ : l₁ ⋙ p ≅ p ⋙ l₂` an isomorphism which on the image of `e₁` is the pasting of
`a₁`, `o`, `w`, `a₂` and `o`. Then the same holds for the induced isomorphisms on derived
categories. -/
theorem mapDerivedCategorySquareIso_hom_app_obj_eq (a₁ : t₁ ⋙ e₁ ≅ e₁ ⋙ l₁)
    (a₂ : t₂ ⋙ e₂ ≅ e₂ ⋙ l₂) (o : q ⋙ e₂ ≅ e₁ ⋙ p) (w : t₁ ⋙ q ≅ q ⋙ t₂)
    (τ : l₁ ⋙ p ≅ p ⋙ l₂)
    (h : ∀ M, τ.hom.app (e₁.obj M) = p.map (a₁.inv.app M) ≫ o.inv.app (t₁.obj M) ≫
      e₂.map (w.hom.app M) ≫ a₂.hom.app (q.obj M) ≫ l₂.map (o.hom.app M))
    (K : DerivedCategory S₁) :
    (mapDerivedCategorySquareIso τ).hom.app (e₁.mapDerivedCategory.obj K) =
      p.mapDerivedCategory.map ((mapDerivedCategorySquareIso a₁).inv.app K) ≫
        (mapDerivedCategorySquareIso o).inv.app (t₁.mapDerivedCategory.obj K) ≫
        e₂.mapDerivedCategory.map ((mapDerivedCategorySquareIso w).hom.app K) ≫
        (mapDerivedCategorySquareIso a₂).hom.app (q.mapDerivedCategory.obj K) ≫
        l₂.mapDerivedCategory.map ((mapDerivedCategorySquareIso o).hom.app K) := by
  let R : e₁.mapDerivedCategory ⋙ l₁.mapDerivedCategory ⋙ p.mapDerivedCategory ⟶
      e₁.mapDerivedCategory ⋙ p.mapDerivedCategory ⋙ l₂.mapDerivedCategory :=
    whiskerRight (mapDerivedCategorySquareIso a₁).inv p.mapDerivedCategory ≫
      whiskerLeft t₁.mapDerivedCategory (mapDerivedCategorySquareIso o).inv ≫
      whiskerRight (mapDerivedCategorySquareIso w).hom e₂.mapDerivedCategory ≫
      whiskerLeft q.mapDerivedCategory (mapDerivedCategorySquareIso a₂).hom ≫
      whiskerRight (mapDerivedCategorySquareIso o).hom l₂.mapDerivedCategory
  have hR : whiskerLeft e₁.mapDerivedCategory (mapDerivedCategorySquareIso τ).hom = R := by
    refine Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso S₁ (ComplexShape.up ℤ)) (fun L ↦ ?_)
    simp only [R, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
    rw [mapDerivedCategorySquareIso_hom_app_obj_Q, map_mapDerivedCategorySquareIso_inv_app_Q,
      mapDerivedCategorySquareIso_inv_app_obj_Q, map_mapDerivedCategorySquareIso_hom_app_Q,
      mapDerivedCategorySquareIso_hom_app_obj_Q, map_mapDerivedCategorySquareIso_hom_app_Q]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← DerivedCategory.Q.map_comp_assoc]
    congr 2
    refine congrArg (fun φ ↦ (DerivedCategory.Q (C := M₂)).map φ) ?_
    ext i
    simp [h]
  exact congr_app hR K

end Pasting

end CategoryTheory.Functor
