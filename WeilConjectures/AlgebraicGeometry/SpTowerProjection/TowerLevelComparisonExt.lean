/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapMate
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Checking compatibility of tensor comparisons on generating objects

The compatibility `CategoryTheory.Adjunction.ComparisonCompatible` of tensor comparisons along
equivalences is an equality of natural transformations of bifunctors; it can therefore be checked
on pairs of objects in the image of an essentially surjective functor.
-/

@[expose] public section

set_option autoImplicit false

namespace CategoryTheory.Adjunction

open _root_.CategoryTheory.Functor

variable {C D C' D' K : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Category* K] {F : D ⥤ C} {F' : D' ⥤ C'} {N_D : D ⥤ D'} {N_C : C ⥤ C'}
  (α : N_D ⋙ F' ≅ F ⋙ N_C)
  {T_C : C ⥤ C ⥤ C} {T_D : D ⥤ D ⥤ D} {T_C' : C' ⥤ C' ⥤ C'} {T_D' : D' ⥤ D' ⥤ D'}
  (φ : (postcompose₂.obj F).obj T_D ⟶ (((whiskeringLeft₂ C).obj F).obj F).obj T_C)
  (φ' : (postcompose₂.obj F').obj T_D' ⟶ (((whiskeringLeft₂ C').obj F').obj F').obj T_C')
  (m_C : (postcompose₂.obj N_C).obj T_C ≅ (((whiskeringLeft₂ C').obj N_C).obj N_C).obj T_C')
  (m_D : (postcompose₂.obj N_D).obj T_D ≅ (((whiskeringLeft₂ D').obj N_D).obj N_D).obj T_D')

/-- The left-hand side of `ComparisonCompatible`, as a morphism of bifunctors. -/
@[simps]
def comparisonCompatibleLeft :
    (postcompose₂.obj (F ⋙ N_C)).obj T_D ⟶
      (((whiskeringLeft₂ C').obj (F ⋙ N_C)).obj (F ⋙ N_C)).obj T_C' where
  app a :=
    { app b := N_C.map ((φ.app a).app b) ≫ (m_C.hom.app (F.obj a)).app (F.obj b)
      naturality b b' g := by
        have h₁ := (φ.app a).naturality g
        have h₂ := (m_C.hom.app (F.obj a)).naturality (F.map g)
        dsimp at h₁ h₂ ⊢
        rw [← N_C.map_comp_assoc, h₁, N_C.map_comp_assoc, h₂, Category.assoc] }
  naturality a a' f := by
    ext b
    have h₁ := NatTrans.congr_app (φ.naturality f) b
    have h₂ := NatTrans.congr_app (m_C.hom.naturality (F.map f)) (F.obj b)
    dsimp at h₁ h₂ ⊢
    rw [← N_C.map_comp_assoc, h₁, N_C.map_comp_assoc, h₂, Category.assoc]

/-- The right-hand side of `ComparisonCompatible`, as a morphism of bifunctors. -/
@[simps]
def comparisonCompatibleRight :
    (postcompose₂.obj (F ⋙ N_C)).obj T_D ⟶
      (((whiskeringLeft₂ C').obj (F ⋙ N_C)).obj (F ⋙ N_C)).obj T_C' where
  app a :=
    { app b := α.inv.app ((T_D.obj a).obj b) ≫ F'.map ((m_D.hom.app a).app b) ≫
        (φ'.app (N_D.obj a)).app (N_D.obj b) ≫ (T_C'.map (α.hom.app a)).app _ ≫
          (T_C'.obj _).map (α.hom.app b)
      naturality b b' g := by
        have h₁ := α.inv.naturality ((T_D.obj a).map g)
        have h₂ := (m_D.hom.app a).naturality g
        have h₃ := (φ'.app (N_D.obj a)).naturality (N_D.map g)
        have h₄ := α.hom.naturality g
        have h₅ := (T_C'.map (α.hom.app a)).naturality (F'.map (N_D.map g))
        dsimp at h₁ h₂ h₃ h₄ h₅ ⊢
        rw [reassoc_of% h₁, ← F'.map_comp_assoc, h₂, F'.map_comp_assoc, reassoc_of% h₃,
          reassoc_of% h₅, ← Functor.map_comp, h₄, Functor.map_comp]
        simp only [Category.assoc] }
  naturality a a' f := by
    ext b
    have h₁ := α.inv.naturality ((T_D.map f).app b)
    have h₂ := NatTrans.congr_app (m_D.hom.naturality f) b
    have h₃ := NatTrans.congr_app (φ'.naturality (N_D.map f)) (N_D.obj b)
    have h₄ := α.hom.naturality f
    dsimp at h₁ h₂ h₃ h₄ ⊢
    rw [reassoc_of% h₁, ← F'.map_comp_assoc, h₂, F'.map_comp_assoc, reassoc_of% h₃,
      ← NatTrans.comp_app_assoc, ← T_C'.map_comp, h₄, T_C'.map_comp, NatTrans.comp_app_assoc,
      ← (T_C'.map (N_C.map (F.map f))).naturality]
    simp only [Category.assoc]

theorem comparisonCompatible_iff :
    ComparisonCompatible α φ φ' m_C m_D ↔
      comparisonCompatibleLeft φ m_C = comparisonCompatibleRight α φ' m_D := by
  constructor
  · intro h
    ext a b
    exact h a b
  · intro h a b
    exact NatTrans.congr_app (NatTrans.congr_app h a) b

/-- Two morphisms of bifunctors agreeing on pairs of objects in the image of an essentially
surjective functor are equal. -/
theorem bifunctor_hom_ext_of_essSurj {E' : Type*} [Category* E'] (G : K ⥤ D) [G.EssSurj]
    {P Q : D ⥤ D ⥤ E'} {f g : P ⟶ Q}
    (h : ∀ x y : K, (f.app (G.obj x)).app (G.obj y) = (g.app (G.obj x)).app (G.obj y)) :
    f = g := by
  have hu : uncurry.map f = uncurry.map g := by
    ext ⟨a, b⟩
    let e : (G.obj (G.objPreimage a), G.obj (G.objPreimage b)) ≅ (a, b) :=
      Iso.prod (G.objObjPreimageIso a) (G.objObjPreimageIso b)
    rw [← cancel_epi ((uncurry.obj P).map e.hom), (uncurry.map f).naturality,
      (uncurry.map g).naturality]
    exact congrArg (· ≫ _) (h _ _)
  ext a b
  exact NatTrans.congr_app hu (a, b)

/-- **Compatibility of tensor comparisons on generators.** `ComparisonCompatible` holds as soon
as it holds on pairs of objects in the image of an essentially surjective functor. -/
theorem comparisonCompatible_of_essSurj (G : K ⥤ D) [G.EssSurj]
    (h : ∀ x y : K, N_C.map ((φ.app (G.obj x)).app (G.obj y)) ≫
        (m_C.hom.app (F.obj (G.obj x))).app (F.obj (G.obj y)) =
      α.inv.app ((T_D.obj (G.obj x)).obj (G.obj y)) ≫
        F'.map ((m_D.hom.app (G.obj x)).app (G.obj y)) ≫
        (φ'.app (N_D.obj (G.obj x))).app (N_D.obj (G.obj y)) ≫
        (T_C'.map (α.hom.app (G.obj x))).app _ ≫ (T_C'.obj _).map (α.hom.app (G.obj y))) :
    ComparisonCompatible α φ φ' m_C m_D :=
  (comparisonCompatible_iff α φ φ' m_C m_D).2 (bifunctor_hom_ext_of_essSurj G h)

/-- `ComparisonCompatible` holds as soon as its two sides, as morphisms of bifunctors, agree on
pairs of objects in the image of an essentially surjective functor. -/
theorem comparisonCompatible_of_essSurj' (G : K ⥤ D) [G.EssSurj]
    (h : ∀ x y : K, ((comparisonCompatibleLeft φ m_C).app (G.obj x)).app (G.obj y) =
      ((comparisonCompatibleRight α φ' m_D).app (G.obj x)).app (G.obj y)) :
    ComparisonCompatible α φ φ' m_C m_D :=
  (comparisonCompatible_iff α φ φ' m_C m_D).2 (bifunctor_hom_ext_of_essSurj G h)

end CategoryTheory.Adjunction
