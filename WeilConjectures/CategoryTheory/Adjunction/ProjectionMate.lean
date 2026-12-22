/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionTensorMap
public import WeilConjectures.CategoryTheory.Adjunction.SquareCompatibleMate

/-!
# Projection morphisms along commutation squares of adjunctions

Let `adj` and `adj'` be adjunctions between monoidal categories on two "levels", related by
functors `T_C : C ⥤ C'` and `T_D : D ⥤ D'` (a change of coefficients) carrying tensor isomorphisms
`T(A ⊗ B) ≅ T A ⊗ T B`, by a commutation square of the left adjoints and by its mate, a commutation
square of the right adjoints (`CategoryTheory.Adjunction.IsMateSquare`). This file shows that the
maps built from the adjunctions and from tensor structures are carried to each other by `T`, as
soon as the tensor structures are:

* `CategoryTheory.Adjunction.map_homEquiv_δ_comp_counit`: the projection morphisms
  `G A ⊗ B ⟶ G (A ⊗ F B)` of `F ⊣ G` (a pullback and a pushforward), the transposes of
  `F (G A ⊗ B) ⟶ F G A ⊗ F B ⟶ A ⊗ F B`, if the comparisons `δ` of `F` are;
* `CategoryTheory.Adjunction.map_homEquiv_symm_unit_μ`: the projection comparisons
  `P (M ⊗ S N) ⟶ P M ⊗ N` of `P ⊣ S` (an extension by zero and a restriction), the transposes of
  `M ⊗ S N ⟶ S P M ⊗ S N ⟶ S (P M ⊗ N)`, if the comparisons `μ` of `S` are;
* `CategoryTheory.Adjunction.map_projectionTensorMap`: the tensor maps
  `R M ⊗ F N ⟶ R (M ⊗ N)` of `L ⊣ R` (`CategoryTheory.Adjunction.projectionTensorMap`), if the
  projection maps `L M ⊗ N ⟶ L (M ⊗ F N)` are.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open MonoidalCategory

section IsMateSquare

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {L : A ⥤ B} {R : B ⥤ A} {L' : A' ⥤ B'} {R' : B' ⥤ A'} {T₁ : A ⥤ A'} {T₂ : B ⥤ B'}
  {adj : L ⊣ R} {adj' : L' ⊣ R'} {ιL : L ⋙ T₂ ≅ T₁ ⋙ L'} {ιR : R ⋙ T₁ ≅ T₂ ⋙ R'}

/-- The units are compatible with mated commutation squares, componentwise. -/
@[reassoc]
lemma IsMateSquare.map_unit_app (h : adj.IsMateSquare adj' ιL ιR) (K : A) :
    T₁.map (adj.unit.app K) ≫ ιR.hom.app (L.obj K) ≫ R'.map (ιL.hom.app K) =
      adj'.unit.app (T₁.obj K) := by
  simpa using NatTrans.SquareCompatible.unit h K

/-- The counits are compatible with mated commutation squares, componentwise. -/
@[reassoc]
lemma IsMateSquare.counit_app (h : adj.IsMateSquare adj' ιL ιR) (K : B) :
    ιL.hom.app (R.obj K) ≫ L'.map (ιR.hom.app K) ≫ adj'.counit.app (T₂.obj K) =
      T₂.map (adj.counit.app K) := by
  simpa using (NatTrans.SquareCompatible.counit h K).symm

/-- Transposition along mated commutation squares. -/
lemma IsMateSquare.map_homEquiv (h : adj.IsMateSquare adj' ιL ιR) {X : A} {Y : B}
    (f : L.obj X ⟶ Y) :
    T₁.map (adj.homEquiv X Y f) ≫ ιR.hom.app Y =
      adj'.homEquiv _ _ (ιL.inv.app X ≫ T₂.map f) := by
  have hn := ιR.hom.naturality f
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  rw [homEquiv_unit, homEquiv_unit, T₁.map_comp, Category.assoc, hn, ← h.map_unit_app X]
  simp only [Category.assoc, Functor.map_comp]
  rw [← R'.map_comp_assoc, Iso.hom_inv_id_app]
  simp

/-- Inverse transposition along mated commutation squares. -/
lemma IsMateSquare.map_homEquiv_symm (h : adj.IsMateSquare adj' ιL ιR) {X : A} {Y : B}
    (g : X ⟶ R.obj Y) :
    T₂.map ((adj.homEquiv X Y).symm g) =
      ιL.hom.app X ≫ (adj'.homEquiv _ _).symm (T₁.map g ≫ ιR.hom.app Y) := by
  obtain ⟨f, rfl⟩ := (adj.homEquiv X Y).surjective g
  rw [h.map_homEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Iso.hom_inv_id_app_assoc]

end IsMateSquare


variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D']
  {TC : C ⥤ C'} {TD : D ⥤ D'}
  (τC : ∀ A B : C, TC.obj (A ⊗ B) ≅ TC.obj A ⊗ TC.obj B)
  (τD : ∀ A B : D, TD.obj (A ⊗ B) ≅ TD.obj A ⊗ TD.obj B)

section RightAdjoint

variable {F : D ⥤ C} {G : C ⥤ D} {F' : D' ⥤ C'} {G' : C' ⥤ D'} (adj : F ⊣ G) (adj' : F' ⊣ G')
  {ιF : F ⋙ TC ≅ TD ⋙ F'} {ιG : G ⋙ TD ≅ TC ⋙ G'}
  (δF : ∀ M N : D, F.obj (M ⊗ N) ⟶ F.obj M ⊗ F.obj N)
  (δF' : ∀ M N : D', F'.obj (M ⊗ N) ⟶ F'.obj M ⊗ F'.obj N)

/-- **Projection morphisms along a commutation square.** For adjunctions `F ⊣ G` and
`F' ⊣ G'` related by a commutation square `ιF` of the left adjoints and its mate `ιG`, if `ιF`
intertwines the comparisons `δ_F` and `δ_{F'}` through the tensor isomorphisms of `T`, then it
intertwines the projection morphisms `G A ⊗ B ⟶ G (A ⊗ F B)` and
`G' A' ⊗ B' ⟶ G' (A' ⊗ F' B')`, the transposes of `δ` followed by the counit. -/
theorem map_homEquiv_δ_comp_counit (h : adj.IsMateSquare adj' ιF ιG)
    (hτC : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      TC.map (f ⊗ₘ g) ≫ (τC A' B').hom = (τC A B).hom ≫ (TC.map f ⊗ₘ TC.map g))
    (hδF' : ∀ {M M' : D'} (φ : M ⟶ M') (N : D'),
      F'.map (φ ▷ N) ≫ δF' M' N = δF' M N ≫ F'.map φ ▷ F'.obj N)
    (hδ : ∀ M N : D, TC.map (δF M N) ≫ (τC _ _).hom ≫ (ιF.hom.app M ⊗ₘ ιF.hom.app N) =
      ιF.hom.app (M ⊗ N) ≫ F'.map (τD M N).hom ≫ δF' (TD.obj M) (TD.obj N))
    (A : C) (B : D) :
    TD.map (adj.homEquiv _ _ (δF (G.obj A) B ≫ adj.counit.app A ▷ F.obj B)) ≫
        ιG.hom.app (A ⊗ F.obj B) ≫ G'.map ((τC A (F.obj B)).hom ≫ TC.obj A ◁ ιF.hom.app B) =
      (τD (G.obj A) B).hom ≫ ιG.hom.app A ▷ TD.obj B ≫
        adj'.homEquiv _ _ (δF' (G'.obj (TC.obj A)) (TD.obj B) ≫
          adj'.counit.app (TC.obj A) ▷ F'.obj (TD.obj B)) := by
  have hc : F'.map (ιG.hom.app A) ≫ adj'.counit.app (TC.obj A) =
      ιF.inv.app (G.obj A) ≫ TC.map (adj.counit.app A) := by
    rw [← h.counit_app, Iso.inv_hom_id_app_assoc]
  have hε := hτC (adj.counit.app A) (𝟙 (F.obj B))
  rw [tensorHom_id, TC.map_id] at hε
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [← Category.assoc, h.map_homEquiv, ← homEquiv_naturality_right, ← homEquiv_naturality_left,
    ← homEquiv_naturality_left]
  congr 1
  simp only [Category.assoc, Functor.map_comp]
  rw [← cancel_epi (ιF.hom.app (G.obj A ⊗ B)), Iso.hom_inv_id_app_assoc,
    reassoc_of% (hδF' (ιG.hom.app A) (TD.obj B)), ← comp_whiskerRight, hc,
    ← reassoc_of% (hδ (G.obj A) B), reassoc_of% hε]
  simp [tensorHom_def', ← whisker_exchange]

end RightAdjoint

section LeftAdjoint

variable {P : C ⥤ D} {S : D ⥤ C} {P' : C' ⥤ D'} {S' : D' ⥤ C'} (adj : P ⊣ S) (adj' : P' ⊣ S')
  {ιP : P ⋙ TD ≅ TC ⋙ P'} {ιS : S ⋙ TC ≅ TD ⋙ S'}
  (μS : ∀ M N : D, S.obj M ⊗ S.obj N ⟶ S.obj (M ⊗ N))
  (μS' : ∀ M N : D', S'.obj M ⊗ S'.obj N ⟶ S'.obj (M ⊗ N))

/-- **Projection comparisons along a commutation square.** For adjunctions `P ⊣ S` and
`P' ⊣ S'` related by a commutation square `ιP` of the left adjoints and its mate `ιS`, if `ιS`
intertwines the comparisons `μ_S` and `μ_{S'}` through the tensor isomorphisms of `T`, then `ιP`
intertwines the projection comparisons `P (M ⊗ S N) ⟶ P M ⊗ N` and
`P' (M' ⊗ S' N') ⟶ P' M' ⊗ N'`, the transposes of the unit followed by `μ`. -/
theorem map_homEquiv_symm_unit_μ (h : adj.IsMateSquare adj' ιP ιS)
    (hτC : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      TC.map (f ⊗ₘ g) ≫ (τC A' B').hom = (τC A B).hom ≫ (TC.map f ⊗ₘ TC.map g))
    (hμS' : ∀ {M M' : D'} (φ : M ⟶ M') (N : D'),
      S'.map φ ▷ S'.obj N ≫ μS' M' N = μS' M N ≫ S'.map (φ ▷ N))
    (hμ : ∀ M N : D, TC.map (μS M N) ≫ ιS.hom.app (M ⊗ N) ≫ S'.map (τD M N).hom =
      (τC (S.obj M) (S.obj N)).hom ≫ (ιS.hom.app M ⊗ₘ ιS.hom.app N) ≫
        μS' (TD.obj M) (TD.obj N))
    (M : C) (N : D) :
    TD.map ((adj.homEquiv _ _).symm (adj.unit.app M ▷ S.obj N ≫ μS (P.obj M) N)) ≫
        (τD (P.obj M) N).hom ≫ ιP.hom.app M ▷ TD.obj N =
      ιP.hom.app (M ⊗ S.obj N) ≫ P'.map ((τC M (S.obj N)).hom ≫ TC.obj M ◁ ιS.hom.app N) ≫
        (adj'.homEquiv _ _).symm (adj'.unit.app (TC.obj M) ▷ S'.obj (TD.obj N) ≫
          μS' (P'.obj (TC.obj M)) (TD.obj N)) := by
  have hη := hτC (adj.unit.app M) (𝟙 (S.obj N))
  rw [tensorHom_id, TC.map_id] at hη
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [h.map_homEquiv_symm, Category.assoc, ← homEquiv_naturality_right_symm,
    ← homEquiv_naturality_left_symm]
  congr 2
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% (hμ (P.obj M) N), ← hμS' (M := TD.obj (P.obj M)) (ιP.hom.app M) (TD.obj N),
    reassoc_of% hη, ← h.map_unit_app M]
  simp [tensorHom_def', whisker_exchange_assoc]

end LeftAdjoint

section TensorMap

variable {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'} (adj : L ⊣ R) (adj' : L' ⊣ R')
  {F : D ⥤ C} {F' : D' ⥤ C'} {ιL : L ⋙ TD ≅ TC ⋙ L'} {ιR : R ⋙ TC ≅ TD ⋙ R'}
  {ιF : F ⋙ TC ≅ TD ⋙ F'}
  (π : ∀ (M : C) (N : D), L.obj M ⊗ N ⟶ L.obj (M ⊗ F.obj N)) [∀ M N, IsIso (π M N)]
  (π' : ∀ (M : C') (N : D'), L'.obj M ⊗ N ⟶ L'.obj (M ⊗ F'.obj N)) [∀ M N, IsIso (π' M N)]

/-- **Tensor maps along a commutation square.** For adjunctions `L ⊣ R` and `L' ⊣ R'` related by
a commutation square `ιL` of the left adjoints and its mate `ιR`, and a commutation square `ιF`
of the functors `F` and `F'`, if `ιL` and `ιF` intertwine the projection maps `π` and `π'`
through the tensor isomorphisms of `T`, then `ιR` and `ιF` intertwine the tensor maps
`R M ⊗ F N ⟶ R (M ⊗ N)` and `R' M' ⊗ F' N' ⟶ R' (M' ⊗ N')`
(`CategoryTheory.Adjunction.projectionTensorMap`). -/
theorem map_projectionTensorMap (h : adj.IsMateSquare adj' ιL ιR)
    (hτD : ∀ {A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B'),
      TD.map (f ⊗ₘ g) ≫ (τD A' B').hom = (τD A B).hom ≫ (TD.map f ⊗ₘ TD.map g))
    (hπ' : ∀ {M M' : C'} (φ : M ⟶ M') (N : D'),
      L'.map φ ▷ N ≫ π' M' N = π' M N ≫ L'.map (φ ▷ F'.obj N))
    (hπ : ∀ (M : C) (N : D), TD.map (π M N) ≫ ιL.hom.app (M ⊗ F.obj N) ≫
        L'.map ((τC M (F.obj N)).hom ≫ TC.obj M ◁ ιF.hom.app N) =
      (τD (L.obj M) N).hom ≫ ιL.hom.app M ▷ TD.obj N ≫ π' (TC.obj M) (TD.obj N))
    (M N : D) :
    TC.map (adj.projectionTensorMap π M N) ≫ ιR.hom.app (M ⊗ N) ≫ R'.map (τD M N).hom =
      (τC (R.obj M) (F.obj N)).hom ≫ (ιR.hom.app M ⊗ₘ ιF.hom.app N) ≫
        adj'.projectionTensorMap π' (TD.obj M) (TD.obj N) := by
  have hε := hτD (adj.counit.app M) (𝟙 N)
  rw [tensorHom_id, TD.map_id, tensorHom_id] at hε
  have hπM := hπ (R.obj M) N
  simp only [Functor.map_comp] at hπM
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [projectionTensorMap, projectionTensorMap, ← Category.assoc, h.map_homEquiv,
    ← homEquiv_naturality_right, ← homEquiv_naturality_left, ← homEquiv_naturality_left]
  congr 1
  simp only [Functor.map_comp, Category.assoc, Functor.map_inv]
  rw [← cancel_epi (ιL.hom.app (R.obj M ⊗ F.obj N)), Iso.hom_inv_id_app_assoc,
    ← cancel_epi (TD.map (π (R.obj M) N)), IsIso.hom_inv_id_assoc, tensorHom_def',
    L'.map_comp, Category.assoc, reassoc_of% hπM, ← reassoc_of% (hπ' (ιR.hom.app M) (TD.obj N)),
    IsIso.hom_inv_id_assoc, ← comp_whiskerRight, ← comp_whiskerRight, h.counit_app]
  exact hε

end TensorMap

end CategoryTheory.Adjunction
