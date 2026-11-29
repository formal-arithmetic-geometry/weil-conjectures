/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The two Künneth paths of a commutative square of adjunctions

Let `F ⊣ P`, `U₁ ⊣ Q₁` and `U₂ ⊣ Q₂` be adjunctions between monoidal categories, with tensor
comparisons for `F`, `U₁` and `U₂`, and let `s : F ⋙ U₂ ≅ F ⋙ U₁` be compatible with the tensor
comparisons. Then the two ways of building the Künneth map
`P M ⊗ P T ⟶ P (Q₁ (U₁ M ⊗ U₂ T))` agree: first the left projection along `P` and the exchange
`P ⋙ F ⟶ U₁ ⋙ Q₂` followed by the right projection along `Q₂` and the conjugate of `s⁻¹`; or first
the right projection along `P` and the exchange `P ⋙ F ⟶ U₂ ⋙ Q₁` followed by the left projection
along `Q₁`.

Both sides are adjoint to
`U₁ (F (P M ⊗ P T)) ⟶ U₁ (F P M) ⊗ U₁ (F P T) ⟶ U₁ M ⊗ U₂ T`.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Adjunction

variable {C D V : Type*} [Category C] [Category D] [Category V]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory V]
  {F : C ⥤ D} {P : D ⥤ C} {U₁ U₂ : D ⥤ V} {Q₁ Q₂ : V ⥤ D}

/-- The two Künneth paths through a commutative square of adjunctions agree, provided the
square `s` is compatible with the tensor comparisons. The exchanges `e`, `e'` and the path
comparison `c` enter only through their mate identities: they are the mates of `s`, `s⁻¹` and the
conjugate of `s⁻¹`. The projection maps `π`, `π'`, `π₁`, `π₂` are the adjunction transposes of
the tensor comparisons. -/
theorem kunnethPaths_eq (a : F ⊣ P) (a₁ : U₁ ⊣ Q₁) (a₂ : U₂ ⊣ Q₂)
    (dF : ∀ K L : C, F.obj (K ⊗ L) ⟶ F.obj K ⊗ F.obj L)
    (d₁ : ∀ K L : D, U₁.obj (K ⊗ L) ⟶ U₁.obj K ⊗ U₁.obj L)
    (d₂ : ∀ K L : D, U₂.obj (K ⊗ L) ⟶ U₂.obj K ⊗ U₂.obj L)
    (hd₁ : ∀ (K : D) {L L' : D} (g : L ⟶ L'),
      U₁.map (K ◁ g) ≫ d₁ K L' = d₁ K L ≫ U₁.obj K ◁ U₁.map g)
    (hd₁' : ∀ {K K' : D} (g : K ⟶ K') (L : D),
      U₁.map (g ▷ L) ≫ d₁ K' L = d₁ K L ≫ U₁.map g ▷ U₁.obj L)
    (hd₂ : ∀ (K : D) {L L' : D} (g : L ⟶ L'),
      U₂.map (K ◁ g) ≫ d₂ K L' = d₂ K L ≫ U₂.obj K ◁ U₂.map g)
    (hd₂' : ∀ {K K' : D} (g : K ⟶ K') (L : D),
      U₂.map (g ▷ L) ≫ d₂ K' L = d₂ K L ≫ U₂.map g ▷ U₂.obj L)
    (s : F ⋙ U₂ ≅ F ⋙ U₁)
    (hs : ∀ K L : C, s.hom.app (K ⊗ L) ≫ U₁.map (dF K L) ≫ d₁ (F.obj K) (F.obj L) =
      U₂.map (dF K L) ≫ d₂ (F.obj K) (F.obj L) ≫ (s.hom.app K ⊗ₘ s.hom.app L))
    (e : P ⋙ F ⟶ U₁ ⋙ Q₂) (e' : P ⋙ F ⟶ U₂ ⋙ Q₁) (c : Q₂ ⋙ P ⟶ Q₁ ⋙ P)
    (he : ∀ M : D, U₂.map (e.app M) ≫ a₂.counit.app (U₁.obj M) =
      s.hom.app (P.obj M) ≫ U₁.map (a.counit.app M))
    (he' : ∀ T : D, U₁.map (e'.app T) ≫ a₁.counit.app (U₂.obj T) =
      s.inv.app (P.obj T) ≫ U₂.map (a.counit.app T))
    (hc : ∀ Z : V, U₁.map (F.map (c.app Z)) ≫ U₁.map (a.counit.app (Q₁.obj Z)) ≫
      a₁.counit.app Z = s.inv.app (P.obj (Q₂.obj Z)) ≫ U₂.map (a.counit.app (Q₂.obj Z)) ≫
        a₂.counit.app Z)
    (π : ∀ (K : C) (N : D), K ⊗ P.obj N ⟶ P.obj (F.obj K ⊗ N))
    (hπ : ∀ K N, π K N = a.homEquiv _ _ (dF K (P.obj N) ≫ F.obj K ◁ a.counit.app N))
    (π' : ∀ (N : D) (K : C), P.obj N ⊗ K ⟶ P.obj (N ⊗ F.obj K))
    (hπ' : ∀ N K, π' N K = a.homEquiv _ _ (dF (P.obj N) K ≫ a.counit.app N ▷ F.obj K))
    (π₁ : ∀ (K : D) (N : V), K ⊗ Q₁.obj N ⟶ Q₁.obj (U₁.obj K ⊗ N))
    (hπ₁ : ∀ K N, π₁ K N = a₁.homEquiv _ _ (d₁ K (Q₁.obj N) ≫ U₁.obj K ◁ a₁.counit.app N))
    (π₂ : ∀ (N : V) (K : D), Q₂.obj N ⊗ K ⟶ Q₂.obj (N ⊗ U₂.obj K))
    (hπ₂ : ∀ N K, π₂ N K = a₂.homEquiv _ _ (d₂ (Q₂.obj N) K ≫ a₂.counit.app N ▷ U₂.obj K))
    (M T : D) :
    π (P.obj M) T ≫ P.map (e.app M ▷ T ≫ π₂ (U₁.obj M) T) ≫ c.app (U₁.obj M ⊗ U₂.obj T) =
      π' M (P.obj T) ≫ P.map (M ◁ e'.app T ≫ π₁ M (U₂.obj T)) := by
  rw [hπ, hπ', hπ₁, hπ₂]
  have hs' (K L : C) : s.inv.app (K ⊗ L) ≫ U₂.map (dF K L) ≫ d₂ (F.obj K) (F.obj L) =
      U₁.map (dF K L) ≫ d₁ (F.obj K) (F.obj L) ≫ (s.inv.app K ⊗ₘ s.inv.app L) := by
    rw [← cancel_epi (s.hom.app (K ⊗ L)), Iso.hom_inv_id_app_assoc, reassoc_of% (hs K L),
      tensorHom_comp_tensorHom]
    simp
  have hconj {X : C} {Z : V} (g : X ⟶ P.obj (Q₂.obj Z)) :
      ((a.comp a₁).homEquiv _ _).symm (g ≫ c.app Z) =
      s.inv.app X ≫ (a₂.homEquiv _ _).symm ((a.homEquiv _ _).symm g) := by
    have hn := s.inv.naturality g
    dsimp only [Functor.comp_obj, Functor.comp_map] at hn
    simp only [homEquiv_counit, comp_counit_app, Functor.comp_map, Functor.map_comp,
      Category.assoc]
    rw [hc, reassoc_of% hn]
  apply ((a.comp a₁).homEquiv _ _).symm.injective
  rw [← Category.assoc, hconj, comp_homEquiv]
  dsimp only [Equiv.symm_trans_apply, Functor.comp_obj, Functor.id_obj]
  simp only [homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
  simp only [homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% (hd₂' _ _), ← comp_whiskerRight, he, reassoc_of% (hd₂ _ _),
    reassoc_of% (hs' _ _), reassoc_of% (hd₁ _ _), ← whiskerLeft_comp, he', reassoc_of% (hd₁' _ _)]
  simp only [tensorHom_def, Category.assoc, comp_whiskerRight, whisker_exchange_assoc]
  simp only [← comp_whiskerRight_assoc, whiskerLeft_comp, whisker_exchange_assoc, whisker_exchange]
  erw [Iso.inv_hom_id_app_assoc]

/-- `CategoryTheory.Adjunction.kunnethPaths_eq` when the exchanges are the mates of `s` and `s⁻¹`
and the path comparison is the conjugate of `s⁻¹`. -/
theorem kunnethPaths_eq_of_mates (a : F ⊣ P) (a₁ : U₁ ⊣ Q₁) (a₂ : U₂ ⊣ Q₂)
    (dF : ∀ K L : C, F.obj (K ⊗ L) ⟶ F.obj K ⊗ F.obj L)
    (d₁ : ∀ K L : D, U₁.obj (K ⊗ L) ⟶ U₁.obj K ⊗ U₁.obj L)
    (d₂ : ∀ K L : D, U₂.obj (K ⊗ L) ⟶ U₂.obj K ⊗ U₂.obj L)
    (hd₁ : ∀ (K : D) {L L' : D} (g : L ⟶ L'),
      U₁.map (K ◁ g) ≫ d₁ K L' = d₁ K L ≫ U₁.obj K ◁ U₁.map g)
    (hd₁' : ∀ {K K' : D} (g : K ⟶ K') (L : D),
      U₁.map (g ▷ L) ≫ d₁ K' L = d₁ K L ≫ U₁.map g ▷ U₁.obj L)
    (hd₂ : ∀ (K : D) {L L' : D} (g : L ⟶ L'),
      U₂.map (K ◁ g) ≫ d₂ K L' = d₂ K L ≫ U₂.obj K ◁ U₂.map g)
    (hd₂' : ∀ {K K' : D} (g : K ⟶ K') (L : D),
      U₂.map (g ▷ L) ≫ d₂ K' L = d₂ K L ≫ U₂.map g ▷ U₂.obj L)
    (s : F ⋙ U₂ ≅ F ⋙ U₁)
    (hs : ∀ K L : C, s.hom.app (K ⊗ L) ≫ U₁.map (dF K L) ≫ d₁ (F.obj K) (F.obj L) =
      U₂.map (dF K L) ≫ d₂ (F.obj K) (F.obj L) ≫ (s.hom.app K ⊗ₘ s.hom.app L))
    (π : ∀ (K : C) (N : D), K ⊗ P.obj N ⟶ P.obj (F.obj K ⊗ N))
    (hπ : ∀ K N, π K N = a.homEquiv _ _ (dF K (P.obj N) ≫ F.obj K ◁ a.counit.app N))
    (π' : ∀ (N : D) (K : C), P.obj N ⊗ K ⟶ P.obj (N ⊗ F.obj K))
    (hπ' : ∀ N K, π' N K = a.homEquiv _ _ (dF (P.obj N) K ≫ a.counit.app N ▷ F.obj K))
    (π₁ : ∀ (K : D) (N : V), K ⊗ Q₁.obj N ⟶ Q₁.obj (U₁.obj K ⊗ N))
    (hπ₁ : ∀ K N, π₁ K N = a₁.homEquiv _ _ (d₁ K (Q₁.obj N) ≫ U₁.obj K ◁ a₁.counit.app N))
    (π₂ : ∀ (N : V) (K : D), Q₂.obj N ⊗ K ⟶ Q₂.obj (N ⊗ U₂.obj K))
    (hπ₂ : ∀ N K, π₂ N K = a₂.homEquiv _ _ (d₂ (Q₂.obj N) K ≫ a₂.counit.app N ▷ U₂.obj K))
    (M T : D) :
    π (P.obj M) T ≫
        P.map ((mateEquiv a a₂ (TwoSquare.mk _ _ _ _ s.hom)).app M ▷ T ≫ π₂ (U₁.obj M) T) ≫
        (conjugateEquiv (a.comp a₂) (a.comp a₁) s.inv).app (U₁.obj M ⊗ U₂.obj T) =
      π' M (P.obj T) ≫
        P.map (M ◁ (mateEquiv a a₁ (TwoSquare.mk _ _ _ _ s.inv)).app T ≫ π₁ M (U₂.obj T)) := by
  refine kunnethPaths_eq a a₁ a₂ dF d₁ d₂ hd₁ hd₁' hd₂ hd₂' s hs _ _ _
    (mateEquiv_counit a a₂ (TwoSquare.mk _ _ _ _ s.hom))
    (mateEquiv_counit a a₁ (TwoSquare.mk _ _ _ _ s.inv)) (fun Z ↦ ?_) π hπ π' hπ' π₁ hπ₁ π₂ hπ₂ M T
  have h := conjugateEquiv_counit (a.comp a₂) (a.comp a₁) s.inv Z
  simp only [comp_counit_app, Functor.comp_map, Functor.comp_obj] at h
  simpa only [Functor.map_comp, Category.assoc] using h

end CategoryTheory.Adjunction
