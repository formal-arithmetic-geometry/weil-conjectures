/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapMate
public import WeilConjectures.CategoryTheory.FilteredTwoColimitAdjunction

/-!
# Transport of trace counits along a square of adjunctions

Let `adj : F ⊣ G` and `adj' : F' ⊣ G'` be adjunctions related by functors `N_D`, `N_C` and an
isomorphism `α : N_D ⋙ F' ≅ F ⋙ N_C` compatible with tensor comparisons
(`CategoryTheory.Adjunction.ComparisonCompatible`), and let `β` be the mate of `α`. For an object
`X` and a *trace* `τ : G X ⟶ I`, a *trace counit* at `L` is a map `ε : G (X ⊗ F L) ⟶ I ⊗ L`
whose composite with the right adjoint projection map `G X ⊗ L ⟶ G (X ⊗ F L)` is `τ ⊗ L`. We
show that `N_D` carries a trace counit of `τ` to one of `β_X⁻¹ ≫ N_D τ`, and that the property of
being a representing pair (`γ ↦ G γ ≫ ε` bijective) is carried along, as soon as `β` is
invertible at the relevant objects and `N_C`, `N_D` are bijective on the relevant morphisms.

## Main results

- `CategoryTheory.Adjunction.rightAdjointProjectionMap_comp_map_comp_inv_mateEquiv_comp_map`:
  transport of the trace counit equation.
- `CategoryTheory.Adjunction.bijective_map_comp_inv_mateEquiv_comp_map`: transport of
  representing pairs.
- `CategoryTheory.Adjunction.exists_rightAdjointProjectionMap_comp_eq_and_bijective`: both
  together, and `CategoryTheory.Adjunction.exists_rightAdjointProjectionMap_comp_eq_and_bijective₂`
  along two squares.
- `CategoryTheory.Adjunction.exists_rightAdjointProjectionMap_comp_eq_of_iso`: moving a trace
  counit along isomorphisms of `X`, `L` and `I`.
- `CategoryTheory.Adjunction.bijective_map_comp_inv_comp_whiskerRight_of_counit_eq`: the trace
  counit of an adjunction whose counit is a trace counit is a representing pair.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open _root_.CategoryTheory.Functor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {F' : D' ⥤ C'} {G' : C' ⥤ D'} (adj' : F' ⊣ G')
  {N_D : D ⥤ D'} {N_C : C ⥤ C'} (α : N_D ⋙ F' ≅ F ⋙ N_C)

section TraceCounit

variable {T_C : C ⥤ C ⥤ C} {T_D : D ⥤ D ⥤ D} {T_C' : C' ⥤ C' ⥤ C'} {T_D' : D' ⥤ D' ⥤ D'}
  {φ : (postcompose₂.obj F).obj T_D ⟶ (((whiskeringLeft₂ C).obj F).obj F).obj T_C}
  {φ' : (postcompose₂.obj F').obj T_D' ⟶ (((whiskeringLeft₂ C').obj F').obj F').obj T_C'}
  {m_C : (postcompose₂.obj N_C).obj T_C ≅ (((whiskeringLeft₂ C').obj N_C).obj N_C).obj T_C'}
  {m_D : (postcompose₂.obj N_D).obj T_D ≅ (((whiskeringLeft₂ D').obj N_D).obj N_D).obj T_D'}

/-- **Transport of a trace counit.** Let `ε : G (X ⊗ F L) ⟶ I ⊗ L` be a map whose composite with
the projection map of `adj` at `(X, L)` is `τ ⊗ L`, for a trace `τ : G X ⟶ I`. If the base change
map `β` (the mate of `α`) is invertible at `X` and at `X ⊗ F L`, then the projection map of
`adj'` at `(N_C X, N_D L)`, followed by `N_D ε` (up to the comparisons), is
`(β_X⁻¹ ≫ N_D τ) ⊗ N_D L`. -/
lemma rightAdjointProjectionMap_comp_map_comp_inv_mateEquiv_comp_map
    (H : ComparisonCompatible α φ φ' m_C m_D) (X : C) {I : D} (τ : G.obj X ⟶ I) (L : D)
    (ε : G.obj ((T_C.obj X).obj (F.obj L)) ⟶ (T_D.obj I).obj L)
    (hε : ((adj.rightAdjointProjectionMap φ).app X).app L ≫ ε = (T_D.map τ).app L)
    [IsIso ((mateEquiv adj adj' α.hom).app X)]
    [IsIso ((mateEquiv adj adj' α.hom).app ((T_C.obj X).obj (F.obj L)))] :
    ((adj'.rightAdjointProjectionMap φ').app (N_C.obj X)).app (N_D.obj L) ≫
        G'.map ((T_C'.obj (N_C.obj X)).map (α.hom.app L) ≫ (m_C.inv.app X).app (F.obj L)) ≫
        inv ((mateEquiv adj adj' α.hom).app ((T_C.obj X).obj (F.obj L))) ≫
        N_D.map ε ≫ (m_D.hom.app I).app L =
      (T_D'.map (inv ((mateEquiv adj adj' α.hom).app X) ≫ N_D.map τ)).app (N_D.obj L) := by
  have h := adj.map_rightAdjointProjectionMap_comp_mateEquiv adj' H X L
  rw [← cancel_epi ((m_D.hom.app (G.obj X)).app L ≫
    (T_D'.map ((mateEquiv adj adj' α.hom).app X)).app (N_D.obj L))]
  simp only [Category.assoc]
  rw [← reassoc_of% h]
  have hm := NatTrans.congr_app (m_D.hom.naturality τ) L
  dsimp at hm
  have he : G'.map ((m_C.hom.app X).app (F.obj L) ≫ (T_C'.obj (N_C.obj X)).map (α.inv.app L)) ≫
      G'.map ((T_C'.obj (N_C.obj X)).map (α.hom.app L) ≫ (m_C.inv.app X).app (F.obj L)) =
        𝟙 _ := by
    rw [← G'.map_comp]
    simp [← Functor.map_comp_assoc]
  rw [reassoc_of% he, IsIso.hom_inv_id_assoc, ← N_D.map_comp_assoc, hε, hm,
    ← NatTrans.comp_app, ← T_D'.map_comp, IsIso.hom_inv_id_assoc]

/-- **Transport of representing pairs.** Let `ε : G Y ⟶ Z` be such that `γ ↦ G γ ≫ ε` is a
bijection on morphisms `N ⟶ Y`. If `N_C` is bijective on morphisms `N ⟶ Y`, `N_D` is bijective on
morphisms `G N ⟶ Z` and the base change map `β` (the mate of `α`) is invertible at `N` and at
`Y`, then `γ ↦ G' γ ≫ G' e⁻¹ ≫ β_Y⁻¹ ≫ N_D ε` is a bijection on morphisms `N_C N ⟶ Y'`, for any
isomorphism `e : N_C Y ≅ Y'`. -/
lemma bijective_map_comp_inv_mateEquiv_comp_map {N Y : C} {Z : D} (ε : G.obj Y ⟶ Z) {Y' : C'}
    (e : N_C.obj Y ≅ Y') (hε : Function.Bijective fun γ : N ⟶ Y ↦ G.map γ ≫ ε)
    (hC : Function.Bijective (N_C.map : (N ⟶ Y) → _))
    (hD : Function.Bijective (N_D.map : (G.obj N ⟶ Z) → _))
    [IsIso ((mateEquiv adj adj' α.hom).app N)] [IsIso ((mateEquiv adj adj' α.hom).app Y)] :
    Function.Bijective fun γ : N_C.obj N ⟶ Y' ↦
      G'.map γ ≫ G'.map e.inv ≫ inv ((mateEquiv adj adj' α.hom).app Y) ≫ N_D.map ε := by
  have h : (fun γ : N_C.obj N ⟶ Y' ↦
      G'.map γ ≫ G'.map e.inv ≫ inv ((mateEquiv adj adj' α.hom).app Y) ≫ N_D.map ε) ∘
        (e.homToEquiv ∘ N_C.map) =
      (asIso ((mateEquiv adj adj' α.hom).app N)).homFromEquiv ∘ N_D.map ∘
        fun γ : N ⟶ Y ↦ G.map γ ≫ ε := by
    funext γ
    have hβ := (mateEquiv adj adj' α.hom).naturality γ
    dsimp at hβ ⊢
    rw [← Functor.map_comp_assoc, Category.assoc, e.hom_inv_id, Category.comp_id,
      Iso.homFromEquiv_apply, asIso_inv, IsIso.eq_inv_comp, ← reassoc_of% hβ,
      IsIso.hom_inv_id_assoc, Functor.map_comp]
  exact (Function.Bijective.of_comp_iff _ (e.homToEquiv.bijective.comp hC)).mp
    (h ▸ (Equiv.bijective _).comp (hD.comp hε))

/-- **Transport of nondegenerate traces.** Let `τ : G X ⟶ I` be a trace and
`ε : G (X ⊗ F L) ⟶ I ⊗ L` a map whose composite with the projection map of `adj` is `τ ⊗ L`. If
the base change map `β` (the mate of `α`) is invertible at `X` and at `X ⊗ F L`, there is a map
`ε'` whose composite with the projection map of `adj'` at `(N_C X, N_D L)` is
`(β_X⁻¹ ≫ N_D τ) ⊗ N_D L`, and which is a representing pair at `N_C N` whenever `ε` is one at
`N`, `β` is invertible at `N`, `N_C` is bijective on morphisms `N ⟶ X ⊗ F L` and `N_D` is
bijective on morphisms `G N ⟶ I ⊗ L`. -/
lemma exists_rightAdjointProjectionMap_comp_eq_and_bijective
    (H : ComparisonCompatible α φ φ' m_C m_D) (X : C) {I : D} (τ : G.obj X ⟶ I) (L : D)
    (ε : G.obj ((T_C.obj X).obj (F.obj L)) ⟶ (T_D.obj I).obj L)
    (hε : ((adj.rightAdjointProjectionMap φ).app X).app L ≫ ε = (T_D.map τ).app L)
    [IsIso ((mateEquiv adj adj' α.hom).app X)]
    [IsIso ((mateEquiv adj adj' α.hom).app ((T_C.obj X).obj (F.obj L)))] :
    ∃ ε' : G'.obj ((T_C'.obj (N_C.obj X)).obj (F'.obj (N_D.obj L))) ⟶
        (T_D'.obj (N_D.obj I)).obj (N_D.obj L),
      ((adj'.rightAdjointProjectionMap φ').app (N_C.obj X)).app (N_D.obj L) ≫ ε' =
          (T_D'.map (inv ((mateEquiv adj adj' α.hom).app X) ≫ N_D.map τ)).app (N_D.obj L) ∧
        ∀ N : C, IsIso ((mateEquiv adj adj' α.hom).app N) →
          Function.Bijective (N_C.map : (N ⟶ (T_C.obj X).obj (F.obj L)) → _) →
          Function.Bijective (N_D.map : (G.obj N ⟶ (T_D.obj I).obj L) → _) →
          (Function.Bijective fun γ : N ⟶ (T_C.obj X).obj (F.obj L) ↦ G.map γ ≫ ε) →
          Function.Bijective
            fun γ : N_C.obj N ⟶ (T_C'.obj (N_C.obj X)).obj (F'.obj (N_D.obj L)) ↦
              G'.map γ ≫ ε' := by
  let e : N_C.obj ((T_C.obj X).obj (F.obj L)) ≅ (T_C'.obj (N_C.obj X)).obj (F'.obj (N_D.obj L)) :=
    (m_C.app X).app (F.obj L) ≪≫ (T_C'.obj (N_C.obj X)).mapIso (α.symm.app L)
  refine ⟨G'.map e.inv ≫ inv ((mateEquiv adj adj' α.hom).app ((T_C.obj X).obj (F.obj L))) ≫
    N_D.map ε ≫ (m_D.hom.app I).app L,
    rightAdjointProjectionMap_comp_map_comp_inv_mateEquiv_comp_map adj adj' α H X τ L ε hε,
    fun N _ hC hD h ↦ ?_⟩
  have hB := bijective_map_comp_inv_mateEquiv_comp_map adj adj' α (N := N)
    (Y := (T_C.obj X).obj (F.obj L)) ε e h hC hD
  have hf : (fun γ : N_C.obj N ⟶ (T_C'.obj (N_C.obj X)).obj (F'.obj (N_D.obj L)) ↦
      G'.map γ ≫ G'.map e.inv ≫
        inv ((mateEquiv adj adj' α.hom).app ((T_C.obj X).obj (F.obj L))) ≫
          N_D.map ε ≫ (m_D.hom.app I).app L) =
      ((m_D.app I).app L).homToEquiv ∘ fun γ ↦ G'.map γ ≫ G'.map e.inv ≫
        inv ((mateEquiv adj adj' α.hom).app ((T_C.obj X).obj (F.obj L))) ≫ N_D.map ε := by
    funext γ
    simp
  rw [hf]
  exact (Equiv.bijective _).comp hB


/-- **Transport of nondegenerate traces along two squares.** The composite of two applications
of `CategoryTheory.Adjunction.exists_rightAdjointProjectionMap_comp_eq_and_bijective`, along
`N_D, N_C` and then along `N_D', N_C'`. -/
lemma exists_rightAdjointProjectionMap_comp_eq_and_bijective₂
    {C'' D'' : Type*} [Category* C''] [Category* D''] {F'' : D'' ⥤ C''} {G'' : C'' ⥤ D''}
    (adj'' : F'' ⊣ G'') {N_D' : D' ⥤ D''} {N_C' : C' ⥤ C''} (α' : N_D' ⋙ F'' ≅ F' ⋙ N_C')
    {T_C'' : C'' ⥤ C'' ⥤ C''} {T_D'' : D'' ⥤ D'' ⥤ D''}
    {φ'' : (postcompose₂.obj F'').obj T_D'' ⟶
      (((whiskeringLeft₂ C'').obj F'').obj F'').obj T_C''}
    {m_C' : (postcompose₂.obj N_C').obj T_C' ≅
      (((whiskeringLeft₂ C'').obj N_C').obj N_C').obj T_C''}
    {m_D' : (postcompose₂.obj N_D').obj T_D' ≅
      (((whiskeringLeft₂ D'').obj N_D').obj N_D').obj T_D''}
    (H : ComparisonCompatible α φ φ' m_C m_D) (H' : ComparisonCompatible α' φ' φ'' m_C' m_D')
    (X : C) {I : D} (τ : G.obj X ⟶ I) (L : D)
    (ε : G.obj ((T_C.obj X).obj (F.obj L)) ⟶ (T_D.obj I).obj L)
    (hε : ((adj.rightAdjointProjectionMap φ).app X).app L ≫ ε = (T_D.map τ).app L)
    (hβ₁ : IsIso ((mateEquiv adj adj' α.hom).app X))
    (hβ₂ : IsIso ((mateEquiv adj adj' α.hom).app ((T_C.obj X).obj (F.obj L))))
    (hβ₃ : IsIso ((mateEquiv adj' adj'' α'.hom).app (N_C.obj X)))
    (hβ₄ : IsIso ((mateEquiv adj' adj'' α'.hom).app
      ((T_C'.obj (N_C.obj X)).obj (F'.obj (N_D.obj L))))) :
    ∃ ε'' : G''.obj ((T_C''.obj (N_C'.obj (N_C.obj X))).obj (F''.obj (N_D'.obj (N_D.obj L)))) ⟶
        (T_D''.obj (N_D'.obj (N_D.obj I))).obj (N_D'.obj (N_D.obj L)),
      ((adj''.rightAdjointProjectionMap φ'').app (N_C'.obj (N_C.obj X))).app
          (N_D'.obj (N_D.obj L)) ≫ ε'' =
        (T_D''.map (inv ((mateEquiv adj' adj'' α'.hom).app (N_C.obj X)) ≫
          N_D'.map (inv ((mateEquiv adj adj' α.hom).app X) ≫ N_D.map τ))).app
          (N_D'.obj (N_D.obj L)) ∧
      ∀ N : C, IsIso ((mateEquiv adj adj' α.hom).app N) →
        IsIso ((mateEquiv adj' adj'' α'.hom).app (N_C.obj N)) →
        Function.Bijective (N_C.map : (N ⟶ (T_C.obj X).obj (F.obj L)) → _) →
        Function.Bijective (N_D.map : (G.obj N ⟶ (T_D.obj I).obj L) → _) →
        Function.Bijective (N_C'.map :
          (N_C.obj N ⟶ (T_C'.obj (N_C.obj X)).obj (F'.obj (N_D.obj L))) → _) →
        Function.Bijective (N_D'.map :
          (G'.obj (N_C.obj N) ⟶ (T_D'.obj (N_D.obj I)).obj (N_D.obj L)) → _) →
        (Function.Bijective fun γ : N ⟶ (T_C.obj X).obj (F.obj L) ↦ G.map γ ≫ ε) →
        Function.Bijective fun γ : N_C'.obj (N_C.obj N) ⟶
            (T_C''.obj (N_C'.obj (N_C.obj X))).obj (F''.obj (N_D'.obj (N_D.obj L))) ↦
          G''.map γ ≫ ε'' := by
  obtain ⟨ε', hε', h₁⟩ :=
    exists_rightAdjointProjectionMap_comp_eq_and_bijective adj adj' α H X τ L ε hε
  obtain ⟨ε'', hε'', h₂⟩ :=
    exists_rightAdjointProjectionMap_comp_eq_and_bijective adj' adj'' α' H' (N_C.obj X) _
      (N_D.obj L) ε' hε'
  exact ⟨ε'', hε'', fun N hβ hβ' hC hD hC' hD' h ↦
    h₂ (N_C.obj N) hβ' hC' hD' (h₁ N hβ hC hD h)⟩


/-- **Moving a trace counit along isomorphisms.** Let `ε` be a map whose composite with the
projection map of `adj` at `(X, L)` is `τ ⊗ L`, for a trace `τ : G X ⟶ I`. For isomorphisms
`X ≅ X'`, `L ≅ L'` and `I ≅ I'` there are a trace `t : G X' ⟶ I'` and a map `r` whose composite
with the projection map at `(X', L')` is `t ⊗ L'`, such that `γ ↦ G γ ≫ r` is a bijection on
morphisms `N' ⟶ X' ⊗ F L'` whenever `γ ↦ G γ ≫ ε` is one on morphisms `N ⟶ X ⊗ F L`, for
`N' ≅ N`. -/
lemma exists_rightAdjointProjectionMap_comp_eq_of_iso {X X' : C} (eX : X ≅ X') {L L' : D}
    (eL : L ≅ L') {I I' : D} (eI : I ≅ I') (τ : G.obj X ⟶ I)
    (ε : G.obj ((T_C.obj X).obj (F.obj L)) ⟶ (T_D.obj I).obj L)
    (hε : ((adj.rightAdjointProjectionMap φ).app X).app L ≫ ε = (T_D.map τ).app L) :
    ∃ (t : G.obj X' ⟶ I') (r : G.obj ((T_C.obj X').obj (F.obj L')) ⟶ (T_D.obj I').obj L'),
      ((adj.rightAdjointProjectionMap φ).app X').app L' ≫ r = (T_D.map t).app L' ∧
      ∀ {N N' : C}, (N' ≅ N) →
        (Function.Bijective fun γ : N ⟶ (T_C.obj X).obj (F.obj L) ↦ G.map γ ≫ ε) →
        Function.Bijective fun γ : N' ⟶ (T_C.obj X').obj (F.obj L') ↦ G.map γ ≫ r := by
  let ρ : (T_C.obj X).obj (F.obj L) ≅ (T_C.obj X').obj (F.obj L') :=
    (T_C.mapIso eX).app _ ≪≫ (T_C.obj X').mapIso (F.mapIso eL)
  let ι : (T_D.obj I).obj L ≅ (T_D.obj I').obj L' :=
    (T_D.mapIso eI).app L ≪≫ (T_D.obj I').mapIso eL
  refine ⟨G.map eX.inv ≫ τ ≫ eI.hom, G.map ρ.inv ≫ ε ≫ ι.hom, ?_,
    fun σ h ↦ G.bijective_map_comp_of_iso σ ρ.symm ι _ ε (by simp) h⟩
  have hn : ((adj.rightAdjointProjectionMap φ).app X).app L ≫ G.map ρ.hom =
      (T_D.map (G.map eX.hom)).app L ≫ (T_D.obj (G.obj X')).map eL.hom ≫
        ((adj.rightAdjointProjectionMap φ).app X').app L' := by
    have h₁ := NatTrans.congr_app ((adj.rightAdjointProjectionMap φ).naturality eX.hom) L
    have h₂ := ((adj.rightAdjointProjectionMap φ).app X').naturality eL.hom
    dsimp at h₁ h₂
    simp only [ρ, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
      reassoc_of% h₁, h₂]
  rw [← cancel_epi ((T_D.map (G.map eX.hom)).app L ≫ (T_D.obj (G.obj X')).map eL.hom)]
  simp only [Category.assoc]
  rw [← reassoc_of% hn]
  simp only [ι, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, ← G.map_comp_assoc,
    Iso.hom_inv_id, G.map_id, Category.id_comp, reassoc_of% hε]
  rw [NatTrans.naturality, ← NatTrans.comp_app_assoc (T_D.map (G.map eX.hom)), ← T_D.map_comp,
    ← G.map_comp_assoc,
    eX.hom_inv_id, G.map_id, Category.id_comp, T_D.map_comp, NatTrans.comp_app, Category.assoc]

end TraceCounit


section Monoidal

open MonoidalCategory

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]

/-- Let `F ⊣ G` be an adjunction whose counit at `K` is a trace counit
`F (G K) ≅ F Y ⟶ F T ⊗ K ⟶ 𝟙 ⊗ K ≅ K`, built from the inverse of a map `π : F T ⊗ K ⟶ F Y`, a
trace `t₀ : F T ⟶ 𝟙` and the left unitor. If `π` corresponds to `π' : F' T ⊗ K ⟶ F' Y` under an
isomorphism `ρ : F ≅ F'` and `t₀` is `ρ` followed by `t : F' T ⟶ 𝟙`, then
`γ ↦ F' γ ≫ π'⁻¹ ≫ (t ▷ K)` is a bijection on morphisms `N ⟶ Y`. -/
lemma bijective_map_comp_inv_comp_whiskerRight_of_counit_eq {F F' : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) (ρ : F ≅ F') {T Y : C} {K : D} (e : G.obj K ≅ Y)
    (π : F.obj T ⊗ K ⟶ F.obj Y) [hπ₀ : IsIso π] (π' : F'.obj T ⊗ K ⟶ F'.obj Y)
    [hπ'₀ : IsIso π']
    (hπ : π ≫ ρ.hom.app Y = ρ.hom.app T ▷ K ≫ π') {t₀ : F.obj T ⟶ 𝟙_ D} (t : F'.obj T ⟶ 𝟙_ D)
    (ht : t₀ = ρ.hom.app T ≫ t)
    (hε : adj.counit.app K = F.map e.hom ≫ inv π ≫ t₀ ▷ K ≫ (λ_ K).hom)
    (N : C) :
    Function.Bijective fun γ : N ⟶ Y ↦ F'.map γ ≫ inv π' ≫ t ▷ K := by
  have h : (fun γ : N ⟶ Y ↦ F'.map γ ≫ inv π' ≫ t ▷ K) =
      (Iso.homCongr (ρ.app N) (λ_ K).symm) ∘ (adj.homEquiv N K).symm ∘ e.symm.homToEquiv := by
    funext γ
    have hπ' : inv π ≫ ρ.hom.app T ▷ K = ρ.hom.app Y ≫ inv π' := by
      rw [IsIso.inv_comp_eq, reassoc_of% hπ, IsIso.hom_inv_id, Category.comp_id]
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.homToEquiv_apply, Iso.symm_hom,
      homEquiv_counit, hε, ht, Iso.app_inv, Iso.symm_hom, comp_whiskerRight, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← F.map_comp_assoc, Iso.inv_hom_id, reassoc_of% hπ']
    rw [← ρ.inv.naturality_assoc, Iso.inv_hom_id_app_assoc]
  rw [h]
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp (Equiv.bijective _))

end Monoidal

end CategoryTheory.Adjunction
