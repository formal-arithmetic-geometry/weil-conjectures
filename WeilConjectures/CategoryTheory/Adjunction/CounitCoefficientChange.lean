/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Traces under a change of coefficients

Let `P ⊣ S` be an adjunction, playing the role of `Rf_! ⊣ f^!` for a morphism `f : X ⟶ Y`
with coefficients in `Λ`, and `γ : T ⟶ S K` a morphism, playing the role of the purity map
`γ_f(K) : f^* K(d)[2d] ⟶ f^! K`. The *trace* attached to `γ` is the composite
`P T ⟶ P S K ⟶ K` of `P γ` and the counit.

Let `Ψ_X`, `Ψ_Y` be a change of coefficients `Λ → Λ'`, commuting with `P` through
`ψ : P ⋙ Ψ_Y ≅ Ψ_X ⋙ P'`, and let `v : Ψ_X (S K) ⟶ S' (Ψ_Y K)` be a comparison carrying the
counit of `P ⊣ S` to the counit of `P' ⊣ S'`. If `v` carries `Ψ_X γ` to `γ'`, then `ψ` carries
`Ψ_Y` of the trace of `γ` to the trace of `γ'`.

## Main statements

- `CategoryTheory.Adjunction.map_map_comp_counit_app`: the trace of a purity map is compatible
  with a change of coefficients once the purity map is.
- `CategoryTheory.Adjunction.map_map_comp_counit_app_comp`: the same for a composite of two
  changes of coefficients, the comparisons of the composite being the composites of the
  comparisons; iterating, for any finite composite.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
  {P : C ⥤ D} {S : D ⥤ C} {P' : C' ⥤ D'} {S' : D' ⥤ C'}

/-- **The trace is compatible with a change of coefficients.** Let `P ⊣ S` and `P' ⊣ S'` be
adjunctions, `Ψ_X : C ⥤ C'` and `Ψ_Y : D ⥤ D'` functors with `ψ : P ⋙ Ψ_Y ≅ Ψ_X ⋙ P'`, and
`vS : Ψ_X (S K) ⟶ S' (Ψ_Y K)` carrying the counit to the counit (`hS`). If `vS` carries
`Ψ_X γ` to `γ'`, the sources being identified by `v₀` (`hγ`), then `ψ` carries `Ψ_Y` of the trace
`ε_K ∘ P γ` to the trace `ε'_{Ψ_Y K} ∘ P' γ'`, the sources being identified by `P' v₀`. -/
theorem map_map_comp_counit_app (adj : P ⊣ S) (adj' : P' ⊣ S') (ΨX : C ⥤ C') (ΨY : D ⥤ D')
    (ψ : P ⋙ ΨY ≅ ΨX ⋙ P') {K : D} {T : C} {T' : C'} (γ : T ⟶ S.obj K)
    (γ' : T' ⟶ S'.obj (ΨY.obj K)) (v₀ : ΨX.obj T ⟶ T') (vS : ΨX.obj (S.obj K) ⟶ S'.obj (ΨY.obj K))
    (hS : P'.map vS ≫ adj'.counit.app (ΨY.obj K) = ψ.inv.app _ ≫ ΨY.map (adj.counit.app K))
    (hγ : ΨX.map γ ≫ vS = v₀ ≫ γ') :
    ΨY.map (P.map γ ≫ adj.counit.app K) =
      ψ.hom.app T ≫ P'.map v₀ ≫ P'.map γ' ≫ adj'.counit.app (ΨY.obj K) := by
  have hψ := ψ.hom.naturality γ
  simp only [Functor.comp_obj, Functor.comp_map] at hψ
  rw [← P'.map_comp_assoc, ← hγ, P'.map_comp_assoc, hS, ← reassoc_of% hψ,
    Iso.hom_inv_id_app_assoc, Functor.map_comp]

variable {C'' D'' : Type*} [Category C''] [Category D''] {P'' : C'' ⥤ D''} {S'' : D'' ⥤ C''}

/-- **The trace is compatible with a composite change of coefficients.** Let
`(Ψ₁_X, Ψ₁_Y, ψ₁)` and `(Ψ₂_X, Ψ₂_Y, ψ₂)` be two successive changes of coefficients, with
comparisons `vS₁`, `vS₂` carrying counits to counits and carrying the purity maps `γ ↦ γ₁ ↦ γ₂`
to one another (identifying sources by `v₁`, `v₂`). Then the composite comparison
`Ψ₂_Y Ψ₁_Y P ≅ Ψ₂_X Ψ₁_X P''`, built from `ψ₁` and `ψ₂`, carries `Ψ₂_Y Ψ₁_Y` of the trace of `γ`
to the trace of `γ₂`, the sources being identified by `P'' (v₂ ∘ Ψ₂_X v₁)`. -/
theorem map_map_comp_counit_app_comp (adj : P ⊣ S) (adj' : P' ⊣ S') (adj'' : P'' ⊣ S'')
    (Ψ₁X : C ⥤ C') (Ψ₁Y : D ⥤ D') (Ψ₂X : C' ⥤ C'') (Ψ₂Y : D' ⥤ D'')
    (ψ₁ : P ⋙ Ψ₁Y ≅ Ψ₁X ⋙ P') (ψ₂ : P' ⋙ Ψ₂Y ≅ Ψ₂X ⋙ P'')
    {K : D} {T : C} {T₁ : C'} {T₂ : C''} (γ : T ⟶ S.obj K) (γ₁ : T₁ ⟶ S'.obj (Ψ₁Y.obj K))
    (γ₂ : T₂ ⟶ S''.obj (Ψ₂Y.obj (Ψ₁Y.obj K))) (v₁ : Ψ₁X.obj T ⟶ T₁) (v₂ : Ψ₂X.obj T₁ ⟶ T₂)
    (vS₁ : Ψ₁X.obj (S.obj K) ⟶ S'.obj (Ψ₁Y.obj K))
    (vS₂ : Ψ₂X.obj (S'.obj (Ψ₁Y.obj K)) ⟶ S''.obj (Ψ₂Y.obj (Ψ₁Y.obj K)))
    (hS₁ : P'.map vS₁ ≫ adj'.counit.app (Ψ₁Y.obj K) = ψ₁.inv.app _ ≫ Ψ₁Y.map (adj.counit.app K))
    (hS₂ : P''.map vS₂ ≫ adj''.counit.app (Ψ₂Y.obj (Ψ₁Y.obj K)) =
      ψ₂.inv.app _ ≫ Ψ₂Y.map (adj'.counit.app (Ψ₁Y.obj K)))
    (hγ₁ : Ψ₁X.map γ ≫ vS₁ = v₁ ≫ γ₁) (hγ₂ : Ψ₂X.map γ₁ ≫ vS₂ = v₂ ≫ γ₂) :
    (Ψ₁Y ⋙ Ψ₂Y).map (P.map γ ≫ adj.counit.app K) =
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerRight ψ₁ Ψ₂Y ≪≫ Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft Ψ₁X ψ₂ ≪≫ (Functor.associator _ _ _).symm).hom.app T ≫
        P''.map (Ψ₂X.map v₁ ≫ v₂) ≫ P''.map γ₂ ≫
          adj''.counit.app ((Ψ₁Y ⋙ Ψ₂Y).obj K) := by
  have h₁ := map_map_comp_counit_app adj adj' Ψ₁X Ψ₁Y ψ₁ γ γ₁ v₁ vS₁ hS₁ hγ₁
  have h₂ := map_map_comp_counit_app adj' adj'' Ψ₂X Ψ₂Y ψ₂ γ₁ γ₂ v₂ vS₂ hS₂ hγ₂
  have hψ := ψ₂.hom.naturality v₁
  simp only [Functor.comp_obj, Functor.comp_map] at hψ
  simp only [Functor.comp_map, h₁, Functor.map_comp, h₂, Iso.trans_hom,
    NatTrans.comp_app, Functor.comp_obj, Functor.associator_hom_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.associator_inv_app, Category.id_comp,
    Category.assoc]
  rw [reassoc_of% hψ]

end CategoryTheory.Adjunction
