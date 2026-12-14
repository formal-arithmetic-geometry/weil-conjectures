/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.AdjunctionTranspose
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsTransitionMonoidal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRingsMonoidal
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransitionTateSheafTranspose

/-!
# The transposed sheaf transition is monoidal

Let `Λ_m = 𝒪_E ⧸ ℓᵐ`, `Φ_m` the finite-coefficient comparison `finiteCoefficientModEquivalence`,
`Ep = Λ_n ⊗_{Λ_{n+1}} -` and `Res` its right adjoint on pro-étale sheaves. The transposed sheaf
transition `σ_T : Ep Φ_{n+1}(Λ_{n+1} ⊗ T) ⟶ Φ_n(Λ_n ⊗ T)` of
`etaleReductionTateTwistObjectCompatible_of_monoidal` is the transpose under `Ep ⊣ Res` of
`τ_T = Φ_{n+1}(t_T) ≫ c_{Λ_n ⊗ T}`, where `t : Λ_{n+1} ⊗ - ⟶ ψ^*(Λ_n ⊗ -)` is the transition of
extensions of scalars and `c : Φ_{n+1} ψ^* ≅ Res Φ_n` the change of rings
`finiteCoefficientModEquivalenceComapIso`. Both are monoidal
(`Mod.extendScalarsTransition_app_tensor`,
`map_μ_comap_comp_finiteCoefficientModEquivalenceComapIso_hom_app`), and the adjunction
`Ep ⊣ Res` is monoidal, hence `σ` is compatible with the tensor products
(`sheafTransitionTranspose_tensor`): this is the hypothesis `hσ₂` of
`etaleReductionTateTwistObjectCompatible_of_monoidal`.

The argument is first carried out with all the functors abstract
(`Adjunction.map_comp_counit_app_tensor_of_lax`, `Adjunction.map_comp_counit_app_unit_of_lax`).
-/

@[expose] public section

universe u

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {𝓜 𝓜₁ 𝓜₀ 𝒮₁ 𝒮₀ : Type*} [Category* 𝓜] [MonoidalCategory 𝓜] [Category* 𝓜₁]
  [MonoidalCategory 𝓜₁] [Category* 𝓜₀] [MonoidalCategory 𝓜₀] [Category* 𝒮₁]
  [MonoidalCategory 𝒮₁] [Category* 𝒮₀] [MonoidalCategory 𝒮₀]
  {ext₁ : 𝓜 ⥤ 𝓜₁} {ext₀ : 𝓜 ⥤ 𝓜₀} {c : 𝓜₀ ⥤ 𝓜₁} {Φ₁ : 𝓜₁ ⥤ 𝒮₁} {Φ₀ : 𝓜₀ ⥤ 𝒮₀}
  {Ep : 𝒮₁ ⥤ 𝒮₀} {Res : 𝒮₀ ⥤ 𝒮₁} (adj : Ep ⊣ Res)
  [ext₁.Monoidal] [ext₀.Monoidal] [c.LaxMonoidal] [Ep.OplaxMonoidal] [Res.LaxMonoidal]
  [adj.IsMonoidal] (tr : ext₁ ⟶ ext₀ ⋙ c) (cI : c ⋙ Φ₁ ⟶ Φ₀ ⋙ Res)

/-- Let `σ_T` be the transpose under a monoidal adjunction `Ep ⊣ Res` of
`Φ₁(t_T) ≫ c_{ext₀ T} : Φ₁(ext₁ T) ⟶ Res Φ₀(ext₀ T)`. If `t` and `c` are compatible with the
tensor products, for the tensor isomorphisms `tΦ₁`, `tΦ₀` of `Φ₁`, `Φ₀`, then so is `σ`. -/
theorem map_comp_counit_app_tensor_of_lax
    (tΦ₁ : ∀ A B : 𝓜₁, Φ₁.obj (A ⊗ B) ≅ Φ₁.obj A ⊗ Φ₁.obj B)
    (tΦ₀ : ∀ A B : 𝓜₀, Φ₀.obj (A ⊗ B) ≅ Φ₀.obj A ⊗ Φ₀.obj B)
    (htΦ₁ : ∀ {A A' B B' : 𝓜₁} (f : A ⟶ A') (g : B ⟶ B'),
      Φ₁.map (f ⊗ₘ g) ≫ (tΦ₁ A' B').hom = (tΦ₁ A B).hom ≫ (Φ₁.map f ⊗ₘ Φ₁.map g)) (A B : 𝓜)
    (htr : tr.app (A ⊗ B) = δ ext₁ A B ≫ (tr.app A ⊗ₘ tr.app B) ≫ μ c _ _ ≫ c.map (μ ext₀ A B))
    (hcI : Φ₁.map (μ c (ext₀.obj A) (ext₀.obj B)) ≫ cI.app (ext₀.obj A ⊗ ext₀.obj B) =
      (tΦ₁ _ _).hom ≫ (cI.app (ext₀.obj A) ⊗ₘ cI.app (ext₀.obj B)) ≫ μ Res _ _ ≫
        Res.map (tΦ₀ _ _).inv) :
    Ep.map (Φ₁.map (tr.app (A ⊗ B)) ≫ cI.app (ext₀.obj (A ⊗ B))) ≫
        adj.counit.app (Φ₀.obj (ext₀.obj (A ⊗ B))) =
      Ep.map (Φ₁.map (δ ext₁ A B) ≫ (tΦ₁ _ _).hom) ≫ δ Ep _ _ ≫
        ((Ep.map (Φ₁.map (tr.app A) ≫ cI.app (ext₀.obj A)) ≫ adj.counit.app _) ⊗ₘ
          (Ep.map (Φ₁.map (tr.app B) ≫ cI.app (ext₀.obj B)) ≫ adj.counit.app _)) ≫
        (tΦ₀ _ _).inv ≫ Φ₀.map (μ ext₀ A B) := by
  have e : Ep.map (tΦ₁ _ _).hom ≫ δ Ep _ _ ≫
      ((Ep.map (Φ₁.map (tr.app A) ≫ cI.app (ext₀.obj A)) ≫ adj.counit.app _) ⊗ₘ
        (Ep.map (Φ₁.map (tr.app B) ≫ cI.app (ext₀.obj B)) ≫ adj.counit.app _)) =
      Ep.map (Φ₁.map (tr.app A ⊗ₘ tr.app B) ≫ (tΦ₁ _ _).hom ≫
        (cI.app (ext₀.obj A) ⊗ₘ cI.app (ext₀.obj B)) ≫ μ Res _ _) ≫ adj.counit.app _ := by
    rw [← adj.map_tensorHom_μ_comp_counit_app_tensor, ← Ep.map_comp_assoc, reassoc_of% htΦ₁,
      ← tensorHom_comp_tensorHom, assoc]
  have hn := cI.naturality (μ ext₀ A B)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  have k : Φ₁.map (tr.app (A ⊗ B)) ≫ cI.app (ext₀.obj (A ⊗ B)) =
      Φ₁.map (δ ext₁ A B) ≫ Φ₁.map (tr.app A ⊗ₘ tr.app B) ≫ (tΦ₁ _ _).hom ≫
        (cI.app (ext₀.obj A) ⊗ₘ cI.app (ext₀.obj B)) ≫ μ Res _ _ ≫
        Res.map ((tΦ₀ _ _).inv ≫ Φ₀.map (μ ext₀ A B)) := by
    rw [htr]
    simp only [Functor.map_comp, assoc]
    rw [hn, reassoc_of% hcI]
    rfl
  rw [k, Ep.map_comp (Φ₁.map (δ ext₁ A B)) (tΦ₁ _ _).hom, assoc, reassoc_of% e]
  simp only [Functor.map_comp, assoc]
  erw [adj.counit_naturality, adj.counit_naturality_assoc]
  rfl

/-- The unit version of `map_comp_counit_app_tensor_of_lax`. -/
theorem map_comp_counit_app_unit_of_lax (uΦ₁ : Φ₁.obj (𝟙_ 𝓜₁) ≅ 𝟙_ 𝒮₁)
    (uΦ₀ : Φ₀.obj (𝟙_ 𝓜₀) ≅ 𝟙_ 𝒮₀)
    (htr : tr.app (𝟙_ 𝓜) = η ext₁ ≫ ε c ≫ c.map (ε ext₀))
    (hcI : Φ₁.map (ε c) ≫ cI.app (𝟙_ 𝓜₀) = uΦ₁.hom ≫ ε Res ≫ Res.map uΦ₀.inv) :
    Ep.map (Φ₁.map (tr.app (𝟙_ 𝓜)) ≫ cI.app (ext₀.obj (𝟙_ 𝓜))) ≫
        adj.counit.app (Φ₀.obj (ext₀.obj (𝟙_ 𝓜))) =
      Ep.map (Φ₁.map (η ext₁) ≫ uΦ₁.hom) ≫ η Ep ≫ uΦ₀.inv ≫ Φ₀.map (ε ext₀) := by
  have hn := cI.naturality (ε ext₀)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  have k : Φ₁.map (tr.app (𝟙_ 𝓜)) ≫ cI.app (ext₀.obj (𝟙_ 𝓜)) =
      Φ₁.map (η ext₁) ≫ uΦ₁.hom ≫ ε Res ≫ Res.map (uΦ₀.inv ≫ Φ₀.map (ε ext₀)) := by
    rw [htr]
    simp only [Functor.map_comp, assoc]
    rw [hn, reassoc_of% hcI]
  rw [k]
  simp only [Functor.map_comp, assoc]
  erw [adj.counit_naturality, adj.counit_naturality_assoc, adj.map_ε_comp_counit_app_unit_assoc]

end CategoryTheory.Adjunction
