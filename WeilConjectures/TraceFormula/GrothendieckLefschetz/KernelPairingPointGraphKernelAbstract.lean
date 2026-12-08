/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Abstract coherence for the pulled back kernel point of a graph on the point

An abstract statement, about monoidal functors between monoidal categories, used to compute the
pull back of the kernel point of a graph on the point followed by the transpose of the Künneth
map to the point
(`WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairingPointGraphKernel`).
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.MonoidalCategory

variable {CQ : Type u₁} [Category.{v₁} CQ] [MonoidalCategory CQ]
  {CP : Type u₂} [Category.{v₂} CP] [MonoidalCategory CP]
  {CS : Type u₃} [Category.{v₃} CS] [MonoidalCategory CS]
  {CX : Type u₄} [Category.{v₄} CX] [MonoidalCategory CX]

/-- The core of `map_kernel_comp_homEquiv_symm_eq`: the image of `θ` under `Lq ≅ Lc Lδ` followed
by the comonoidal structure of `Lq` and the comparisons `γᵢ` is the image of `k` under
`Lc ≅ Lp₁ La`. -/
theorem map_kernel_comp_δ_comp_tensorHom_eq
    (Lq : CQ ⥤ CP) [Lq.Monoidal] (Lδ : CQ ⥤ CS) [Lδ.Monoidal] (Lc : CS ⥤ CP) [Lc.Monoidal]
    (Lπ₁ Lπ₂ : CS ⥤ CQ) (La : CS ⥤ CX) [La.Monoidal] (Lp₁ Lp₂ : CX ⥤ CP) [Lp₁.Monoidal]
    (Φ : Lq ≅ Lδ ⋙ Lc) (Ψ : Lc ≅ La ⋙ Lp₁) (sq : La ⋙ Lp₁ ≅ La ⋙ Lp₂)
    {L D : CS} (θ : 𝟙_ CQ ⟶ Lπ₁.obj L ⊗ Lπ₂.obj D) (k : 𝟙_ CS ⟶ L ⊗ D)
    (uq : Lq.obj (𝟙_ CQ) ⟶ 𝟙_ CP) (uδ : Lδ.obj (𝟙_ CQ) ⟶ 𝟙_ CS)
    (σ₁ : Lδ.obj (Lπ₁.obj L) ⟶ L) (σ₂ : Lδ.obj (Lπ₂.obj D) ⟶ D)
    (γ₁ : Lq.obj (Lπ₁.obj L) ⟶ Lp₁.obj (La.obj L)) (γ₂ : Lq.obj (Lπ₂.obj D) ⟶ Lp₂.obj (La.obj D))
    (hk : Lδ.map θ ≫ δ Lδ _ _ ≫ (σ₁ ⊗ₘ σ₂) = uδ ≫ k)
    (hΦ : ∀ A B : CQ, δ Lq A B ≫ (Φ.hom.app A ⊗ₘ Φ.hom.app B) =
      Φ.hom.app (A ⊗ B) ≫ Lc.map (δ Lδ A B) ≫ δ Lc _ _)
    (hΨ : ∀ A B : CS, δ Lc A B ≫ (Ψ.hom.app A ⊗ₘ Ψ.hom.app B) =
      Ψ.hom.app (A ⊗ B) ≫ Lp₁.map (δ La A B) ≫ δ Lp₁ _ _)
    (hu : Φ.hom.app _ ≫ Lc.map uδ ≫ Ψ.hom.app _ = uq ≫ ε Lp₁ ≫ Lp₁.map (ε La))
    (h₁ : Φ.inv.app (Lπ₁.obj L) ≫ γ₁ = Lc.map σ₁ ≫ Ψ.hom.app L)
    (h₂ : Φ.inv.app (Lπ₂.obj D) ≫ γ₂ = Lc.map σ₂ ≫ Ψ.hom.app D ≫ (sq.app D).hom) :
    Lq.map θ ≫ δ Lq _ _ ≫ (γ₁ ⊗ₘ γ₂) =
      uq ≫ ε Lp₁ ≫ Lp₁.map (ε La ≫ La.map k ≫ δ La _ _) ≫ δ Lp₁ _ _ ≫
        _ ◁ (sq.app D).hom := by
  have e₁ : γ₁ ⊗ₘ γ₂ = (Φ.hom.app _ ⊗ₘ Φ.hom.app _) ≫
      ((Φ.inv.app _ ≫ γ₁) ⊗ₘ (Φ.inv.app _ ≫ γ₂)) := by
    rw [tensorHom_comp_tensorHom, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
  have e₂ : (Lc.map σ₁ ≫ Ψ.hom.app L) ⊗ₘ (Lc.map σ₂ ≫ Ψ.hom.app D ≫ (sq.app D).hom) =
      (Lc.map σ₁ ⊗ₘ Lc.map σ₂) ≫ (Ψ.hom.app L ⊗ₘ Ψ.hom.app D) ≫ _ ◁ (sq.app D).hom := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e₃ : δ Lc _ _ ≫ (Lc.map σ₁ ⊗ₘ Lc.map σ₂) = Lc.map (σ₁ ⊗ₘ σ₂) ≫ δ Lc _ _ :=
    δ_natural Lc σ₁ σ₂
  have hθ := Φ.hom.naturality θ
  have hkΨ := Ψ.hom.naturality k
  simp only [Functor.comp_map] at hθ hkΨ
  rw [e₁, reassoc_of% (hΦ _ _), reassoc_of% hθ, h₁, h₂, e₂, reassoc_of% e₃, reassoc_of% (hΨ _ _)]
  simp only [← Functor.map_comp_assoc, hk]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hkΨ, reassoc_of% hu]
  rfl

/-- **The pulled back kernel point of a graph on the point**, abstractly. Let `Lq ⊣ Rq`,
`La ⊣ Ra` be adjunctions, `Lq ≅ Lc Lδ`, `Lc ≅ Lp₁ La` monoidal isomorphisms, and `ρ` a map whose
transpose is `Lq` of `I ⊠ ex` followed by the comonoidal structure of `Lq` and the
comparisons `Lq Lπᵢ ≅ Lcᵢ ≅ Lpᵢ La` followed by the counits. If `θ` restricts along `Lδ` to `k`,
then `Lq θ` followed by the transpose of `ρ` is the image of `k` under `Lp₁ La`, followed by the
counits. -/
theorem map_kernel_comp_homEquiv_symm_eq
    (Lq : CQ ⥤ CP) [Lq.Monoidal] (Rq : CP ⥤ CQ) (adjq : Lq ⊣ Rq)
    (Lδ : CQ ⥤ CS) [Lδ.Monoidal] (Lc : CS ⥤ CP) [Lc.Monoidal]
    (Lπ₁ Lπ₂ : CS ⥤ CQ) (La : CS ⥤ CX) [La.Monoidal] (Ra : CX ⥤ CS) (adja : La ⊣ Ra)
    (Lp₁ : CX ⥤ CP) [Lp₁.Monoidal] (Lp₂ : CX ⥤ CP) (Lc₁ Lc₂ : CS ⥤ CP)
    (κ₁ : Lc₁ ≅ Lπ₁ ⋙ Lq) (κ₂ : Lc₂ ≅ Lπ₂ ⋙ Lq) (ν₁ : Lc₁ ≅ La ⋙ Lp₁) (ν₂ : Lc₂ ≅ La ⋙ Lp₂)
    (Φ : Lq ≅ Lδ ⋙ Lc) (Ψ : Lc ≅ La ⋙ Lp₁) (sq : La ⋙ Lp₁ ≅ La ⋙ Lp₂)
    {L D : CS} {K DK : CX} (I : L ⟶ Ra.obj K) (ex : D ⟶ Ra.obj DK)
    (θ : 𝟙_ CQ ⟶ Lπ₁.obj L ⊗ Lπ₂.obj D) (k : 𝟙_ CS ⟶ L ⊗ D)
    (uq : Lq.obj (𝟙_ CQ) ⟶ 𝟙_ CP) (uδ : Lδ.obj (𝟙_ CQ) ⟶ 𝟙_ CS)
    (σ₁ : Lδ.obj (Lπ₁.obj L) ⟶ L) (σ₂ : Lδ.obj (Lπ₂.obj D) ⟶ D)
    (ρ : Lπ₁.obj L ⊗ Lπ₂.obj D ⟶ Rq.obj (Lp₁.obj K ⊗ Lp₂.obj DK))
    (hρ : (adjq.homEquiv _ _).symm ρ =
      Lq.map (Lπ₁.map I ▷ Lπ₂.obj D ≫ Lπ₁.obj (Ra.obj K) ◁ Lπ₂.map ex) ≫ δ Lq _ _ ≫
        (κ₁.inv.app _ ≫ ν₁.hom.app _ ≫ Lp₁.map (adja.counit.app K)) ▷ _ ≫
        _ ◁ (κ₂.inv.app _ ≫ ν₂.hom.app _ ≫ Lp₂.map (adja.counit.app DK)))
    (hk : Lδ.map θ ≫ δ Lδ _ _ ≫ (σ₁ ⊗ₘ σ₂) = uδ ≫ k)
    (hΦ : ∀ A B : CQ, δ Lq A B ≫ (Φ.hom.app A ⊗ₘ Φ.hom.app B) =
      Φ.hom.app (A ⊗ B) ≫ Lc.map (δ Lδ A B) ≫ δ Lc _ _)
    (hΨ : ∀ A B : CS, δ Lc A B ≫ (Ψ.hom.app A ⊗ₘ Ψ.hom.app B) =
      Ψ.hom.app (A ⊗ B) ≫ Lp₁.map (δ La A B) ≫ δ Lp₁ _ _)
    (hu : Φ.hom.app _ ≫ Lc.map uδ ≫ Ψ.hom.app _ = uq ≫ ε Lp₁ ≫ Lp₁.map (ε La))
    (h₁ : Φ.inv.app (Lπ₁.obj L) ≫ κ₁.inv.app L ≫ ν₁.hom.app L = Lc.map σ₁ ≫ Ψ.hom.app L)
    (h₂ : Φ.inv.app (Lπ₂.obj D) ≫ κ₂.inv.app D ≫ ν₂.hom.app D =
      Lc.map σ₂ ≫ Ψ.hom.app D ≫ (sq.app D).hom) :
    Lq.map θ ≫ (adjq.homEquiv _ _).symm ρ =
      uq ≫ ε Lp₁ ≫ Lp₁.map (ε La ≫ La.map k ≫ δ La _ _) ≫ δ Lp₁ _ _ ≫
        _ ◁ (sq.app D).hom ≫ Lp₁.map (La.map I ≫ adja.counit.app K) ▷ _ ≫
        _ ◁ Lp₂.map (La.map ex ≫ adja.counit.app DK) := by
  have core := map_kernel_comp_δ_comp_tensorHom_eq Lq Lδ Lc Lπ₁ Lπ₂ La Lp₁ Lp₂ Φ Ψ sq θ k uq uδ
    σ₁ σ₂ (κ₁.inv.app L ≫ ν₁.hom.app L) (κ₂.inv.app D ≫ ν₂.hom.app D) hk hΦ hΨ hu h₁ h₂
  have n₁ := κ₁.inv.naturality I
  have n₁' := ν₁.hom.naturality I
  have n₂ := κ₂.inv.naturality ex
  have n₂' := ν₂.hom.naturality ex
  simp only [Functor.comp_map] at n₁ n₁' n₂ n₂'
  have e : Lq.map (Lπ₁.map I ▷ Lπ₂.obj D ≫ Lπ₁.obj (Ra.obj K) ◁ Lπ₂.map ex) ≫ δ Lq _ _ =
      δ Lq _ _ ≫ (Lq.map (Lπ₁.map I) ⊗ₘ Lq.map (Lπ₂.map ex)) := by
    rw [Functor.map_comp, Category.assoc, ← δ_natural_right, ← δ_natural_left_assoc,
      tensorHom_def]
  have t : (Lq.map (Lπ₁.map I) ⊗ₘ Lq.map (Lπ₂.map ex)) ≫
      (κ₁.inv.app _ ≫ ν₁.hom.app _ ≫ Lp₁.map (adja.counit.app K)) ▷ _ ≫
      _ ◁ (κ₂.inv.app _ ≫ ν₂.hom.app _ ≫ Lp₂.map (adja.counit.app DK)) =
      ((κ₁.inv.app L ≫ ν₁.hom.app L) ⊗ₘ (κ₂.inv.app D ≫ ν₂.hom.app D)) ≫
        Lp₁.map (La.map I ≫ adja.counit.app K) ▷ _ ≫
        _ ◁ Lp₂.map (La.map ex ≫ adja.counit.app DK) := by
    rw [← tensorHom_def, ← tensorHom_def, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      reassoc_of% n₁, reassoc_of% n₁', reassoc_of% n₂, reassoc_of% n₂', Functor.map_comp,
      Functor.map_comp]
    simp only [Category.assoc]
  rw [hρ, ← Category.assoc (Lq.map θ), ← Functor.map_comp, Functor.map_comp, Category.assoc,
    reassoc_of% e, t, reassoc_of% core]

end CategoryTheory.MonoidalCategory
