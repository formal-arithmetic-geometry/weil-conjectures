/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Rigid.TraceZigzag
public import WeilConjectures.CategoryTheory.Monoidal.ZigzagTransport

/-!
# The trace through a twisted zigzag identity

Let `C` be a symmetric monoidal category and `V` an object with a right dual. Let
`σ : 𝟙_ C ⟶ V ⊗ D` and `P : V ⊗ D ⟶ 𝟙_ C` be such that the zigzag composite
```
V ≅ V ⊗ 𝟙 --V ◁ σ--> V ⊗ (V ⊗ D) ≅ (V ⊗ V) ⊗ D --β ▷ D--> (V ⊗ V) ⊗ D ≅ V ⊗ (V ⊗ D)
  --V ◁ P--> V ⊗ 𝟙 ≅ V
```
is an endomorphism `v` of `V` (rather than the identity, as in
`CategoryTheory.MonoidalCategory.trace_eq_of_zigzag`). Then `P ∘ σ` is the trace of `v`
(`CategoryTheory.MonoidalCategory.trace_eq_of_twistedZigzag`).

Along a monoidal functor `F : P ⥤ S`, the zigzag composite of a coevaluation transported from
`P` is computed by the transport of the pairing
(`CategoryTheory.MonoidalCategory.zigzag_eq_of_transport`), the form of
`CategoryTheory.MonoidalCategory.zigzag_of_transport` before the transported pairing is
identified. Once the transported pairing is identified, this gives the twisted zigzag identity
(`CategoryTheory.MonoidalCategory.zigzag_eq_of_transport'`, and
`CategoryTheory.MonoidalCategory.zigzag_eq_of_transport_tensor` for a coevaluation with values in
the image of a tensor product, read through the comonoidal structure of `F`).

## Implementation details

As for `CategoryTheory.MonoidalCategory.trace_eq_of_zigzag`, the pairing `P` is transposed into
`t : D ⟶ Vᘁ`; the twisted zigzag identity gives `(V ◁ t) ∘ σ = (v ▷ Vᘁ) ∘ η`, and
`P = ε ∘ β ∘ (V ◁ t)` by the symmetry of the braiding.
-/

@[expose] public section

namespace CategoryTheory.MonoidalCategory

open BraidedCategory

section Twisted

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  (hsymm : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _)
  {V D : C} [HasRightDual V]

include hsymm in
/-- The coevaluation `σ` followed by the transpose of the pairing `P` is the twisted
coevaluation `(v ▷ Vᘁ) ∘ η` when the zigzag composite of `σ` and `P` is `v`. -/
lemma comp_whiskerLeft_pairingTranspose_of_twisted (σ : 𝟙_ C ⟶ V ⊗ D) (P : V ⊗ D ⟶ 𝟙_ C)
    (v : V ⟶ V)
    (hZ : (ρ_ V).inv ≫ V ◁ σ ≫ (α_ V V D).inv ≫ (β_ V V).hom ▷ D ≫ (α_ V V D).hom ≫ V ◁ P ≫
      (ρ_ V).hom = v) :
    σ ≫ V ◁ pairingTranspose P = η_ V Vᘁ ≫ v ▷ Vᘁ := by
  have h₄ : (β_ (V ⊗ D) V).hom ≫ (α_ V V D).inv ≫ (β_ V V).hom ▷ D =
      (α_ V D V).hom ≫ V ◁ (β_ D V).hom ≫ (α_ V V D).inv := by
    rw [← cancel_epi (α_ V D V).inv, reassoc_of% (BraidedCategory.hexagon_reverse V D V)]
    simp only [← comp_whiskerRight, hsymm, MonoidalCategory.id_whiskerRight, Category.comp_id,
      Iso.inv_hom_id_assoc]
  have hσ : V ◁ σ ≫ (α_ V V D).inv ≫ (β_ V V).hom ▷ D =
      (ρ_ V).hom ≫ (λ_ V).inv ≫ σ ▷ V ≫ (α_ V D V).hom ≫ V ◁ (β_ D V).hom ≫
        (α_ V V D).inv := by
    have h₁ := BraidedCategory.braiding_naturality_left σ V
    rw [braiding_tensorUnit_left] at h₁
    have h₃ : V ◁ σ = (ρ_ V).hom ≫ (λ_ V).inv ≫ σ ▷ V ≫ (β_ (V ⊗ D) V).hom := by
      rw [h₁]
      simp
    rw [h₃]
    simp only [Category.assoc, h₄]
  calc
    _ = 𝟙 _ ⊗≫ (σ ▷ 𝟙_ C ≫ (V ⊗ D) ◁ η_ V Vᘁ) ⊗≫ V ◁ (β_ D V).hom ▷ Vᘁ ⊗≫ V ◁ P ▷ Vᘁ ⊗≫
        𝟙 _ := by
      simp only [pairingTranspose]
      monoidal
    _ = 𝟙 _ ⊗≫ η_ V Vᘁ ⊗≫ σ ▷ V ▷ Vᘁ ⊗≫ V ◁ (β_ D V).hom ▷ Vᘁ ⊗≫ V ◁ P ▷ Vᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = η_ V Vᘁ ≫ ((ρ_ V).inv ≫ (V ◁ σ ≫ (α_ V V D).inv ≫ (β_ V V).hom ▷ D) ≫
        (α_ V V D).hom ≫ V ◁ P ≫ (ρ_ V).hom) ▷ Vᘁ := by
      rw [hσ]
      monoidal
    _ = η_ V Vᘁ ≫ ((ρ_ V).inv ≫ V ◁ σ ≫ (α_ V V D).inv ≫ (β_ V V).hom ▷ D ≫ (α_ V V D).hom ≫
        V ◁ P ≫ (ρ_ V).hom) ▷ Vᘁ := by
      simp only [Category.assoc]
    _ = _ := by rw [hZ]

include hsymm in
/-- **The trace through a twisted zigzag identity.** In a symmetric monoidal category, if the
zigzag composite of `σ : 𝟙_ C ⟶ V ⊗ D` and `P : V ⊗ D ⟶ 𝟙_ C` is the endomorphism `v` of the
dualizable object `V`, then `P ∘ σ` is the trace of `v`. -/
theorem trace_eq_of_twistedZigzag (σ : 𝟙_ C ⟶ V ⊗ D) (P : V ⊗ D ⟶ 𝟙_ C) (v : V ⟶ V)
    (hZ : (ρ_ V).inv ≫ V ◁ σ ≫ (α_ V V D).inv ≫ (β_ V V).hom ▷ D ≫ (α_ V V D).hom ≫ V ◁ P ≫
      (ρ_ V).hom = v) :
    σ ≫ P = trace v := by
  rw [← whiskerLeft_pairingTranspose_comp hsymm P, reassoc_of%
    (comp_whiskerLeft_pairingTranspose_of_twisted hsymm σ P v hZ), trace]

end Twisted

section Transport

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {S P : Type*} [Category S] [Category P] [MonoidalCategory S] [MonoidalCategory P]
  [BraidedCategory S] [BraidedCategory P] (F : P ⥤ S) [F.Monoidal]

/-- **The zigzag composite of a transported coevaluation.** In the situation of
`CategoryTheory.MonoidalCategory.zigzag_of_transport`, the zigzag composite of
`σ = (eB ⊗ eC) ∘ δ ∘ F A ∘ τ` and of the pairing `φ ∘ ev` is the transport
`ρ ∘ (eM⁻¹ ⊗ τ) ∘ μ ∘ F Cl' ∘ χ` of the pairing `Cl'`. -/
theorem zigzag_eq_of_transport {K D ω : S} {M B C W N R T₁ : P} (A : R ⟶ B ⊗ C)
    (μ₂ : M ⊗ C ⟶ T₁) (ev₂ : T₁ ⟶ W) (exK : B ⊗ W ⟶ N) (Cl' : M ⊗ R ⟶ N)
    (hstar : M ◁ A ≫ (α_ M B C).inv ≫ (β_ M B).hom ▷ C ≫ (α_ B M C).hom ≫ B ◁ μ₂ ≫ B ◁ ev₂ ≫
      exK = Cl')
    (eM : F.obj M ≅ K) (eB : F.obj B ⟶ K) (eC : F.obj C ⟶ D) (eW : F.obj W ⟶ ω)
    (ev : K ⊗ D ⟶ ω) (φ : ω ⟶ 𝟙_ S) (χ : F.obj N ⟶ K) (τ : 𝟙_ S ⟶ F.obj R)
    (hbraid : μ F M B ≫ F.map (β_ M B).hom = (β_ (F.obj M) (F.obj B)).hom ≫ μ F B M)
    (hμ₂ : μ F M C ≫ F.map μ₂ ≫ F.map ev₂ ≫ eW = (eM.hom ⊗ₘ eC) ≫ ev)
    (hK : μ F B W ≫ F.map exK ≫ χ = (eB ⊗ₘ eW) ≫ K ◁ φ ≫ (ρ_ K).hom) :
    (ρ_ K).inv ≫ K ◁ (τ ≫ F.map A ≫ δ F B C ≫ (eB ⊗ₘ eC)) ≫ (α_ K K D).inv ≫
      (β_ K K).hom ▷ D ≫ (α_ K K D).hom ≫ K ◁ (ev ≫ φ) ≫ (ρ_ K).hom =
      (ρ_ K).inv ≫ (eM.inv ⊗ₘ τ) ≫ μ F M R ≫ F.map Cl' ≫ χ := by
  rw [← hstar]
  -- the image of the pairing under `F`
  have hP : μ F M (B ⊗ C) ≫ F.map ((α_ M B C).inv ≫ (β_ M B).hom ▷ C ≫ (α_ B M C).hom ≫
      B ◁ μ₂ ≫ B ◁ ev₂ ≫ exK) ≫ χ =
      F.obj M ◁ δ F B C ≫ (α_ _ _ _).inv ≫ (β_ (F.obj M) (F.obj B)).hom ▷ F.obj C ≫
        (α_ _ _ _).hom ≫ (eB ⊗ₘ ((eM.hom ⊗ₘ eC) ≫ ev)) ≫ K ◁ φ ≫ (ρ_ K).hom := by
    have h₁ : μ F M (B ⊗ C) = F.obj M ◁ δ F B C ≫ F.obj M ◁ μ F B C ≫ μ F M (B ⊗ C) := by
      rw [← whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
    have h₂ : F.obj B ◁ μ F M C ≫ F.obj B ◁ F.map μ₂ ≫ F.obj B ◁ F.map ev₂ ≫
        (eB ⊗ₘ eW) = (eB ⊗ₘ ((eM.hom ⊗ₘ eC) ≫ ev)) := by
      rw [← hμ₂, tensorHom_def', tensorHom_def']
      simp only [whiskerLeft_comp_assoc]
    rw [h₁, ← h₂]
    simp only [Category.assoc]
    rw [← hK]
    simp only [Functor.map_comp, Category.assoc]
    rw [Functor.LaxMonoidal.associativity_inv_assoc, ← μ_natural_left_assoc,
      ← comp_whiskerRight_assoc, hbraid,
      comp_whiskerRight_assoc, Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
      ← μ_natural_right_assoc]
  rw [Functor.map_comp, tensorHom_def' eM.inv τ]
  simp only [Category.assoc]
  rw [← μ_natural_right_assoc, hP, ← whisker_exchange_assoc]
  have key := zigzag_rearrange (τ ≫ F.map A ≫ δ F B C) eM eB eC ev
  simp only [Category.assoc] at key
  rw [MonoidalCategory.whiskerLeft_comp K ev φ, Category.assoc, reassoc_of% key,
    ← whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Transport

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {S P : Type*} [Category S] [Category P] [MonoidalCategory S] [MonoidalCategory P]
  [BraidedCategory S] [BraidedCategory P] (F : P ⥤ S) [F.Monoidal]

/-- **The twisted zigzag identity of a transported coevaluation.** In the situation of
`CategoryTheory.MonoidalCategory.zigzag_eq_of_transport`, if the transport of the pairing `Cl'`
is the endomorphism `v` of `K`, then the zigzag composite of a coevaluation
`σ = (eB ⊗ eC) ∘ δ ∘ F A ∘ τ` and of the pairing `φ ∘ ev` is `v`. -/
theorem zigzag_eq_of_transport' {K D ω : S} {M B C W N R T₁ : P} (A : R ⟶ B ⊗ C)
    (μ₂ : M ⊗ C ⟶ T₁) (ev₂ : T₁ ⟶ W) (exK : B ⊗ W ⟶ N) (Cl' : M ⊗ R ⟶ N)
    (hstar : M ◁ A ≫ (α_ M B C).inv ≫ (β_ M B).hom ▷ C ≫ (α_ B M C).hom ≫ B ◁ μ₂ ≫ B ◁ ev₂ ≫
      exK = Cl')
    (eM : F.obj M ≅ K) (eB : F.obj B ⟶ K) (eC : F.obj C ⟶ D) (eW : F.obj W ⟶ ω)
    (ev : K ⊗ D ⟶ ω) (φ : ω ⟶ 𝟙_ S) (χ : F.obj N ⟶ K) (τ : 𝟙_ S ⟶ F.obj R)
    (σ : 𝟙_ S ⟶ K ⊗ D) (v : K ⟶ K)
    (hσ : σ = τ ≫ F.map A ≫ δ F B C ≫ (eB ⊗ₘ eC))
    (hbraid : μ F M B ≫ F.map (β_ M B).hom = (β_ (F.obj M) (F.obj B)).hom ≫ μ F B M)
    (hμ₂ : μ F M C ≫ F.map μ₂ ≫ F.map ev₂ ≫ eW = (eM.hom ⊗ₘ eC) ≫ ev)
    (hK : μ F B W ≫ F.map exK ≫ χ = (eB ⊗ₘ eW) ≫ K ◁ φ ≫ (ρ_ K).hom)
    (hT : (ρ_ K).inv ≫ (eM.inv ⊗ₘ τ) ≫ μ F M R ≫ F.map Cl' ≫ χ = v) :
    (ρ_ K).inv ≫ K ◁ σ ≫ (α_ K K D).inv ≫ (β_ K K).hom ▷ D ≫ (α_ K K D).hom ≫
      K ◁ (ev ≫ φ) ≫ (ρ_ K).hom = v := by
  rw [hσ, zigzag_eq_of_transport F A μ₂ ev₂ exK Cl' hstar eM eB eC eW ev φ χ τ hbraid hμ₂ hK, hT]

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {S P : Type*} [Category S] [Category P] [MonoidalCategory S] [MonoidalCategory P]
  [BraidedCategory S] [BraidedCategory P] (F : P ⥤ S) [F.Monoidal]

/-- `CategoryTheory.MonoidalCategory.zigzag_eq_of_transport'` for a coevaluation transported
from a point `τ` of `F (B ⊗ C)`. -/
theorem zigzag_eq_of_transport_tensor {K D ω : S} {M B C W N T₁ : P}
    (μ₂ : M ⊗ C ⟶ T₁) (ev₂ : T₁ ⟶ W) (exK : B ⊗ W ⟶ N) (Cl' : M ⊗ (B ⊗ C) ⟶ N)
    (hstar : (α_ M B C).inv ≫ (β_ M B).hom ▷ C ≫ (α_ B M C).hom ≫ B ◁ μ₂ ≫ B ◁ ev₂ ≫
      exK = Cl')
    (eM : F.obj M ≅ K) (eB : F.obj B ⟶ K) (eC : F.obj C ⟶ D) (eW : F.obj W ⟶ ω)
    (ev : K ⊗ D ⟶ ω) (φ : ω ⟶ 𝟙_ S) (χ : F.obj N ⟶ K) (τ : 𝟙_ S ⟶ F.obj (B ⊗ C))
    (σ : 𝟙_ S ⟶ K ⊗ D) (v : K ⟶ K)
    (hσ : σ = τ ≫ δ F B C ≫ (eB ⊗ₘ eC))
    (hbraid : μ F M B ≫ F.map (β_ M B).hom = (β_ (F.obj M) (F.obj B)).hom ≫ μ F B M)
    (hμ₂ : μ F M C ≫ F.map μ₂ ≫ F.map ev₂ ≫ eW = (eM.hom ⊗ₘ eC) ≫ ev)
    (hK : μ F B W ≫ F.map exK ≫ χ = (eB ⊗ₘ eW) ≫ K ◁ φ ≫ (ρ_ K).hom)
    (hT : (ρ_ K).inv ≫ (eM.inv ⊗ₘ τ) ≫ μ F M (B ⊗ C) ≫ F.map Cl' ≫ χ = v) :
    (ρ_ K).inv ≫ K ◁ σ ≫ (α_ K K D).inv ≫ (β_ K K).hom ▷ D ≫ (α_ K K D).hom ≫
      K ◁ (ev ≫ φ) ≫ (ρ_ K).hom = v :=
  zigzag_eq_of_transport' F (𝟙 _) μ₂ ev₂ exK Cl' (by rw [whiskerLeft_id, Category.id_comp, hstar])
    eM eB eC eW ev φ χ τ σ v (by rw [hσ, Functor.map_id, Category.id_comp]) hbraid hμ₂ hK hT

end CategoryTheory.MonoidalCategory
