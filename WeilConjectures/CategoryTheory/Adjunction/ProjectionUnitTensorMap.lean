/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionTensorMap

/-!
# The unit tensor map of a right adjoint with an invertible projection formula

For an adjunction `L ⊣ R` with an invertible projection map `π : L M ⊗ N ⟶ L (M ⊗ F N)`, the
*unit tensor map* is `θ N = τ 𝟙 N ≫ R λ : R 𝟙 ⊗ F N ⟶ R N`, where `τ` is the tensor map
`CategoryTheory.Adjunction.projectionTensorMap`. For a smooth morphism `f` it is the canonical map
`θ_{f,N} : ω_f ⊗ f^* N ⟶ f^! N`.

## Main statements

- `CategoryTheory.Adjunction.projectionTensorMap_unit_whiskerRight_projectionTensorMap`:
  `θ N ▷ F N' ≫ τ N N'` is `θ (N ⊗ N')` up to the associator and the tensor structure of `F`.
- `CategoryTheory.Adjunction.whiskerLeft_map_comp_projectionTensorMap_unit`: `θ` is natural.
- `CategoryTheory.Adjunction.unitTensorMap_comp`: for `h = f ≫ g`, the unit tensor maps of `f`,
  `g` and `h` are compatible with a composition isomorphism `ρ : Rh ≅ Rg ⋙ Rf`, as soon as the
  tensor maps are.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open MonoidalCategory

section

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : D ⥤ C} {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (π : ∀ M N, L.obj M ⊗ N ⟶ L.obj (M ⊗ F.obj N)) [hπiso : ∀ M N, IsIso (π M N)]

/-- The unit tensor map followed by the tensor map is the unit tensor map of a tensor product,
if the projection map is associative. -/
theorem projectionTensorMap_unit_whiskerRight_projectionTensorMap
    (hπ : ∀ {M M'} (φ : M ⟶ M') N,
      L.map φ ▷ N ≫ π M' N = π M N ≫ L.map (φ ▷ F.obj N))
    (δ : ∀ N N', F.obj (N ⊗ N') ⟶ F.obj N ⊗ F.obj N') [∀ N N', IsIso (δ N N')]
    (hassoc : ∀ M N N', π M N ▷ N' ≫ π (M ⊗ F.obj N) N' ≫
      L.map (α_ M _ _).hom = (α_ _ N N').hom ≫ π M (N ⊗ N') ≫
        L.map (M ◁ δ N N')) (N N' : D) :
    (adj.projectionTensorMap π (𝟙_ D) N ≫ R.map (λ_ N).hom) ▷ F.obj N' ≫
      adj.projectionTensorMap π N N' =
    (α_ (R.obj (𝟙_ D)) (F.obj N) (F.obj N')).hom ≫
      R.obj (𝟙_ D) ◁ inv (δ N N') ≫
      adj.projectionTensorMap π (𝟙_ D) (N ⊗ N') ≫ R.map (λ_ (N ⊗ N')).hom := by
  rw [comp_whiskerRight, Category.assoc,
    adj.projectionTensorMap_naturality_left π hπ (λ_ N).hom N']
  have h := congrArg (fun z ↦ z ≫ R.map (λ_ (N ⊗ N')).hom)
    (adj.projectionTensorMap_assoc π hπ δ hassoc (𝟙_ D) N N')
  simpa only [Category.assoc, ← R.map_comp, leftUnitor_tensor_hom,
    Iso.hom_inv_id_assoc] using h

/-- The unit tensor map is natural, if the projection map is natural in its second variable. -/
theorem whiskerLeft_map_comp_projectionTensorMap_unit
    (hπ : ∀ M {N N'} (φ : N ⟶ N'),
      L.obj M ◁ φ ≫ π M N' = π M N ≫ L.map (M ◁ F.map φ))
    {N N' : D} (φ : N ⟶ N') :
    R.obj (𝟙_ D) ◁ F.map φ ≫
      (adj.projectionTensorMap π (𝟙_ D) N' ≫ R.map (λ_ N').hom) =
    (adj.projectionTensorMap π (𝟙_ D) N ≫ R.map (λ_ N).hom) ≫ R.map φ := by
  rw [← Category.assoc, adj.projectionTensorMap_naturality_right π hπ,
    Category.assoc, ← R.map_comp, leftUnitor_naturality, R.map_comp, Category.assoc]

end

/-- **The unit tensor map of a composite.** Let `τf, τg, τh` be tensor maps and `θf, θg, θh`
unit tensor maps (with `θ N = τ 𝟙 N ≫ R λ` for `g` and `h`) of right adjoints `Rf`, `Rg`, `Rh`,
and `ρ : Rh ≅ Rg ⋙ Rf` an isomorphism compatible with the tensor maps through
`γ : Fh ⟶ Fg ⋙ Ff`. If `θf` is associative and natural, then
`θh K` is, through `ρ` and `θf (Rg 𝟙) : Rf 𝟙 ⊗ Ff (Rg 𝟙) ⟶ Rf (Rg 𝟙)`, the composite of
`Ff (θg K)` and `θf (Rg K)`. -/
theorem unitTensorMap_comp
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {Ff : D ⥤ C} {Fg : E ⥤ D} {Fh : E ⥤ C}
    {Rf : D ⥤ C} {Rg : E ⥤ D} {Rh : E ⥤ C}
    (τf : ∀ M N, Rf.obj M ⊗ Ff.obj N ⟶ Rf.obj (M ⊗ N))
    (τg : ∀ M N, Rg.obj M ⊗ Fg.obj N ⟶ Rg.obj (M ⊗ N))
    (τh : ∀ M N, Rh.obj M ⊗ Fh.obj N ⟶ Rh.obj (M ⊗ N))
    (θf : ∀ N, Rf.obj (𝟙_ D) ⊗ Ff.obj N ⟶ Rf.obj N)
    (θg : ∀ N, Rg.obj (𝟙_ E) ⊗ Fg.obj N ⟶ Rg.obj N)
    (θh : ∀ N, Rh.obj (𝟙_ E) ⊗ Fh.obj N ⟶ Rh.obj N)
    (hθg : ∀ N, θg N = τg (𝟙_ E) N ≫ Rg.map (λ_ N).hom)
    (hθh : ∀ N, θh N = τh (𝟙_ E) N ≫ Rh.map (λ_ N).hom)
    (δ : ∀ N N', Ff.obj (N ⊗ N') ⟶ Ff.obj N ⊗ Ff.obj N')
    [∀ N N', IsIso (δ N N')]
    (γ : Fh ⟶ Fg ⋙ Ff) (ρ : Rh ≅ Rg ⋙ Rf)
    (hc : ∀ M N, τh M N ≫ ρ.hom.app (M ⊗ N) =
      ρ.hom.app M ▷ Fh.obj N ≫ Rf.obj (Rg.obj M) ◁ γ.app N ≫
      τf (Rg.obj M) (Fg.obj N) ≫ Rf.map (τg M N))
    (ha : ∀ N N', θf N ▷ Ff.obj N' ≫ τf N N' =
      (α_ _ _ _).hom ≫ Rf.obj (𝟙_ D) ◁ inv (δ N N') ≫ θf (N ⊗ N'))
    (hn : ∀ {N N'} (φ : N ⟶ N'),
      Rf.obj (𝟙_ D) ◁ Ff.map φ ≫ θf N' = θf N ≫ Rf.map φ)
    (K : E) :
    (θf (Rg.obj (𝟙_ E)) ≫ ρ.inv.app (𝟙_ E)) ▷ Fh.obj K ≫ θh K ≫ ρ.hom.app K =
    (α_ _ _ _).hom ≫ Rf.obj (𝟙_ D) ◁
      (Ff.obj (Rg.obj (𝟙_ E)) ◁ γ.app K ≫ inv (δ _ _) ≫ Ff.map (θg K)) ≫
      θf (Rg.obj K) := by
  have hc' := hc (𝟙_ E) K
  have hnρ := ρ.hom.naturality (λ_ K).hom
  dsimp only [Functor.comp_map] at hnρ
  simp only [hθh, comp_whiskerRight, Category.assoc]
  rw [hnρ, reassoc_of% hc']
  simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id_app]
  rw [← whisker_exchange_assoc]
  dsimp only [Functor.comp_obj]
  simp only [Category.comp_id]
  rw [reassoc_of% (ha (Rg.obj (𝟙_ E)) (Fg.obj K)),
    associator_naturality_right_assoc]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [hn (θg K), hθg, Rf.map_comp]

end CategoryTheory.Adjunction
