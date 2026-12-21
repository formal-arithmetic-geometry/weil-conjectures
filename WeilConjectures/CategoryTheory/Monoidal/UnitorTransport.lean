/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Transport of a left unitor through tensor comparisons

Let `T' : 𝒟' × 𝒟' ⥤ 𝒟'` be a bifunctor with a natural transformation `ρ : T'(U', -) ⟶ 𝟭`. This
file records the diagram chase which computes a morphism `G(λ_K)` through a tensor comparison
`a`, a model `p` of `G(λ_K)` precomposed with a unit comparison `ε`, a comparison `c₀` of total
tensor models and a computation of `ρ` on models
(`CategoryTheory.Functor.eq_comp_map_unitor_of_models`).
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Functor

variable {𝒟' : Type*} [Category* 𝒟'] (T' : 𝒟' × 𝒟' ⥤ 𝒟') {U' : 𝒟'}
  (ρ : (curry.obj T').obj U' ⟶ 𝟭 𝒟')

/-- **Transport of a unitor.** Suppose that a morphism `l : A ⟶ G K` (standing for `G(λ_K)`)
satisfies `l = w ≫ p ≫ f⁻¹` for a morphism `w : A ⟶ A'` (standing for `G(ε ▷ K)`), and that
`w ≫ a' = a ≫ T'(e, 𝟙)` (naturality of the tensor comparison `a` along the unit comparison
`ε`). If `p = a' ≫ T'(f₁, f) ≫ t ≫ r`, `r = s ≫ χ`, `t ≫ s = T'(c, 𝟙) ≫ t₀` and
`t₀ ≫ χ = T'(u, 𝟙) ≫ ρ_W` (the computation of `ρ` on a model `W`), then
`l = a ≫ T'(e ≫ f₁ ≫ c ≫ u, 𝟙) ≫ ρ_{G K}`. -/
lemma eq_comp_map_unitor_of_models {A A' GK G1 GX V V₀ W M M' : 𝒟'}
    (l : A ⟶ GK) (w : A ⟶ A') (p : A' ⟶ W) (f : GK ≅ W)
    (a : A ⟶ T'.obj (G1, GK)) (a' : A' ⟶ T'.obj (GX, GK)) (e : G1 ⟶ GX)
    (f₁ : GX ⟶ V) (t : T'.obj (V, W) ⟶ M) (r : M ⟶ W) (s : M ⟶ M') (χ : M' ⟶ W)
    (c : V ⟶ V₀) (t₀ : T'.obj (V₀, W) ⟶ M') (u : V₀ ⟶ U')
    (hl : l = w ≫ p ≫ f.inv) (hw : w ≫ a' = a ≫ T'.map (Prod.mkHom e (𝟙 GK)))
    (hp : p = a' ≫ T'.map (Prod.mkHom f₁ f.hom) ≫ t ≫ r) (hr : r = s ≫ χ)
    (ht : t ≫ s = T'.map (Prod.mkHom c (𝟙 W)) ≫ t₀)
    (hχ : t₀ ≫ χ = T'.map (Prod.mkHom u (𝟙 W)) ≫ ρ.app W) :
    l = a ≫ T'.map (Prod.mkHom (e ≫ f₁ ≫ c ≫ u) (𝟙 GK)) ≫ ρ.app GK := by
  have hρ := ρ.naturality f.inv
  dsimp at hρ
  have hT (x : GX ⟶ V) (y : V ⟶ V₀) (z : V₀ ⟶ U') :
      T'.map (Prod.mkHom x f.hom) ≫ T'.map (Prod.mkHom y (𝟙 W)) ≫
          T'.map (Prod.mkHom z (𝟙 W)) ≫ T'.map (Prod.mkHom (𝟙 U') f.inv) =
        T'.map (Prod.mkHom (x ≫ y ≫ z) (𝟙 GK)) := by
    simp only [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp,
      Iso.hom_inv_id]
  have he (x : G1 ⟶ GX) (y : GX ⟶ U') :
      T'.map (Prod.mkHom x (𝟙 GK)) ≫ T'.map (Prod.mkHom y (𝟙 GK)) =
        T'.map (Prod.mkHom (x ≫ y) (𝟙 GK)) := by
    rw [← Functor.map_comp, prod_comp, Category.comp_id]
  rw [hl, hp, hr, ← Category.assoc t, ht]
  simp only [Category.assoc]
  rw [reassoc_of% hχ, ← hρ, reassoc_of% hw, reassoc_of% hT, reassoc_of% he]

section LaxMonoidal

open MonoidalCategory LaxMonoidal

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [MonoidalCategory C] [MonoidalCategory D]

/-- Left unitality of a lax monoidal functor `Q`, transported along `φ : Q ⋙ G ≅ H ⋙ Q'`. -/
lemma map_leftUnitor_hom_eq_of_laxMonoidal_iso (Q : C ⥤ D) [Q.LaxMonoidal] (G : D ⥤ D') (H : C ⥤ C')
    (Q' : C' ⥤ D') (φ : Q ⋙ G ≅ H ⋙ Q') (P : C) :
    G.map (λ_ (Q.obj P)).hom = G.map (ε Q ▷ Q.obj P) ≫
      (G.map (μ Q (𝟙_ C) P) ≫ φ.hom.app (𝟙_ C ⊗ P) ≫ Q'.map (H.map (λ_ P).hom)) ≫
        φ.inv.app P := by
  have hn := φ.hom.naturality (λ_ P).hom
  dsimp only [comp_map, comp_obj] at hn
  rw [← hn]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]
  rw [← G.map_comp, ← G.map_comp, left_unitality]

/-- If `q ≫ a ≫ b ≫ t ≫ r = Φ` and `m ≫ q = 𝟙`, then `m ≫ Φ ≫ L = a ≫ b ≫ t ≫ r ≫ L`. -/
lemma comp_comp_eq_of_hom_inv_id {𝒞 : Type*} [Category* 𝒞] {X Y X₁ X₂ X₃ Z W : 𝒞}
    (m : X ⟶ Y) (q : Y ⟶ X) (hq : m ≫ q = 𝟙 X) (a : X ⟶ X₁) (b : X₁ ⟶ X₂) (t : X₂ ⟶ X₃)
    (r : X₃ ⟶ Z) (Φ : Y ⟶ Z) (h : q ≫ a ≫ b ≫ t ≫ r = Φ) (L : Z ⟶ W) :
    m ≫ Φ ≫ L = a ≫ b ≫ t ≫ r ≫ L := by
  rw [← h]
  simp only [Category.assoc, reassoc_of% hq]

end LaxMonoidal

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

/-- Naturality of a transformation out of `(Φ × Φ) ⋙ T'` along a morphism in the first
variable. -/
lemma naturality_prod_id_right {𝒦 𝒟 𝒟' : Type*} [Category* 𝒦] [Category* 𝒟] [Category* 𝒟']
    {Φ : 𝒦 ⥤ 𝒟} {T' : 𝒟 × 𝒟 ⥤ 𝒟'} {F : 𝒦 × 𝒦 ⥤ 𝒟'} (α : (Φ.prod Φ) ⋙ T' ⟶ F)
    {X X' : 𝒦} (f : X ⟶ X') (Y : 𝒦) :
    T'.map (Prod.mkHom (Φ.map f) (𝟙 (Φ.obj Y))) ≫ α.app (X', Y) =
      α.app (X, Y) ≫ F.map (Prod.mkHom f (𝟙 Y)) := by
  simpa using α.naturality (Prod.mkHom f (𝟙 Y))

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

open MonoidalCategory

/-- A formula `G(λ_X) = a ≫ T'(u, 𝟙) ≫ ρ` for the image of the left unitor of a monoidal category
through a functor `G`, a tensor comparison `a` and a natural transformation `ρ : T'(U', -) ⟶ 𝟭`
transfers along isomorphisms `X ≅ Y`. -/
lemma map_leftUnitor_hom_eq_of_iso {𝒟 𝒟' : Type*} [Category* 𝒟] [MonoidalCategory 𝒟]
    [Category* 𝒟'] (G : 𝒟 ⥤ 𝒟') (T' : 𝒟' × 𝒟' ⥤ 𝒟')
    (a : uncurry.obj (curriedTensor 𝒟) ⋙ G ⟶ (G.prod G) ⋙ T') {U' : 𝒟'}
    (u : G.obj (𝟙_ 𝒟) ⟶ U') (ρ : (curry.obj T').obj U' ⟶ 𝟭 𝒟') {X Y : 𝒟} (e : X ≅ Y)
    (h : G.map (λ_ X).hom = a.app (𝟙_ 𝒟, X) ≫ T'.map (Prod.mkHom u (𝟙 _)) ≫ ρ.app (G.obj X)) :
    G.map (λ_ Y).hom = a.app (𝟙_ 𝒟, Y) ≫ T'.map (Prod.mkHom u (𝟙 _)) ≫ ρ.app (G.obj Y) := by
  have h₁ := a.naturality (Prod.mkHom (𝟙 (𝟙_ 𝒟)) e.hom)
  have h₂ := ρ.naturality (G.map e.hom)
  have h₃ := leftUnitor_naturality e.hom
  dsimp at h₁ h₂
  simp only [id_whiskerRight,
    Category.id_comp, CategoryTheory.Functor.map_id] at h₁
  have h₄ : G.map (𝟙_ 𝒟 ◁ e.hom) ≫ G.map (λ_ Y).hom = G.map (λ_ X).hom ≫ G.map e.hom := by
    rw [← G.map_comp, ← G.map_comp, h₃]
  rw [← cancel_epi (G.map (𝟙_ 𝒟 ◁ e.hom)), h₄, h, reassoc_of% h₁]
  simp only [Category.assoc]
  rw [← h₂, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, prod_comp, prod_comp]
  simp

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {𝒟' : Type*} [Category* 𝒟'] (T' : 𝒟' × 𝒟' ⥤ 𝒟') {U' : 𝒟'}
  (ρ : (curry.obj T').obj U' ⟶ 𝟭 𝒟')

/-- **Composition of unitor formulas.** Suppose that `k : DA ⟶ DM` (standing for `D(L(λ_M))`)
factors as `d ≫ w ≫ q` through a tensor comparison `d` and `w` (standing for `D(η ▷ L M)`), that
`q = a₁ ≫ T'(u₀, 𝟙) ≫ ρ_{DM}` and that `w ≫ a₁ = a₂ ≫ T'(h, 𝟙)`. Then for isomorphisms
`x : G1 ≅ C1`, `ε₂ : DM ≅ CM` and `ε₁ : CA ⟶ DA`, the morphism `ε₁ ≫ k ≫ ε₂.hom` is
`m ≫ T'(x⁻¹ ≫ h ≫ u₀, 𝟙) ≫ ρ_{CM}` for `m = ε₁ ≫ d ≫ a₂ ≫ T'(x, 𝟙) ≫ T'(𝟙, ε₂)`. -/
lemma eq_comp_map_unitor_of_comp {CA DA DA' DQ DM CM G1' C1 G0 : 𝒟'}
    (ε₁ : CA ⟶ DA) (k : DA ⟶ DM) (ε₂ : DM ≅ CM) (d : DA ⟶ DA') (w : DA' ⟶ DQ)
    (q : DQ ⟶ DM) (a₁ : DQ ⟶ T'.obj (G0, DM)) (u₀ : G0 ⟶ U')
    (a₂ : DA' ⟶ T'.obj (G1', DM)) (h : G1' ⟶ G0) (x : G1' ≅ C1)
    (hk : k = d ≫ w ≫ q) (hq : q = a₁ ≫ T'.map (Prod.mkHom u₀ (𝟙 DM)) ≫ ρ.app DM)
    (hw : w ≫ a₁ = a₂ ≫ T'.map (Prod.mkHom h (𝟙 DM))) :
    ε₁ ≫ k ≫ ε₂.hom = (ε₁ ≫ d ≫ a₂ ≫ T'.map (Prod.mkHom x.hom (𝟙 DM)) ≫
        T'.map (Prod.mkHom (𝟙 C1) ε₂.hom)) ≫
      T'.map (Prod.mkHom (x.inv ≫ h ≫ u₀) (𝟙 CM)) ≫ ρ.app CM := by
  have hρ := ρ.naturality ε₂.hom
  dsimp at hρ
  rw [hk, hq]
  simp only [Category.assoc]
  rw [← hρ, reassoc_of% hw, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, prod_comp, prod_comp, prod_comp]
  simp only [Category.comp_id, Category.id_comp, id_obj]
  rw [← Functor.map_comp_assoc, prod_comp]
  simp

end CategoryTheory.Functor
