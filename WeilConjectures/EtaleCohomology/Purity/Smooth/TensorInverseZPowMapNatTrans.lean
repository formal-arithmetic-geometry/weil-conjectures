/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.TensorInverseZPowMap

/-!
# Integer tensor powers under monoidal functors: naturality in all degrees

Let `F : C ⥤ D` and `G : C₀ ⥤ D` be strong monoidal functors, `L ∈ C` and `L₀ ∈ C₀` with tensor
inverses `e` and `e₀`, and `h : F L ≅ G L₀`. Comparing the isomorphisms
`F(L^{⊗ m}) ≅ (G L₀)^{⊗ m}` and `G(L₀^{⊗ m}) ≅ (G L₀)^{⊗ m}`
(`CategoryTheory.MonoidalCategory.TensorInverse.zpowMapIso`) gives `F(L^{⊗ m}) ≅ G(L₀^{⊗ m})` for
all `m ∈ ℤ`. This file shows that these isomorphisms are natural in monoidal natural
transformations `F ⋙ H ⟶ F'` and `G ⋙ H ≅ G'`
(`CategoryTheory.MonoidalCategory.TensorInverse.app_comp_zpowMapIso_hom_comp_zpowMapIso_inv`),
in negative degrees too. No coherence of the tensor inverses is needed: the identifications of
the tensor inverses used in negative degrees are characterised by their compatibility with the
identifications `M ⊗ L ≅ 𝟙`
(`TensorInverse.whiskerRight_objIso_hom_comp_objIso_inv_comp_leftIso`).
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.MonoidalCategory

open Category Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Tensoring on the right with an object `X` with `X ⊗ Y ≅ 𝟙` is faithful. -/
lemma whiskerRight_injective_of_tensorIsoUnit {X Y : C} (i : X ⊗ Y ≅ 𝟙_ C) {A B : C}
    {f g : A ⟶ B} (h : f ▷ X = g ▷ X) : f = g := by
  have key : ∀ k : A ⟶ B, k = (ρ_ A).inv ≫ A ◁ i.inv ≫ (α_ A X Y).inv ≫ (k ▷ X) ▷ Y ≫
      (α_ B X Y).hom ≫ B ◁ i.hom ≫ (ρ_ B).hom := by
    intro k
    rw [← whiskerRight_tensor_assoc, ← whisker_exchange_assoc, whiskerLeft_inv_hom_assoc,
      rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [key f, key g, h]

namespace TensorInverse

/-- The map `N ⟶ M'` attached to `x : N ⊗ L ⟶ 𝟙`, for a tensor inverse `M'` of `L`:
`N ≅ N ⊗ 𝟙 ≅ N ⊗ (L ⊗ M') ≅ (N ⊗ L) ⊗ M' ⟶ 𝟙 ⊗ M' ≅ M'`. -/
noncomputable def ofLeft {L : C} (c : TensorInverse L) {N : C} (x : N ⊗ L ⟶ 𝟙_ C) :
    N ⟶ c.obj :=
  (ρ_ N).inv ≫ N ◁ c.rightIso.inv ≫ (α_ N L c.obj).inv ≫ x ▷ c.obj ≫ (λ_ c.obj).hom

lemma objIso_hom_eq_ofLeft {L : C} (a c : TensorInverse L) :
    (a.objIso c).hom = c.ofLeft a.leftIso.hom := by
  simp [objIso, ofLeft]

lemma ofLeft_whiskerRight_comp {L : C} (c : TensorInverse L) {N N' : C} (f : N ⟶ N')
    (x : N' ⊗ L ⟶ 𝟙_ C) : c.ofLeft (f ▷ L ≫ x) = f ≫ c.ofLeft x := by
  simp only [ofLeft, comp_whiskerRight, assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, whiskerRight_tensor_assoc, Iso.hom_inv_id_assoc]

lemma ofLeft_injective {L : C} (c : TensorInverse L) {N : C} {x y : N ⊗ L ⟶ 𝟙_ C}
    (h : c.ofLeft x = c.ofLeft y) : x = y := by
  refine whiskerRight_injective_of_tensorIsoUnit c.leftIso ?_
  have h' : (whiskerLeftIso N c.rightIso).inv ≫ (α_ N L c.obj).inv ≫ x ▷ c.obj ≫ (λ_ c.obj).hom =
      (whiskerLeftIso N c.rightIso).inv ≫ (α_ N L c.obj).inv ≫ y ▷ c.obj ≫ (λ_ c.obj).hom := by
    simpa [ofLeft] using h
  rwa [Iso.cancel_iso_inv_left, Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_right] at h'

/-- **The identifications of tensor inverses are characterised by the left identifications**:
for tensor inverses `a`, `b` and `c` of `L`, the identification `a.obj ≅ c.obj ≅ b.obj` is
compatible with the identifications `a.obj ⊗ L ≅ 𝟙` and `b.obj ⊗ L ≅ 𝟙`. -/
lemma whiskerRight_objIso_hom_comp_objIso_inv_comp_leftIso {L : C} (a b c : TensorInverse L) :
    ((a.objIso c).hom ≫ (b.objIso c).inv) ▷ L ≫ b.leftIso.hom = a.leftIso.hom := by
  apply c.ofLeft_injective
  rw [ofLeft_whiskerRight_comp, ← objIso_hom_eq_ofLeft, ← objIso_hom_eq_ofLeft, assoc,
    Iso.inv_hom_id, comp_id]

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {D' : Type u₃} [Category.{v₃} D'] [MonoidalCategory D']

/-- A monoidal natural transformation `β : F ⋙ H ⟶ F'` is compatible with the left
identifications of the images `F M` and `F' M` of a tensor inverse `M` of `L`, transported along
`h : F L ≅ L'`, `h' : F' L ≅ L''` and `k : H L' ≅ L''`, if `β`, `h`, `h'` and `k` are
compatible. -/
lemma whiskerRight_app_comp_leftIso_hom (F : C ⥤ D) (H : D ⥤ D') (F' : C ⥤ D') [F.Monoidal]
    [H.Monoidal] [F'.Monoidal] (β : F ⋙ H ⟶ F') [NatTrans.IsMonoidal β] {L : C}
    (e : TensorInverse L) {L' : D} {L'' : D'} (h : F.obj L ≅ L') (h' : F'.obj L ≅ L'')
    (k : H.obj L' ≅ L'') (hk : β.app L ≫ h'.hom = H.map h.hom ≫ k.hom) :
    β.app e.obj ▷ L'' ≫ ((e.map F').ofIso h').leftIso.hom =
      H.obj (F.obj e.obj) ◁ k.inv ≫ μ H _ _ ≫ H.map ((e.map F).ofIso h).leftIso.hom ≫ η H := by
  have hh' : h'.inv = k.inv ≫ H.map h.inv ≫ β.app L := by
    rw [Iso.eq_inv_comp, ← cancel_mono h'.hom]
    simp only [assoc, Iso.inv_hom_id, comp_id, hk, ← H.map_comp_assoc, H.map_id, id_comp]
  have ht := NatTrans.IsMonoidal.tensor (τ := β) e.obj L
  have hu := NatTrans.IsMonoidal.unit (τ := β)
  have hu' : β.app (𝟙_ C) ≫ η F' = η (F ⋙ H) := by
    rw [← cancel_epi (ε (F ⋙ H)), reassoc_of% hu, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  dsimp only [ofIso, TensorInverse.map]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
    Functor.mapIso_hom, Functor.Monoidal.εIso_inv, H.map_comp, assoc, hh',
    MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← tensorHom_def_assoc, ← reassoc_of% ht,
    ← β.naturality_assoc, hu']
  simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxMonoidal.comp_μ,
    Functor.OplaxMonoidal.comp_η, assoc, Functor.LaxMonoidal.μ_natural_right_assoc]

variable {C₀ : Type u₄} [Category.{v₄} C₀] [MonoidalCategory C₀]
  (F : C ⥤ D) (G : C₀ ⥤ D) (H : D ⥤ D') (F' : C ⥤ D') (G' : C₀ ⥤ D') [F.Monoidal] [G.Monoidal]
  [H.Monoidal] [F'.Monoidal] [G'.Monoidal] (β : F ⋙ H ⟶ F') [hβ : NatTrans.IsMonoidal β]
  (γ : G ⋙ H ≅ G') [hγ : NatTrans.IsMonoidal γ.hom]

/-- Monoidal natural transformations `β : F ⋙ H ⟶ F'` and `γ : G ⋙ H ≅ G'` carry the
isomorphisms `F(M^{⊗ n}) ≅ N^{⊗ n} ≅ G(M₀^{⊗ n})` induced by `P : F M ≅ N` and `Q : G M₀ ≅ N`
to those induced by `P' : F' M ≅ N'` and `Q' : G' M₀ ≅ N'`, if they do so for `n = 1`. -/
lemma app_comp_tensorPowNatMapIso_hom_comp_inv {M : C} {M₀ : C₀} {N : D} {N' : D'}
    (P : F.obj M ≅ N) (Q : G.obj M₀ ≅ N) (P' : F'.obj M ≅ N') (Q' : G'.obj M₀ ≅ N')
    (hPQ : β.app M ≫ P'.hom ≫ Q'.inv = H.map (P.hom ≫ Q.inv) ≫ γ.hom.app M₀) (n : ℕ) :
    β.app (tensorPowNat M n) ≫ (tensorPowNatMapIso F' P' n).hom ≫
        (tensorPowNatMapIso G' Q' n).inv =
      H.map ((tensorPowNatMapIso F P n).hom ≫ (tensorPowNatMapIso G Q n).inv) ≫
        γ.hom.app (tensorPowNat M₀ n) := by
  let k : H.obj N ≅ N' := H.mapIso Q.symm ≪≫ γ.app M₀ ≪≫ Q'
  have hP : β.app M ≫ P'.hom = H.map (P.hom ≫ Q.inv) ≫ γ.hom.app M₀ ≫ Q'.hom := by
    rw [← reassoc_of% hPQ, Iso.inv_hom_id, comp_id]
  have h₁ := app_comp_tensorPowNatMapIso_hom F H F' β P P' k
    (by simp [k, hP, H.map_comp]) n
  have h₂ := app_comp_tensorPowNatMapIso_hom G H G' γ.hom Q Q' k
    (by simp [k, ← H.map_comp_assoc]) n
  rw [reassoc_of% h₁, H.map_comp, assoc]
  congr 1
  rw [Iso.comp_inv_eq, assoc, h₂, ← H.map_comp_assoc, Iso.inv_hom_id, H.map_id, id_comp]

/-- The identifications `F M ≅ G M₀` of the images of tensor inverses `M` of `L` and `M₀` of
`L₀`, induced by `h : F L ≅ G L₀`, are natural in monoidal natural transformations
`β : F ⋙ H ⟶ F'` and `γ : G ⋙ H ≅ G'` compatible with `h` and `h' : F' L ≅ G' L₀`. -/
lemma app_comp_objIso_hom_comp_objIso_inv {L : C} {L₀ : C₀} (e : TensorInverse L)
    (e₀ : TensorInverse L₀) (h : F.obj L ≅ G.obj L₀) (h' : F'.obj L ≅ G'.obj L₀)
    (hh : β.app L ≫ h'.hom = H.map h.hom ≫ γ.hom.app L₀) :
    β.app e.obj ≫ (((e.map F').ofIso h').objIso (e₀.map G')).hom ≫
        (((e₀.map G').ofIso (Iso.refl _)).objIso (e₀.map G')).inv =
      H.map ((((e.map F).ofIso h).objIso (e₀.map G)).hom ≫
        (((e₀.map G).ofIso (Iso.refl _)).objIso (e₀.map G)).inv) ≫ γ.hom.app e₀.obj := by
  apply whiskerRight_injective_of_tensorIsoUnit (e₀.map G').rightIso
  rw [← cancel_mono ((e₀.map G').ofIso (Iso.refl _)).leftIso.hom]
  have lβ := whiskerRight_app_comp_leftIso_hom F H F' β e h h' (γ.app L₀) hh
  have lγ := whiskerRight_app_comp_leftIso_hom G H G' γ.hom e₀ (Iso.refl _) (Iso.refl _)
    (γ.app L₀) (by simp)
  have cX := whiskerRight_objIso_hom_comp_objIso_inv_comp_leftIso ((e.map F').ofIso h')
    ((e₀.map G').ofIso (Iso.refl _)) (e₀.map G')
  have cY := whiskerRight_objIso_hom_comp_objIso_inv_comp_leftIso ((e.map F).ofIso h)
    ((e₀.map G).ofIso (Iso.refl _)) (e₀.map G)
  simp only [comp_whiskerRight, assoc] at cX ⊢
  rw [cX, lβ, lγ]
  erw [← whisker_exchange_assoc]
  erw [μ_natural_left_assoc]
  rw [← H.map_comp_assoc, cY]
  rfl

/-- **The identifications `F(L^{⊗ m}) ≅ G(L₀^{⊗ m})` are natural in all degrees**: for
`h : F L ≅ G L₀`, the isomorphisms `F(L^{⊗ m}) ≅ (G L₀)^{⊗ m} ≅ G(L₀^{⊗ m})`, `m ∈ ℤ`
(`CategoryTheory.MonoidalCategory.TensorInverse.zpowMapIso`), are carried by monoidal natural
transformations `β : F ⋙ H ⟶ F'` and `γ : G ⋙ H ≅ G'` to those induced by `h' : F' L ≅ G' L₀`,
if `β`, `γ`, `h` and `h'` are compatible. -/
theorem app_comp_zpowMapIso_hom_comp_zpowMapIso_inv {L : C} {L₀ : C₀} (e : TensorInverse L)
    (e₀ : TensorInverse L₀) (h : F.obj L ≅ G.obj L₀) (h' : F'.obj L ≅ G'.obj L₀)
    (hh : β.app L ≫ h'.hom = H.map h.hom ≫ γ.hom.app L₀) (m : ℤ) :
    β.app (e.zpow m) ≫ (e.zpowMapIso (e₀.map G') F' h' m).hom ≫
        (e₀.zpowMapIso (e₀.map G') G' (Iso.refl _) m).inv =
      H.map ((e.zpowMapIso (e₀.map G) F h m).hom ≫
        (e₀.zpowMapIso (e₀.map G) G (Iso.refl _) m).inv) ≫ γ.hom.app (e₀.zpow m) := by
  rcases m with n | n
  · exact app_comp_tensorPowNatMapIso_hom_comp_inv F G H F' G' β γ h (Iso.refl _) h'
      (Iso.refl _) (by simpa using hh) n
  · exact app_comp_tensorPowNatMapIso_hom_comp_inv F G H F' G' β γ _ _ _ _
      (app_comp_objIso_hom_comp_objIso_inv F G H F' G' β γ e e₀ h h' hh) (n + 1)
end TensorInverse

end CategoryTheory.MonoidalCategory
