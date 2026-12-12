/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Diagram chases for comparisons of kernel units

Abstract diagram chases used to compare the kernel unit of a diagonal class with its image under a
comparison functor `C`: a reassociation of whiskered inverses, the comparison of a kernel unit
with a unit transported along `C`, the comparison of base change maps along a transport, and the
transport of universal arrows along an isomorphism of objects.

These lemmas are stated for abstract functors, so that they can be instantiated with
`transport_exact` in derived categories, where rewriting directly makes the kernel time out.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- Let `u = k ≫ (T ◁ bc ≫ p)⁻¹ ≫ T ◁ n' ≫ θ ▷ X ≫ τ⁻¹` for isomorphisms `θ : T ≅ Λ₂` and
`τ : Ts ≅ Λ₂ ⊗ -`, where `n'` is a right inverse of `n`. Then
`k ≫ p⁻¹ ≫ θ ▷ Y ≫ τ⁻¹ = u ≫ Ts (n ≫ bc)`. -/
lemma comp_inv_whiskerRight_comp_eq {D₀ D : Type*} [Category* D₀] [Category* D]
    [MonoidalCategory D] {T Λ₂ M Y Z : D} {X₀ X₀' : D₀} (Fq : D₀ ⥤ D) (Ts : D ⥤ D)
    (tsI : Ts ≅ (curriedTensor D).obj Λ₂) (θ : T ≅ Λ₂) (n : X₀ ⟶ X₀') (n' : X₀' ⟶ X₀)
    (hn : n' ≫ n = 𝟙 X₀') (bc : Fq.obj X₀' ⟶ Y) [IsIso bc] (p : T ⊗ Y ⟶ Z) [IsIso p]
    (k : M ⟶ Z) (u : M ⟶ (Fq ⋙ Ts).obj X₀)
    (hu : u = (k ≫ inv (T ◁ bc ≫ p)) ≫ (Fq ⋙ tensorLeft T).map n' ≫
      ((curriedTensor D).map θ.hom).app (Fq.obj X₀) ≫
        (Functor.isoWhiskerLeft Fq tsI).inv.app X₀) :
    k ≫ inv p ≫ θ.hom ▷ Y ≫ tsI.inv.app Y = u ≫ Ts.map (Fq.map n ≫ bc) := by
  have hn : Fq.map n' ≫ Fq.map n = 𝟙 _ := by rw [← Fq.map_comp, hn, Fq.map_id]
  have hn₁ := tsI.inv.naturality (Fq.map n ≫ bc)
  dsimp at hn₁ hu
  rw [hu]
  simp only [Category.assoc]
  rw [← hn₁, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, reassoc_of% hn, IsIso.inv_comp,
    Category.assoc, ← whisker_exchange_assoc, IsIso.inv_hom_id_assoc]

/-- Abstract form of the comparison of a level kernel unit with an étale unit: if
`pre ≫ L g = ω ≫ C (d ≫ k) ≫ C χ₀ ≫ ζ ≫ L π` with `k ≫ χ₀ = u ≫ Ts x`, and
`C x ≫ π ≫ g⁻¹ = φ ≫ qχ ≫ R`, then `pre ≫ (L R)⁻¹ = ω ≫ C d ≫ C u ≫ ζ ≫ L φ ≫ L qχ`. -/
lemma comp_inv_map_eq_of_comparison {𝒟 ℰ : Type*} [Category* 𝒟] [Category* ℰ] (C : 𝒟 ⥤ ℰ)
    (L : ℰ ⥤ ℰ) (Ts : 𝒟 ⥤ 𝒟) (ζ : Ts ⋙ C ⟶ C ⋙ L) {K Y Y' Z₁ Z₂ : ℰ} {M₀ M X A₁ A₂ : 𝒟}
    (pre : K ⟶ L.obj Y) {K₁ K₂ : ℰ} (ω₁ : K ⟶ K₁) (ω₂ : K₁ ⟶ K₂) (ω₃ : K₂ ⟶ C.obj M₀)
    (d : M₀ ⟶ M) (kU : M ⟶ A₁) (u : M ⟶ Ts.obj X)
    (χ₀ : A₁ ⟶ Ts.obj A₂) (x : X ⟶ A₂) (hE : kU ≫ χ₀ = u ≫ Ts.map x) (πa : C.obj A₂ ⟶ Y')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y) (hg : g ≫ g' = 𝟙 Y)
    (τY : C.obj A₁ ⟶ L.obj Y') (h₁ : pre ≫ L.map g = ω₁ ≫ ω₂ ≫ ω₃ ≫ C.map (d ≫ kU) ≫ τY)
    (hτ : τY = C.map χ₀ ≫ ζ.app A₂ ≫ L.map πa)
    (φ : C.obj X ⟶ Z₁) (qχ : Z₁ ⟶ Z₂) (R : Z₂ ⟶ Y) (hH : C.map x ≫ πa ≫ g' = φ ≫ qχ ≫ R)
    (ρ : L.obj Z₂ ⟶ L.obj Y) (hρ : ρ = L.map R) [IsIso ρ] :
    pre ≫ inv ρ = ((ω₁ ≫ ω₂ ≫ ω₃) ≫ C.map d) ≫ C.map u ≫ (ζ.app X ≫ L.map φ) ≫ L.map qχ := by
  subst hρ hτ
  rw [IsIso.comp_inv_eq]
  have hn := ζ.naturality x
  dsimp at hn
  have hpre : pre = (pre ≫ L.map g) ≫ L.map g' := by
    rw [Category.assoc, ← L.map_comp, hg, L.map_id, Category.comp_id]
  rw [hpre, h₁]
  simp only [Category.assoc, C.map_comp]
  rw [← C.map_comp_assoc kU χ₀, hE, C.map_comp_assoc, reassoc_of% hn]
  simp only [← L.map_comp]
  rw [hH]

/-- Abstract form of the comparison of base change maps along a transport `e = q`: if `C` carries
`bc` to `bc'` through `φ` and the transports `E`, then `C (Lq ν ≫ bc) ≫ π ≫ φ_b ≫ H t` is
`φ ≫ Fq (CS ν ≫ π_q ≫ Q t) ≫ E ≫ bc'`. -/
lemma map_comp_comp_eq_of_baseChange {𝒟S 𝒟P ℰS ℰP : Type*} [Category* 𝒟S] [Category* 𝒟P]
    [Category* ℰS] [Category* ℰP] (C : 𝒟P ⥤ ℰP) (CS : 𝒟S ⥤ ℰS) (Lq : 𝒟S ⥤ 𝒟P)
    (Fq Fe : ℰS ⥤ ℰP) (Q : ℰP ⥤ ℰS) (Hb : ℰP ⥤ ℰP) (φq : Lq ⋙ C ≅ CS ⋙ Fq) (Eqe : Fq ⟶ Fe)
    (Eeq : Fe ⟶ Fq) (hE : ∀ X, Eqe.app X ≫ Eeq.app X = 𝟙 _) (bc' : Q ⋙ Fe ⟶ Hb)
    {M₁ M₂ : 𝒟S} {B : 𝒟P} {Y K₀ V : ℰP} (ν : M₁ ⟶ M₂) (bc : Lq.obj M₂ ⟶ B)
    (πa : C.obj B ⟶ Y) (φbi : Hb.obj K₀ ⟶ Y) (φbh : Y ⟶ Hb.obj K₀) (hφ : φbi ≫ φbh = 𝟙 _)
    (πq : CS.obj M₂ ⟶ Q.obj K₀) (t : K₀ ⟶ V)
    (hBC : (Functor.whiskerLeft CS Eeq ≫ φq.inv).app M₂ ≫ C.map bc ≫ πa =
      Fe.map πq ≫ bc'.app K₀ ≫ φbi) :
    C.map (Lq.map ν ≫ bc) ≫ πa ≫ φbh ≫ Hb.map t =
      φq.hom.app M₁ ≫ Fq.map (CS.map ν ≫ πq ≫ Q.map t) ≫ Eqe.app (Q.obj V) ≫ bc'.app V := by
  have h₁ : C.map bc ≫ πa = φq.hom.app M₂ ≫ Eqe.app _ ≫ Fe.map πq ≫ bc'.app K₀ ≫ φbi := by
    rw [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc] at hBC
    rw [← hBC, reassoc_of% (hE _), Iso.hom_inv_id_app_assoc]
  have nφ := φq.hom.naturality ν
  have nE := Eqe.naturality (CS.map ν ≫ πq ≫ Q.map t)
  have nb := bc'.naturality t
  dsimp at nφ nE nb
  rw [C.map_comp_assoc, reassoc_of% h₁, reassoc_of% hφ, ← nb, reassoc_of% nφ,
    reassoc_of% nE]
  simp [Fe.map_comp]

/-- `B (A e ≫ f⁻¹) ≫ B f ≫ B (A e⁻¹) = 𝟙` for isomorphisms `e` and `f`. -/
lemma map_comp_map_comp_eq_id {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (A : C ⥤ D) (B : D ⥤ E) {X X' : C} {Y : D} (e : X ⟶ X') (e' : X' ⟶ X)
    (he : e ≫ e' = 𝟙 X) (f : Y ⟶ A.obj X') (f' : A.obj X' ⟶ Y) (hf : f' ≫ f = 𝟙 _) :
    B.map (A.map e ≫ f') ≫ B.map f ≫ (A ⋙ B).map e' = 𝟙 _ := by
  rw [Functor.comp_map, ← B.map_comp, ← B.map_comp, Category.assoc, reassoc_of% hf,
    ← A.map_comp, he, A.map_id, B.map_id]

/-- Let `i : K ≅ K'`, and let `p : K ⟶ Y`, `p' : K' ⟶ Y'` and isomorphisms
`r : G (F K) ⟶ Y`, `r' : G (F K') ⟶ Y'` be compatible with `i` through an isomorphism
`h : Y ⟶ Y'`. If `β ↦ p' ≫ r'⁻¹ ≫ G β` is bijective, then so is `β ↦ p ≫ r⁻¹ ≫ G β`. -/
lemma bijective_comp_inv_comp_map_of_iso {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} {K K' Y Y' : C} (i : K ≅ K') (p : K ⟶ Y) (p' : K' ⟶ Y')
    (r : G.obj (F.obj K) ⟶ Y) (r' : G.obj (F.obj K') ⟶ Y') [IsIso r] [IsIso r'] (h : Y ⟶ Y')
    [IsIso h] (hp : p ≫ h = i.hom ≫ p') (hr : G.map (F.map i.hom) ≫ r' = r ≫ h) (N : D)
    (hb : Function.Bijective fun β : F.obj K' ⟶ N ↦ p' ≫ inv r' ≫ G.map β) :
    Function.Bijective fun β : F.obj K ⟶ N ↦ p ≫ inv r ≫ G.map β := by
  have h₁ : inv r = h ≫ inv r' ≫ G.map (F.map i.inv) := by
    rw [IsIso.inv_eq_of_hom_inv_id]
    rw [← reassoc_of% hr, IsIso.hom_inv_id_assoc, ← G.map_comp, ← F.map_comp,
      Iso.hom_inv_id, F.map_id, G.map_id]
  have key : (fun β : F.obj K ⟶ N ↦ p ≫ inv r ≫ G.map β) =
      (fun x ↦ i.hom ≫ x) ∘ (fun β : F.obj K' ⟶ N ↦ p' ≫ inv r' ≫ G.map β) ∘
        (fun β ↦ F.map i.inv ≫ β) := by
    funext β
    simp only [Function.comp_apply, G.map_comp, h₁, Category.assoc]
    rw [reassoc_of% hp]
  rw [key]
  refine Function.Bijective.comp ?_ (hb.comp ?_)
  · exact ⟨fun x y hxy ↦ by simpa using hxy, fun y ↦ ⟨i.inv ≫ y, by simp⟩⟩
  · refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨F.map i.hom ≫ y, by simp [← F.map_comp_assoc]⟩⟩
    simpa [← F.map_comp_assoc] using congrArg (F.map i.hom ≫ ·) hxy

end CategoryTheory
