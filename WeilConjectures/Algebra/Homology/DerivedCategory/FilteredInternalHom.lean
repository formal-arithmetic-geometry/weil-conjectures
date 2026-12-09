/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Homology.FilteredInternalHom
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.ClosedTriangulated
import all Mathlib.Algebra.Homology.Localization

/-!
# Graded pieces of the derived filtered internal hom

Let `C` be a monoidal closed Grothendieck abelian category whose derived category `D(C)` is
monoidal closed (`DerivedCategory.monoidalClosed`). A finitely filtered complex `(N, G)` whose
filtration splits in each cochain degree and whose graded pieces are K-injective is a filtered
injective complex: the filtered internal hom `iHom_F(M, N)`
(`CategoryTheory.DecreasingFiltration.internalHom`) computes the derived filtered internal hom
`RHom_F(M, N)`, for every finitely filtered complex `(M, F)` whose filtration splits in each
cochain degree. On such models we compute the graded pieces of the derived filtered operations in
`D(C)`.

## Main results

* `CategoryTheory.DecreasingFiltration.derivedGrInternalHomIso`:
  `grʳ RHom_F(M, N) ≅ ⨁ₐ RHom(grᵃM, gr^{a+r}N)`, the sum running over the finitely many weights
  of `M`.
* `CategoryTheory.DecreasingFiltration.derivedGrInternalHomTrivialIso`: for the filtered dual
  `𝔻_F K = RHom_F(K, ω)` with `ω` K-injective and filtered in weight zero,
  `gr⁻ᵃ 𝔻_F K ≅ RHom(grᵃK, ω) = 𝔻(grᵃK)`.
* `CategoryTheory.DecreasingFiltration.μ_comp_Q_map_tensorHom_arrow_comp_counit`: the restriction
  of the filtered evaluation `K ⊗ 𝔻_F K ⟶ ω` to the summand `grᵃK ⊗ gr⁻ᵃ 𝔻_F K` of
  `gr⁰(K ⊗ 𝔻_F K)` is, under `gr⁻ᵃ 𝔻_F K ≅ 𝔻(grᵃK)`, the evaluation of `grᵃK` in `D(C)`.
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory
open MonoidalClosed hiding assoc id_comp comp_id

universe w v u

namespace CategoryTheory.Limits

variable {D : Type*} [Category* D] [Preadditive D] {β : Type*} (f : β → D) (s : Finset β)
  [DecidableEq β] [HasProduct f] [HasBiproduct fun b : s ↦ f b]

/-- A product whose factors vanish outside a finite set `s` is the biproduct of the factors
indexed by `s`. -/
@[simps]
noncomputable def piIsoBiproductOfIsZero (hf : ∀ b ∉ s, IsZero (f b)) :
    ∏ᶜ f ≅ ⨁ fun b : s ↦ f b where
  hom := biproduct.lift fun b ↦ Pi.π f b
  inv := Pi.lift fun b ↦ if h : b ∈ s then biproduct.π (fun b : s ↦ f b) ⟨b, h⟩ else 0
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun b ↦ ?_
    rw [assoc, Pi.lift_comp_π, id_comp]
    split_ifs with h
    · exact biproduct.lift_π _ _
    · exact (hf b h).eq_of_tgt _ _
  inv_hom_id := by
    refine biproduct.hom_ext _ _ fun b ↦ ?_
    simp [b.2]

end CategoryTheory.Limits

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalClosed C]
  [MonoidalPreadditive C] [HasCountableProducts C]
  [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- The internal hom complex out of a zero complex is zero. -/
lemma isZero_internalHomObj_of_isZero_left {Z : CochainComplex C ℤ} (hZ : IsZero Z)
    (Y : CochainComplex C ℤ) : IsZero (internalHomObj Z Y) := by
  rw [IsZero.iff_id_eq_zero]
  refine ((tensorHomAdjunction Z).homEquiv _ _).symm.injective ?_
  have : IsZero (Z ⊗ internalHomObj Z Y) := by
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hZ.eq_of_src (𝟙 Z) 0,
      MonoidalPreadditive.zero_whiskerRight]
  exact this.eq_of_src _ _

end CochainComplex

namespace CategoryTheory.DecreasingFiltration

variable {C : Type u} [Category.{v} C] [Abelian C] {M : CochainComplex C ℤ}
  (F : DecreasingFiltration M)

/-- The graded pieces of a filtration with `F^c = ⊤` and `F^{d+1} = ⊥` vanish outside `[c, d]`. -/
lemma isZero_gr_of_notMem_Icc {c d : ℤ} (hc : F.F c = ⊤) (hd : F.F (d + 1) = ⊥) {a : ℤ}
    (ha : a ∉ Finset.Icc c d) : IsZero (F.gr a) := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at ha
  rcases ha with ha | ha
  · exact F.isZero_gradedPiece_of_eq_top (top_le_iff.1 (hc ▸ F.antitone (by omega)))
  · exact F.isZero_gradedPiece_of_eq_bot (le_bot_iff.1 (hd ▸ F.antitone (by omega)))

end CategoryTheory.DecreasingFiltration

namespace CategoryTheory.DecreasingFiltration

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{w} C]
  [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [(HomotopyCategory.quasiIso C
    (ComplexShape.up ℤ)).localizerMorphismKFlat.IsLeftDerivabilityStructure]

open DerivedCategory CochainComplex

instance : HasFiniteBiproducts (CochainComplex C ℤ) := .of_hasFiniteProducts

/-- The image in `D(C)` of the internal hom complex into a K-injective complex `I` is the derived
internal hom: `Q iHom(P, I) ≅ RHom(Q P, Q I)`. -/
noncomputable def qInternalHomIso (P I : CochainComplex C ℤ) [I.IsKInjective] :
    Q.obj (internalHomObj P I) ≅ (ihom (Q.obj P)).obj (Q.obj I) :=
  (quotientCompQhIso C).symm.app _ ≪≫ asIso (qhInternalHomToIhom P I) ≪≫
    (ihom _).mapIso ((quotientCompQhIso C).app I) ≪≫
    (MonoidalClosed.internalHom.mapIso ((quotientCompQhIso C).app P).symm.op).app (Q.obj I)

/-- Under `Q iHom(P, I) ≅ RHom(Q P, Q I)`, the evaluation of `D(C)` is the image of the evaluation
of complexes. -/
lemma uncurry_qInternalHomIso_hom (P I : CochainComplex C ℤ) [I.IsKInjective] :
    uncurry (qInternalHomIso P I).hom =
      Functor.LaxMonoidal.μ Q P (internalHomObj P I) ≫
        Q.map ((tensorHomAdjunction P).counit.app I) := by
  have h : (qInternalHomIso P I).hom = qhInternalHomToIhom P I := by
    change 𝟙 _ ≫ qhInternalHomToIhom P I ≫ (ihom (Q.obj P)).map (𝟙 (Q.obj I)) ≫
      (pre (𝟙 (Q.obj P))).app (Q.obj I) = _
    simp only [pre_id, NatTrans.id_app, id_comp, comp_id]
    erw [(ihom (Q.obj P)).map_id, comp_id]
  have hμ : Functor.LaxMonoidal.μ Q P (internalHomObj P I) =
      Functor.LaxMonoidal.μ Qh ((HomotopyCategory.quotient C (.up ℤ)).obj P)
        ((HomotopyCategory.quotient C (.up ℤ)).obj (internalHomObj P I)) := by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (_ ≫ Qh.map (𝟙 _)) ≫ 𝟙 _ = _
    simp
  rw [h, qhInternalHomToIhom, uncurry_curry, hμ]
  rfl


section Filtration

variable {M N : CochainComplex C ℤ} (F : DecreasingFiltration M) (G : DecreasingFiltration N)

/-- **Graded pieces of the derived filtered internal hom.** Let `(M, F)` and `(N, G)` be finitely
filtered complexes whose filtrations split in each cochain degree, with `F^c M = M`,
`F^{d+1} M = 0`, and whose graded pieces `grᵇN` are K-injective, so that
`iHom_F(M, N)` computes `RHom_F(M, N)`. Then in `D(C)`
`grʳ RHom_F(M, N) ≅ ⨁_{c ≤ a ≤ d} RHom(grᵃM, gr^{a+r}N)`. -/
noncomputable def derivedGrInternalHomIso (hF : ∀ a n, IsSplitEpi ((F.gradedπ a).f n))
    (hG : ∀ b n, IsSplitEpi ((G.gradedπ b).f n)) {cF dF cG : ℤ} (hcF : F.F cF = ⊤)
    (hdF : F.F (dF + 1) = ⊥) (hcG : G.F cG = ⊤) [∀ b, (G.gr b).IsKInjective] (r : ℤ) :
    Q.obj ((F.internalHom G).gr r) ≅
      ⨁ fun a : Finset.Icc cF dF ↦ (ihom (Q.obj (F.gr a))).obj (Q.obj (G.gr (a + r))) :=
  Q.mapIso (F.grInternalHomIso G hF hG hcF hdF hcG r ≪≫
      piIsoBiproductOfIsZero _ (Finset.Icc cF dF) fun _ ha ↦
        isZero_internalHomObj_of_isZero_left (F.isZero_gr_of_notMem_Icc hcF hdF ha) _) ≪≫
    Q.mapBiproduct _ ≪≫
    biproduct.mapIso fun a ↦ qInternalHomIso (F.gr a) (G.gr (a + r))

end Filtration

section Dual

variable {K : CochainComplex C ℤ} (F : DecreasingFiltration K) (ω : CochainComplex C ℤ)
  [ω.IsKInjective]

/-- **Graded pieces of the derived filtered dual.** Let `(K, F)` be a finitely filtered complex
whose filtration splits in each cochain degree and `ω` a K-injective complex, filtered in weight
zero. The graded pieces of the filtered dual `𝔻_F K = RHom_F(K, ω)` are, in `D(C)`,
`gr⁻ᵃ 𝔻_F K ≅ 𝔻(grᵃK) = RHom(grᵃK, ω)`. -/
noncomputable def derivedGrInternalHomTrivialIso (hF : ∀ a n, IsSplitEpi ((F.gradedπ a).f n))
    {cF dF : ℤ} (hcF : F.F cF = ⊤) (hdF : F.F (dF + 1) = ⊥) (a : ℤ) :
    Q.obj ((F.internalHom (trivial ω)).gr (-a)) ≅ (ihom (Q.obj (F.gr a))).obj (Q.obj ω) :=
  Q.mapIso (F.grInternalHomTrivialIso ω hF hcF hdF a) ≪≫ qInternalHomIso (F.gr a) ω

/-- **The filtered evaluation on graded pieces, in `D(C)`.** On `FᵃK ⊗ᴸ F⁻ᵃ 𝔻_F K`, the filtered
evaluation `K ⊗ 𝔻_F K ⟶ ω` factors through the summand `grᵃK ⊗ᴸ gr⁻ᵃ 𝔻_F K` of
`gr⁰(K ⊗ 𝔻_F K)`, and under `gr⁻ᵃ 𝔻_F K ≅ 𝔻(grᵃK)` it is the evaluation
`grᵃK ⊗ᴸ 𝔻(grᵃK) ⟶ ω` of `D(C)`. -/
theorem μ_comp_Q_map_tensorHom_arrow_comp_counit (hF : ∀ a n, IsSplitEpi ((F.gradedπ a).f n))
    {cF dF : ℤ} (hcF : F.F cF = ⊤) (hdF : F.F (dF + 1) = ⊥) (a : ℤ) :
    Functor.LaxMonoidal.μ Q _ _ ≫
      Q.map (((F.F a).arrow ⊗ₘ ((F.internalHom (trivial ω)).F (-a)).arrow) ≫
        (tensorHomAdjunction K).counit.app ω) =
    (Q.map (F.gradedπ a) ⊗ₘ (Q.map ((F.internalHom (trivial ω)).gradedπ (-a)) ≫
        (F.derivedGrInternalHomTrivialIso ω hF hcF hdF a).hom)) ≫
      (ihom.ev (Q.obj (F.gr a))).app (Q.obj ω) := by
  rw [← F.tensorHom_gradedπ_comp_counit ω hF hcF hdF a, Q.map_comp,
    ← Functor.LaxMonoidal.μ_natural_assoc, ← uncurry_qInternalHomIso_hom, uncurry_eq]
  simp only [derivedGrInternalHomTrivialIso, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    tensorHom_def, assoc, MonoidalCategory.whiskerLeft_comp]

end Dual

end CategoryTheory.DecreasingFiltration
