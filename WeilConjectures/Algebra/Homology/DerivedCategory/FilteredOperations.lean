/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Homology.FilteredEvaluation
public import WeilConjectures.Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.ClosedTriangulated
import all Mathlib.Algebra.Homology.Localization

/-!
# Graded pieces of the derived filtered operations

Let `C` be a monoidal closed Grothendieck abelian category whose derived category `D(C)` is
monoidal closed (`DerivedCategory.monoidalClosed`). The derived filtered operations on finitely
filtered complexes are computed on filtered resolutions: finite filtrations which split in each
cochain degree, with K-injective graded pieces in the target of the filtered internal hom
`iHom_F` (`CategoryTheory.DecreasingFiltration.internalHom`), and K-flat graded pieces in a factor
of the convolution filtration of the tensor product (`CategoryTheory.DecreasingFiltration.tensor`).
On such models we compute the graded pieces of the derived filtered operations in `D(C)`.

## Main results

* `CategoryTheory.DecreasingFiltration.derivedGrInternalHomIso`:
  `grʳ RHom_F(M, N) ≅ ⨁ₐ RHom(grᵃM, gr^{a+r}N)`, the sum running over the finitely many weights
  of `M`.
* `CategoryTheory.DecreasingFiltration.derivedGrInternalHomTrivialIso`: for the filtered dual
  `𝔻_F K = RHom_F(K, ω)` with `ω` K-injective and filtered in weight zero,
  `gr⁻ᵃ 𝔻_F K ≅ RHom(grᵃK, ω) = 𝔻(grᵃK)`.
* `CategoryTheory.DecreasingFiltration.derivedGrTensorIso`:
  `grʳ(M ⊗ᴸ_F N) ≅ ⨁ₐ grᵃM ⊗ᴸ gr^{r-a}N`, for `C` braided.
* `CategoryTheory.DecreasingFiltration.ι_derivedGrTensorIso_inv_comp_Q_map_grZeroEvaluation`: the
  restriction of the evaluation `gr⁰(K ⊗ᴸ_F 𝔻_F K) ⟶ ω` induced by the filtered evaluation to the
  summand `grᵃK ⊗ᴸ gr⁻ᵃ 𝔻_F K` of `gr⁰(K ⊗ᴸ_F 𝔻_F K)` is, under `gr⁻ᵃ 𝔻_F K ≅ 𝔻(grᵃK)`, the
  evaluation of `grᵃK` in `D(C)`. `μ_comp_Q_map_grTensorπ_comp_grZeroEvaluation` is the same
  statement along `grᵃK ⊗ᴸ gr⁻ᵃ 𝔻_F K ⟶ gr⁰(K ⊗ 𝔻_F K)`, without K-flatness.
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory
open MonoidalClosed hiding assoc id_comp comp_id

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{w} C]
  [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [(HomotopyCategory.quasiIso C
    (ComplexShape.up ℤ)).localizerMorphismKFlat.IsLeftDerivabilityStructure]

namespace DerivedCategory

open CochainComplex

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

omit [IsGrothendieckAbelian.{w} C] in
/-- The comparison `Q P ⊗ᴸ Q T ⟶ Q (P ⊗ T)` is an isomorphism when `T` is K-flat. -/
lemma isIso_μ_Q_of_kFlat_right (P T : CochainComplex C ℤ)
    (hT : (HomotopyCategory.quasiIso C (.up ℤ)).kFlat
      ((HomotopyCategory.quotient C (.up ℤ)).obj T)) :
    IsIso (Functor.LaxMonoidal.μ Q P T) := by
  have := isIso_tensorLeftQhObjCounit_app ((HomotopyCategory.quotient C (.up ℤ)).obj P) _ hT
  change IsIso ((𝟙 _ ⊗ₘ 𝟙 _) ≫ ((tensorLeftQhObjCounit _).app _ ≫ Qh.map (𝟙 _)) ≫ 𝟙 _)
  exact IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' (IsIso.comp_isIso' this inferInstance) inferInstance)

end DerivedCategory

namespace CategoryTheory.DecreasingFiltration

open DerivedCategory CochainComplex

local instance : HasFiniteBiproducts (CochainComplex C ℤ) := .of_hasFiniteProducts

section InternalHom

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

end InternalHom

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


end Dual

section Tensor

variable [BraidedCategory C] {M N : CochainComplex C ℤ} (F : DecreasingFiltration M)
  (G : DecreasingFiltration N)

/-- **Graded pieces of the derived filtered tensor product.** Let `(M, F)` and `(N, G)` be
finitely filtered complexes whose filtrations split in each cochain degree, with `F^c M = M`,
`F^{d+1} M = 0`, and whose graded pieces `grᵇN` are K-flat, so that the convolution filtration
on `M ⊗ N` computes `M ⊗ᴸ_F N`. Then in `D(C)`
`grʳ(M ⊗ᴸ_F N) ≅ ⨁_{c ≤ a ≤ d} grᵃM ⊗ᴸ gr^{r-a}N`. -/
noncomputable def derivedGrTensorIso (hF : ∀ a n, IsSplitEpi ((F.gradedπ a).f n))
    (hG : ∀ b n, IsSplitEpi ((G.gradedπ b).f n)) {cF dF cG : ℤ} (hcF : F.F cF = ⊤)
    (hdF : F.F (dF + 1) = ⊥) (hcG : G.F cG = ⊤)
    (hGflat : ∀ b, (HomotopyCategory.quasiIso C (.up ℤ)).kFlat
      ((HomotopyCategory.quotient C (.up ℤ)).obj (G.gr b))) (r : ℤ) :
    Q.obj ((F.tensor G).gr r) ≅
      ⨁ fun a : Finset.Icc cF dF ↦ Q.obj (F.gr a) ⊗ Q.obj (G.gr (r - a)) :=
  Q.mapIso (F.grTensorIso G hF hG hcF hdF hcG r ≪≫
      sigmaIsoBiproductOfIsZero _ (Finset.Icc cF dF) fun _ ha ↦ by
        rw [IsZero.iff_id_eq_zero, ← id_whiskerRight,
          (F.isZero_gr_of_notMem_Icc hcF hdF ha).eq_of_src (𝟙 _) 0,
          MonoidalPreadditive.zero_whiskerRight]) ≪≫
    Q.mapBiproduct _ ≪≫
    biproduct.mapIso fun a ↦
      haveI := isIso_μ_Q_of_kFlat_right (F.gr a) (G.gr (r - a)) (hGflat _)
      (asIso (Functor.LaxMonoidal.μ Q (F.gr a) (G.gr (r - a)))).symm

/-- On the summand `a`, the inverse of `grʳ(M ⊗ᴸ_F N) ≅ ⨁ₐ grᵃM ⊗ᴸ gr^{r-a}N` is the image of
`grTensorπ : grᵃM ⊗ gr^{r-a}N ⟶ grʳ(M ⊗ N)`. -/
@[reassoc]
lemma ι_derivedGrTensorIso_inv (hF : ∀ a n, IsSplitEpi ((F.gradedπ a).f n))
    (hG : ∀ b n, IsSplitEpi ((G.gradedπ b).f n)) {cF dF cG : ℤ} (hcF : F.F cF = ⊤)
    (hdF : F.F (dF + 1) = ⊥) (hcG : G.F cG = ⊤)
    (hGflat : ∀ b, (HomotopyCategory.quasiIso C (.up ℤ)).kFlat
      ((HomotopyCategory.quotient C (.up ℤ)).obj (G.gr b))) (r : ℤ) (a : Finset.Icc cF dF) :
    biproduct.ι _ a ≫ (F.derivedGrTensorIso G hF hG hcF hdF hcG hGflat r).inv =
      Functor.LaxMonoidal.μ Q _ _ ≫ Q.map (F.grTensorπ G r a) := by
  simp only [derivedGrTensorIso, grTensorIso, grTensorComparison, Iso.trans_inv, Iso.symm_inv,
    asIso_hom, Functor.mapIso_inv, biproduct.mapIso_inv, biproduct.ι_map_assoc,
    Functor.mapBiproduct_inv, biproduct.ι_desc_assoc, assoc, sigmaIsoBiproductOfIsZero_inv,
    ← Q.map_comp, biproduct.ι_desc_assoc, Sigma.ι_comp_desc]

end Tensor

section Evaluation

variable [BraidedCategory C] {K : CochainComplex C ℤ} (F : DecreasingFiltration K)
  (ω : CochainComplex C ℤ) [ω.IsKInjective]

/-- **The filtered evaluation on the summands of `gr⁰`, in `D(C)`.** The restriction of the
evaluation `gr⁰(K ⊗ 𝔻_F K) ⟶ ω` along `grᵃK ⊗ᴸ gr⁻ᵃ 𝔻_F K ⟶ gr⁰(K ⊗ 𝔻_F K)` is, under
`gr⁻ᵃ 𝔻_F K ≅ 𝔻(grᵃK)`, the evaluation `grᵃK ⊗ᴸ 𝔻(grᵃK) ⟶ ω` of `D(C)`. -/
theorem μ_comp_Q_map_grTensorπ_comp_grZeroEvaluation
    (hF : ∀ a n, IsSplitEpi ((F.gradedπ a).f n)) {cF dF : ℤ} (hcF : F.F cF = ⊤)
    (hdF : F.F (dF + 1) = ⊥) (a : ℤ) :
    Functor.LaxMonoidal.μ Q _ _ ≫
      Q.map (F.grTensorπ (F.internalHom (trivial ω)) 0 a ≫ F.grZeroEvaluation ω) =
    (Q.obj (F.gr a) ◁ (Q.map (eqToHom (congrArg (F.internalHom (trivial ω)).gr (zero_sub a))) ≫
        (F.derivedGrInternalHomTrivialIso ω hF hcF hdF a).hom)) ≫
      (ihom.ev (Q.obj (F.gr a))).app (Q.obj ω) := by
  rw [F.grTensorπ_comp_grZeroEvaluation ω hF hcF hdF a, Q.map_comp,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, ← uncurry_qInternalHomIso_hom, uncurry_eq]
  simp only [derivedGrInternalHomTrivialIso, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    assoc, MonoidalCategory.whiskerLeft_comp]

/-- **The filtered evaluation on the summands of `gr⁰(K ⊗ᴸ_F 𝔻_F K)`.** When the graded pieces of
`𝔻_F K` are K-flat, the restriction of the evaluation `gr⁰(K ⊗ᴸ_F 𝔻_F K) ⟶ ω` to the summand
`grᵃK ⊗ᴸ gr⁻ᵃ 𝔻_F K` of `gr⁰(K ⊗ᴸ_F 𝔻_F K) ≅ ⨁ₐ grᵃK ⊗ᴸ gr⁻ᵃ 𝔻_F K` is, under
`gr⁻ᵃ 𝔻_F K ≅ 𝔻(grᵃK)`, the evaluation `grᵃK ⊗ᴸ 𝔻(grᵃK) ⟶ ω` of `D(C)`. -/
theorem ι_derivedGrTensorIso_inv_comp_Q_map_grZeroEvaluation
    (hF : ∀ a n, IsSplitEpi ((F.gradedπ a).f n))
    (hG : ∀ b n, IsSplitEpi ((((F.internalHom (trivial ω)).gradedπ b).f n)))
    {cF dF cG : ℤ} (hcF : F.F cF = ⊤) (hdF : F.F (dF + 1) = ⊥)
    (hcG : (F.internalHom (trivial ω)).F cG = ⊤)
    (hGflat : ∀ b, (HomotopyCategory.quasiIso C (.up ℤ)).kFlat
      ((HomotopyCategory.quotient C (.up ℤ)).obj ((F.internalHom (trivial ω)).gr b)))
    (a : Finset.Icc cF dF) :
    biproduct.ι _ a ≫
      (F.derivedGrTensorIso (F.internalHom (trivial ω)) hF hG hcF hdF hcG hGflat 0).inv ≫
        Q.map (F.grZeroEvaluation ω) =
    (Q.obj (F.gr a) ◁ (Q.map (eqToHom (congrArg (F.internalHom (trivial ω)).gr (zero_sub a.1))) ≫
        (F.derivedGrInternalHomTrivialIso ω hF hcF hdF a).hom)) ≫
      (ihom.ev (Q.obj (F.gr a))).app (Q.obj ω) := by
  rw [ι_derivedGrTensorIso_inv_assoc, ← Q.map_comp,
    μ_comp_Q_map_grTensorπ_comp_grZeroEvaluation]

end Evaluation

end CategoryTheory.DecreasingFiltration
