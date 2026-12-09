/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Data.Int.Interval
public import WeilConjectures.Algebra.Homology.FilteredComplexGradedProjection
public import WeilConjectures.Algebra.Homology.DegreewiseMonoCriterion
public import WeilConjectures.CategoryTheory.Abelian.Filtration
public import WeilConjectures.FromJoel.Algebra.Homology.BifunctorColimits

/-!
# The convolution filtration on a tensor product of filtered cochain complexes

Let `C` be an abelian braided monoidal closed category with countable coproducts, in which
cochain complexes can be tensored. For filtered cochain complexes `(M, F)` and `(N, G)`, the
tensor product `M ⊗ N` carries the convolution filtration

`Fʳ(M ⊗ N) = ∑_{a + b = r} im(FᵃM ⊗ GᵇN ⟶ M ⊗ N)`

(`CategoryTheory.DecreasingFiltration.tensor`).

## Main results

* `CategoryTheory.DecreasingFiltration.isIso_grTensorComparison`: for finite filtrations which
  split in each cochain degree, the canonical comparison
  `∐ₐ grᵃM ⊗ gr^{r-a}N ⟶ grʳ(M ⊗ N)` is an isomorphism (only finitely many summands are
  nonzero). On the summand `a` it is induced by `FᵃM ⊗ G^{r-a}N ⟶ Fʳ(M ⊗ N)`.

## Implementation details

The convolution filtration of finitely filtered complexes of sheaves of modules,
`CategoryTheory.finiteFilteredConvolutionStep` in
`WeilConjectures.CategoryTheory.FiniteFilteredFlatModel`, is the same image of
`∐ₚ FᵖM ⊗ G^{r-p}N ⟶ M ⊗ N`, built with `HomologicalComplex.tensorObj` for the module tensor
product. `CategoryTheory.DecreasingFiltration.tensor` is the version for a general abelian monoidal
category; the two constructions could be unified.
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory

universe v u

namespace CategoryTheory.DecreasingFiltration

section

variable {C : Type u} [Category.{v} C] [Abelian C] {M : CochainComplex C ℤ}
  (F : DecreasingFiltration M)

/-- The graded pieces of a filtration with `F^c = ⊤` and `F^{d+1} = ⊥` vanish outside `[c, d]`. -/
lemma isZero_gr_of_notMem_Icc {c d : ℤ} (hc : F.F c = ⊤) (hd : F.F (d + 1) = ⊥) {a : ℤ}
    (ha : a ∉ Finset.Icc c d) : IsZero (F.gr a) := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at ha
  rcases ha with ha | ha
  · exact F.isZero_gradedPiece_of_eq_top (top_le_iff.1 (hc ▸ F.antitone (by omega)))
  · exact F.isZero_gradedPiece_of_eq_bot (le_bot_iff.1 (hd ▸ F.antitone (by omega)))

end

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C]
  [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

variable {M N : CochainComplex C ℤ} (F : DecreasingFiltration M) (G : DecreasingFiltration N)

/-- The `r`-th step of the convolution filtration: the image of
`∐ₐ FᵃM ⊗ G^{r-a}N ⟶ M ⊗ N`. -/
noncomputable def tensorLevel (r : ℤ) : Subobject (M ⊗ N) :=
  imageSubobject (Sigma.desc fun a : ℤ ↦ (F.F a).arrow ⊗ₘ (G.F (r - a)).arrow)

/-- The generator `FᵃM ⊗ G^{r-a}N ⟶ Fʳ(M ⊗ N)` of the convolution filtration. -/
noncomputable def tensorLevelLift (r a : ℤ) :
    (F.F a : CochainComplex C ℤ) ⊗ (G.F (r - a) : CochainComplex C ℤ) ⟶
      (F.tensorLevel G r : CochainComplex C ℤ) :=
  Sigma.ι (fun a : ℤ ↦ (F.F a : CochainComplex C ℤ) ⊗ (G.F (r - a) : CochainComplex C ℤ)) a ≫
    factorThruImageSubobject _

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
@[reassoc (attr := simp)]
lemma tensorLevelLift_arrow (r a : ℤ) :
    F.tensorLevelLift G r a ≫ (F.tensorLevel G r).arrow =
      (F.F a).arrow ⊗ₘ (G.F (r - a)).arrow := by
  simp [tensorLevelLift, tensorLevel]

/-- `FᵖM ⊗ G^qN` lands in `Fˢ(M ⊗ N)` whenever `s ≤ p + q`. -/
lemma exists_lift_tensorLevel (p q s : ℤ) (hs : s ≤ p + q) :
    ∃ g : (F.F p : CochainComplex C ℤ) ⊗ (G.F q : CochainComplex C ℤ) ⟶
        (F.tensorLevel G s : CochainComplex C ℤ),
      g ≫ (F.tensorLevel G s).arrow = (F.F p).arrow ⊗ₘ (G.F q).arrow := by
  refine ⟨((F.F p : CochainComplex C ℤ) ◁
    Subobject.ofLE _ _ (G.antitone (by omega : s - p ≤ q))) ≫ F.tensorLevelLift G s p, ?_⟩
  rw [assoc, tensorLevelLift_arrow, ← id_tensorHom, tensorHom_comp_tensorHom, id_comp,
    Subobject.ofLE_arrow]

/-- The **convolution filtration** `Fʳ(M ⊗ N) = ∑_{a + b = r} im(FᵃM ⊗ GᵇN)` of the tensor
product of two filtered cochain complexes. -/
noncomputable def tensor : DecreasingFiltration (M ⊗ N) where
  F := F.tensorLevel G
  F_succ_le r := by
    choose g hg using fun a ↦ F.exists_lift_tensorLevel G a (r + 1 - a) r (by omega)
    refine imageSubobject_le _ (Sigma.desc g) (Sigma.hom_ext _ _ fun a ↦ ?_)
    simp only [Sigma.ι_comp_desc_assoc, hg, Sigma.ι_comp_desc]

lemma tensor_F (r : ℤ) : (F.tensor G).F r = F.tensorLevel G r := rfl

section Comparison

variable [MonoidalClosed C] [BraidedCategory C]

instance preservesFiniteColimits_tensorLeft_cochainComplex (Z : CochainComplex C ℤ) :
    PreservesFiniteColimits (tensorLeft Z) := by
  refine ⟨fun K _ _ ↦ ?_⟩
  have (M : C) : PreservesColimitsOfShape K ((curriedTensor C).obj M) :=
    inferInstanceAs (PreservesColimitsOfShape K (tensorLeft M))
  exact inferInstanceAs (PreservesColimitsOfShape K
    ((Functor.map₂HomologicalComplex (curriedTensor C) (.up ℤ) (.up ℤ) (.up ℤ)).obj Z))

instance preservesFiniteColimits_tensorRight_cochainComplex (Z : CochainComplex C ℤ) :
    PreservesFiniteColimits (tensorRight Z) := by
  refine ⟨fun K _ _ ↦ ?_⟩
  have (M : C) : PreservesColimitsOfShape K ((curriedTensor C).flip.obj M) :=
    have : PreservesColimitsOfShape K (tensorRight M) :=
      preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
    inferInstanceAs (PreservesColimitsOfShape K (tensorRight M))
  exact inferInstanceAs (PreservesColimitsOfShape K
    ((Functor.map₂HomologicalComplex (curriedTensor C) (.up ℤ) (.up ℤ) (.up ℤ)).flip.obj Z))

lemma epi_tensorHom_cochainComplex {A A' B B' : CochainComplex C ℤ} (f : A ⟶ A') (g : B ⟶ B')
    [Epi f] [Epi g] : Epi (f ⊗ₘ g) := by
  rw [tensorHom_def]
  have : Epi (f ▷ B) := (tensorRight B).map_epi f
  have : Epi (A' ◁ g) := (tensorLeft A').map_epi g
  infer_instance

/-- If a functor preserves the cokernel of `a`, every map out of `G.obj A` killing `G.map a`
factors through `G.map (cokernel.π a)`. -/
private lemma exists_map_cokernelπ_comp {D E : Type*} [Category* D] [Category* E]
    [HasZeroMorphisms D] [HasZeroMorphisms E] (G : D ⥤ E) [G.PreservesZeroMorphisms]
    {X : E} {A' A : D} (a : A' ⟶ A) [HasCokernel a] [HasCokernel (G.map a)]
    [PreservesColimit (parallelPair a 0) G] (φ : G.obj A ⟶ X) (h : G.map a ≫ φ = 0) :
    ∃ ψ : G.obj (cokernel a) ⟶ X, G.map (cokernel.π a) ≫ ψ = φ :=
  ⟨inv (cokernelComparison a G) ≫ cokernel.desc _ φ h, by
    rw [← π_comp_cokernelComparison_assoc, IsIso.hom_inv_id_assoc, cokernel.π_desc]⟩

/-- A map out of `A ⊗ B` killing `a ▷ B` and `A ◁ b` factors uniquely through the
tensor product of the cokernel projections of `a` and `b`. -/
lemma existsUnique_cokernelπ_tensorHom {A' A B' B X : CochainComplex C ℤ} (a : A' ⟶ A)
    (b : B' ⟶ B) (φ : A ⊗ B ⟶ X) (ha : a ▷ B ≫ φ = 0) (hb : A ◁ b ≫ φ = 0) :
    ∃! ψ : cokernel a ⊗ cokernel b ⟶ X, (cokernel.π a ⊗ₘ cokernel.π b) ≫ ψ = φ := by
  have : Epi (cokernel.π a ⊗ₘ cokernel.π b) := epi_tensorHom_cochainComplex _ _
  have : Epi (cokernel.π a ▷ B') := (tensorRight B').map_epi _
  obtain ⟨φ₁, hφ₁⟩ := exists_map_cokernelπ_comp (tensorRight B) a φ ha
  have hb₁ : cokernel a ◁ b ≫ φ₁ = 0 := by
    rw [← cancel_epi (cokernel.π a ▷ B'), ← whisker_exchange_assoc]
    erw [hφ₁]
    rw [hb, comp_zero]
  obtain ⟨ψ, hψ⟩ := exists_map_cokernelπ_comp (tensorLeft (cokernel a)) b φ₁ hb₁
  have hfac : (cokernel.π a ⊗ₘ cokernel.π b) ≫ ψ = φ := by
    rw [tensorHom_def, assoc]
    erw [hψ, hφ₁]
  refine ⟨ψ, hfac, fun ψ' hψ' ↦ ?_⟩
  rw [← cancel_epi (cokernel.π a ⊗ₘ cokernel.π b), hψ', hfac]

/-- A map into `T` whose composite with `T.arrow` factors through a smaller subobject `S`
is killed by the cokernel projection of `S ≤ T`. -/
private lemma comp_cokernelπ_ofLE_eq_zero {D : Type*} [Category* D] [Preadditive D] {Y X : D}
    {S T : Subobject Y} (h : S ≤ T) [HasCokernel (Subobject.ofLE S T h)] (f : X ⟶ (T : D))
    (g : X ⟶ (S : D)) (hfg : f ≫ T.arrow = g ≫ S.arrow) :
    f ≫ cokernel.π (Subobject.ofLE S T h) = 0 := by
  obtain rfl : f = g ≫ Subobject.ofLE S T h := by
    rw [← cancel_mono T.arrow, hfg, assoc, Subobject.ofLE_arrow]
  rw [assoc, cokernel.condition, comp_zero]

lemma existsUnique_grTensorπ (r a : ℤ) :
    ∃! ψ : F.gr a ⊗ G.gr (r - a) ⟶ (F.tensor G).gr r,
      (F.gradedπ a ⊗ₘ G.gradedπ (r - a)) ≫ ψ =
        F.tensorLevelLift G r a ≫ (F.tensor G).gradedπ r := by
  have hF : F.gradedπ a = cokernel.π (Subobject.ofLE _ _ (F.F_succ_le a)) := rfl
  have hG : G.gradedπ (r - a) = cokernel.π (Subobject.ofLE _ _ (G.F_succ_le (r - a))) := rfl
  have hH : (F.tensor G).gradedπ r =
      cokernel.π (Subobject.ofLE _ _ ((F.tensor G).F_succ_le r)) := rfl
  rw [hF, hG, hH]
  refine existsUnique_cokernelπ_tensorHom _ _ _ ?_ ?_
  · obtain ⟨g, hg⟩ := F.exists_lift_tensorLevel G (a + 1) (r - a) (r + 1) (by omega)
    rw [← assoc]
    refine comp_cokernelπ_ofLE_eq_zero _ _ g ?_
    change (_ ≫ F.tensorLevelLift G r a) ≫ (F.tensorLevel G r).arrow =
      g ≫ (F.tensorLevel G (r + 1)).arrow
    rw [hg, assoc, tensorLevelLift_arrow, ← tensorHom_id, tensorHom_comp_tensorHom,
      Subobject.ofLE_arrow, id_comp]
  · obtain ⟨g, hg⟩ := F.exists_lift_tensorLevel G a (r - a + 1) (r + 1) (by omega)
    rw [← assoc]
    refine comp_cokernelπ_ofLE_eq_zero _ _ g ?_
    change (_ ≫ F.tensorLevelLift G r a) ≫ (F.tensorLevel G r).arrow =
      g ≫ (F.tensorLevel G (r + 1)).arrow
    rw [hg, assoc, tensorLevelLift_arrow, ← id_tensorHom, tensorHom_comp_tensorHom,
      Subobject.ofLE_arrow, id_comp]

/-- The map `grᵃM ⊗ gr^{r-a}N ⟶ grʳ(M ⊗ N)` induced by `FᵃM ⊗ G^{r-a}N ⟶ Fʳ(M ⊗ N)`. -/
noncomputable def grTensorπ (r a : ℤ) : F.gr a ⊗ G.gr (r - a) ⟶ (F.tensor G).gr r :=
  (F.existsUnique_grTensorπ G r a).exists.choose

@[reassoc]
lemma gradedπ_tensorHom_gradedπ_comp_grTensorπ (r a : ℤ) :
    (F.gradedπ a ⊗ₘ G.gradedπ (r - a)) ≫ F.grTensorπ G r a =
      F.tensorLevelLift G r a ≫ (F.tensor G).gradedπ r :=
  (F.existsUnique_grTensorπ G r a).exists.choose_spec

/-- The canonical comparison `∐ₐ grᵃM ⊗ gr^{r-a}N ⟶ grʳ(M ⊗ N)`. -/
noncomputable def grTensorComparison (r : ℤ) :
    (∐ fun a : ℤ ↦ F.gr a ⊗ G.gr (r - a)) ⟶ (F.tensor G).gr r :=
  Sigma.desc (F.grTensorπ G r)

section IsIso

omit [HasCountableCoproducts C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [BraidedCategory C] in
/-- The tensor product of two maps of complexes on a summand of the total tensor. -/
private lemma ιTensorObj_tensorHom_f {K₁ K₂ L₁ L₂ : CochainComplex C ℤ} (f : K₁ ⟶ L₁)
    (g : K₂ ⟶ L₂) (i j n : ℤ) (h : i + j = n) :
    HomologicalComplex.ιTensorObj K₁ K₂ i j n h ≫ (f ⊗ₘ g).f n =
      (f.f i ⊗ₘ g.f j) ≫ HomologicalComplex.ιTensorObj L₁ L₂ i j n h := by
  erw [HomologicalComplex.ι_mapBifunctorMap]
  simp [tensorHom_def]

/-- The degree `n` test map `(M ⊗ N)ⁿ ⟶ (∐ₜ grᵗM ⊗ gr^{r-t}N)ⁿ` built from degreewise graded
projections, summed over `t ∈ [a, b]`. It is not a map of complexes. -/
private noncomputable def testMap (s : ∀ t i : ℤ, M.X i ⟶ (F.gr t).X i)
    (s' : ∀ t j : ℤ, N.X j ⟶ (G.gr t).X j) (a b r n : ℤ) :
    (M ⊗ N).X n ⟶ (∐ fun t : ℤ ↦ F.gr t ⊗ G.gr (r - t)).X n :=
  ∑ t ∈ Finset.Icc a b, HomologicalComplex.mapBifunctorDesc (fun i j h ↦
    (s t i ⊗ₘ s' (r - t) j) ≫ HomologicalComplex.ιTensorObj _ _ i j n h) ≫
      (Sigma.ι (fun t : ℤ ↦ F.gr t ⊗ G.gr (r - t)) t).f n

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [BraidedCategory C] in
private lemma ι_testMap (s : ∀ t i : ℤ, M.X i ⟶ (F.gr t).X i)
    (s' : ∀ t j : ℤ, N.X j ⟶ (G.gr t).X j) (a b r n i j : ℤ) (h : i + j = n) :
    HomologicalComplex.ιTensorObj M N i j n h ≫ testMap F G s s' a b r n =
      ∑ t ∈ Finset.Icc a b, (s t i ⊗ₘ s' (r - t) j) ≫
        HomologicalComplex.ιTensorObj _ _ i j n h ≫
          (Sigma.ι (fun t : ℤ ↦ F.gr t ⊗ G.gr (r - t)) t).f n := by
  simp [testMap, Preadditive.comp_sum]

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [BraidedCategory C] in
/-- The test map kills the generators `FᵖM ⊗ G^qN` with `p + q > r`. -/
private lemma tensorHom_f_comp_testMap_eq_zero (s : ∀ t i : ℤ, M.X i ⟶ (F.gr t).X i)
    (s' : ∀ t j : ℤ, N.X j ⟶ (G.gr t).X j)
    (hs : ∀ t i p, t < p → (F.F p).arrow.f i ≫ s t i = 0)
    (hs' : ∀ t j q, t < q → (G.F q).arrow.f j ≫ s' t j = 0) (a b r n p q : ℤ)
    (hpq : r + 1 ≤ p + q) :
    ((F.F p).arrow ⊗ₘ (G.F q).arrow).f n ≫ testMap F G s s' a b r n = 0 := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun i j h ↦ ?_
  rw [comp_zero, reassoc_of% (ιTensorObj_tensorHom_f _ _ i j n h), ι_testMap,
    Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [tensorHom_comp_tensorHom_assoc]
  rcases lt_or_ge t p with hlt | hle
  · rw [hs t i p hlt, MonoidalPreadditive.zero_tensor, zero_comp]
  · rw [hs' (r - t) j q (by omega), MonoidalPreadditive.tensor_zero, zero_comp]

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [BraidedCategory C] in
/-- On the generator `FᵖM ⊗ G^{r-p}N` the test map is the tensor of the graded projections,
followed by the summand `p`. -/
private lemma tensorHom_f_comp_testMap (s : ∀ t i : ℤ, M.X i ⟶ (F.gr t).X i)
    (s' : ∀ t j : ℤ, N.X j ⟶ (G.gr t).X j) {a b : ℤ} (ha : F.F a = ⊤) (hb : F.F (b + 1) = ⊥)
    (hs₁ : ∀ t i, (F.F t).arrow.f i ≫ s t i = (F.gradedπ t).f i)
    (hs₂ : ∀ t i p, t < p → (F.F p).arrow.f i ≫ s t i = 0)
    (hs₁' : ∀ t j, (G.F t).arrow.f j ≫ s' t j = (G.gradedπ t).f j)
    (hs₂' : ∀ t j q, t < q → (G.F q).arrow.f j ≫ s' t j = 0) (r n p : ℤ) :
    ((F.F p).arrow ⊗ₘ (G.F (r - p)).arrow).f n ≫ testMap F G s s' a b r n =
      ((F.gradedπ p ⊗ₘ G.gradedπ (r - p)) ≫
        Sigma.ι (fun t : ℤ ↦ F.gr t ⊗ G.gr (r - t)) p).f n := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun i j h ↦ ?_
  rw [reassoc_of% (ιTensorObj_tensorHom_f _ _ i j n h), ι_testMap, Preadditive.comp_sum,
    HomologicalComplex.comp_f, reassoc_of% (ιTensorObj_tensorHom_f _ _ i j n h)]
  have hterm : ∀ t ∈ Finset.Icc a b, t ≠ p →
      ((F.F p).arrow.f i ≫ s t i) ⊗ₘ ((G.F (r - p)).arrow.f j ≫ s' (r - t) j) = 0 := by
    intro t _ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [hs₂ t i p hlt, MonoidalPreadditive.zero_tensor]
    · rw [hs₂' (r - t) j (r - p) (by omega), MonoidalPreadditive.tensor_zero]
  simp_rw [tensorHom_comp_tensorHom_assoc]
  by_cases hp : p ∈ Finset.Icc a b
  · rw [Finset.sum_eq_single_of_mem p hp (fun t ht hne ↦ by rw [hterm t ht hne, zero_comp]),
      hs₁, hs₁']
  · rw [Finset.sum_eq_zero (fun t ht ↦ by
      rw [hterm t ht (by rintro rfl; exact hp ht), zero_comp])]
    have h0 : (F.gradedπ p).f i = 0 := by
      rw [(F.isZero_gr_of_notMem_Icc ha hb hp).eq_of_tgt (F.gradedπ p) 0,
        HomologicalComplex.zero_f]
    rw [h0, MonoidalPreadditive.zero_tensor, zero_comp]

/-- **Graded pieces of the convolution filtration.** For finite filtrations of `M` and `N` which
split in each cochain degree, the canonical comparison
`∐ₐ grᵃM ⊗ gr^{r-a}N ⟶ grʳ(M ⊗ N)` is an isomorphism. -/
theorem isIso_grTensorComparison (hF : ∀ a n, IsSplitEpi ((F.gradedπ a).f n))
    (hG : ∀ b n, IsSplitEpi ((G.gradedπ b).f n)) {cF dF cG : ℤ} (hcF : F.F cF = ⊤)
    (hdF : F.F (dF + 1) = ⊥) (hcG : G.F cG = ⊤) (r : ℤ) :
    IsIso (F.grTensorComparison G r) := by
  let H := F.tensor G
  let α := F.grTensorComparison G r
  let t := F.tensorLevelLift G r
  let u : (∐ fun p : ℤ ↦ (F.F p : CochainComplex C ℤ) ⊗ (G.F (r - p) : CochainComplex C ℤ)) ⟶
      ∐ fun a : ℤ ↦ F.gr a ⊗ G.gr (r - a) :=
    Limits.Sigma.map fun p ↦ F.gradedπ p ⊗ₘ G.gradedπ (r - p)
  have : Epi u := by
    have (p : ℤ) : Epi (F.gradedπ p ⊗ₘ G.gradedπ (r - p)) := epi_tensorHom_cochainComplex _ _
    exact ⟨fun g h w ↦ Sigma.hom_ext _ _ fun p ↦ (cancel_epi (F.gradedπ p ⊗ₘ
      G.gradedπ (r - p))).1 (by simpa [u] using Sigma.ι _ p ≫= w)⟩
  have he : Sigma.desc t ≫ (H.F r).arrow =
      Sigma.desc fun p ↦ (F.F p).arrow ⊗ₘ (G.F (r - p)).arrow :=
    Sigma.hom_ext _ _ fun p ↦ by simp [t, H, tensor_F]
  have hu : u ≫ α = Sigma.desc t ≫ H.gradedπ r :=
    Sigma.hom_ext _ _ fun p ↦ by
      simp [u, α, t, H, grTensorComparison, gradedπ_tensorHom_gradedπ_comp_grTensorπ]
  have hepi : Epi α := by
    have : Epi (Sigma.desc t) := Abelian.epi_of_comp_arrow_eq rfl _ he
    have : Epi (u ≫ α) := by rw [hu]; exact epi_comp _ _
    exact epi_of_epi u α
  suffices hmono : Mono α from isIso_of_mono_of_epi α
  refine HomologicalComplex.mono_of_mono_f _ fun n ↦ ?_
  choose s hs₁ hs₂ using F.exists_gradedProjection cF hcF hF
  choose s' hs₁' hs₂' using G.exists_gradedProjection cG hcG hG
  have : Epi (u.f n) := (HomologicalComplex.eval _ _ n).map_epi u
  refine Abelian.mono_of_comp_eq (u.f n) ((Sigma.desc t).f n)
    ((Subobject.ofLE _ _ (H.F_succ_le r)).f n) ((H.gradedπ r).f n) _
    (HomologicalComplex.isColimitCokernelCoforkF (Subobject.ofLE _ _ (H.F_succ_le r)) n)
    (α.f n) (by rw [← HomologicalComplex.comp_f, hu, HomologicalComplex.comp_f])
    ((H.F r).arrow.f n) (testMap F G s s' cF dF r n) (𝟙 _) ?_ ?_
  · rw [← assoc, ← HomologicalComplex.comp_f, he, comp_id]
    refine HomologicalComplex.sigma_X_hom_ext fun p ↦ ?_
    rw [← assoc, ← HomologicalComplex.comp_f, Sigma.ι_comp_desc,
      tensorHom_f_comp_testMap F G s s' hcF hdF hs₁ hs₂ hs₁' hs₂', ← HomologicalComplex.comp_f]
    simp [u]
  · rw [← assoc, ← HomologicalComplex.comp_f, Subobject.ofLE_arrow]
    let Φ' := Sigma.desc fun p : ℤ ↦ (F.F p).arrow ⊗ₘ (G.F (r + 1 - p)).arrow
    have : Epi ((factorThruImageSubobject Φ').f n) :=
      (HomologicalComplex.eval _ _ n).map_epi (factorThruImageSubobject Φ')
    rw [← cancel_epi ((factorThruImageSubobject Φ').f n), comp_zero, ← assoc,
      ← HomologicalComplex.comp_f]
    erw [imageSubobject_arrow_comp]
    refine HomologicalComplex.sigma_X_hom_ext fun p ↦ ?_
    rw [comp_zero, ← assoc, ← HomologicalComplex.comp_f, Sigma.ι_comp_desc]
    exact tensorHom_f_comp_testMap_eq_zero F G s s' hs₂ hs₂' cF dF r n p _ (by omega)

/-- **Graded pieces of the convolution filtration.** For finite filtrations of `M` and `N` which
split in each cochain degree, `grʳ(M ⊗ N) ≅ ∐ₐ grᵃM ⊗ gr^{r-a}N`. -/
noncomputable def grTensorIso (hF : ∀ a n, IsSplitEpi ((F.gradedπ a).f n))
    (hG : ∀ b n, IsSplitEpi ((G.gradedπ b).f n)) {cF dF cG : ℤ} (hcF : F.F cF = ⊤)
    (hdF : F.F (dF + 1) = ⊥) (hcG : G.F cG = ⊤) (r : ℤ) :
    (F.tensor G).gr r ≅ ∐ fun a : ℤ ↦ F.gr a ⊗ G.gr (r - a) :=
  haveI := F.isIso_grTensorComparison G hF hG hcF hdF hcG r
  (asIso (F.grTensorComparison G r)).symm

end IsIso

end Comparison

end CategoryTheory.DecreasingFiltration
