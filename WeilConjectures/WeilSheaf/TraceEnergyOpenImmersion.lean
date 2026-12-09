/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Regular
public import WeilConjectures.DeligneLaumon.AffineLine.TraceEnergy
public import WeilConjectures.WeilSheaf.OpenImmersionRestriction
public import WeilConjectures.WeilSheaf.StalkExtensionByZero
public import WeilConjectures.ZetaFunction.WeilObjectComparisonOpenClosed

/-!
# Sums of squared traces of `j_!` and `j_*`

Let `j : U₀ ↪ X₀` be a dense open of a smooth geometrically connected affine curve over `k₀`
and `G` a nonzero lisse Weil sheaf on `U₀`, punctually `ι`-pure of weight `w`. Then the growth
exponents of the sums of squared traces (`AlgebraicGeometry.WeilSheaf.l2Weight`) of the extension
by zero and of the direct image are both `w`:

`ν(j_!G) = ν(j_*G) = w`.

For `j_!G` the trace energies are those of `G`, since the trace function of `j_!G` is that of
`G` on `U₀` and vanishes outside `U₀`. For `j_*G` the trace energies are those of `G` plus a
boundary contribution over the finitely many closed points outside `U₀`, which is `O(q^{nw})`
by the boundary semicontinuity of weights
(`AlgebraicGeometry.WeilSheaf.hasWeightsAtMost_directImage`). In both cases the `L²`-rigidity
`AlgebraicGeometry.WeilSheaf.l2Weight_eq_of_isPunctuallyPureOfWeight` gives `ν(G) = w`.

## Main statements

- `AlgebraicGeometry.WeilSheaf.traceEnergy_extensionByZero`: `S_n(j_!G) = S_n(G)`.
- `AlgebraicGeometry.WeilSheaf.l2Weight_extensionByZero_eq_l2Weight_directImage`:
  `ν(j_!G) = ν(j_*G)`.
- `AlgebraicGeometry.WeilSheaf.l2Weight_extensionByZero_eq_and_l2Weight_directImage_eq`:
  `ν(j_!G) = w` and `ν(j_*G) = w`.

The case of a dense open of the affine line, for `j_*`, is
`AlgebraicGeometry.WeilSheaf.LisseOnDenseOpen.l2Weight_directImage`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.WeilSheaf

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {U X : Scheme.{u}} [U.Over (Spec (CommRingCat.of k₀))] [X.Over (Spec (CommRingCat.of k₀))]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (CommRingCat.of k₀))]
  (ι : PadicAlgCl l →+* ℂ)

/-- The trace function of the extension by zero `j_!G` at a rational point of `U₀` is that of
`G`: `j^* j_! G ≅ G`. -/
theorem traceFunction_extensionByZero_mapFieldPoints (G : WeilSheaf k₀ l U) (n : ℕ)
    (y : (U ↘ Spec (CommRingCat.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ n)) :
    ((extensionByZero j).obj G).traceFunction n (j.mapFieldPoints _ y) = G.traceFunction n y := by
  obtain ⟨e⟩ := nonempty_upperStar_extensionByZero_iso j G
  rw [← traceFunction_upperStar]
  exact traceFunction_eq_of_iso e n y

/-- The trace function of the extension by zero `j_!G` vanishes at a rational point outside
`U₀`: the stalk there is zero. -/
theorem traceFunction_extensionByZero_of_notMem (G : WeilSheaf k₀ l U) (n : ℕ)
    (y : (X ↘ Spec (CommRingCat.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ n))
    (hy : y.1.base (IsLocalRing.closedPoint _) ∉ Set.range j.base) :
    ((extensionByZero j).obj G).traceFunction n y = 0 := by
  have := subsingleton_stalk_extensionByZero j G (finitePointOfFieldPoint y) hy
  rw [traceFunction_eq_trace, Subsingleton.elim (_ ^ _) 0, map_zero]

section FiniteType

variable [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]

omit [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))] in
/-- The trace function of the direct image `j_*G` at a rational point of `U₀` is that of `G`:
`j^* j_* G ≅ G`. -/
theorem traceFunction_directImage_mapFieldPoints (G : WeilSheaf k₀ l U) (n : ℕ)
    (y : (U ↘ Spec (CommRingCat.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ n)) :
    ((directImage j).obj G).traceFunction n (j.mapFieldPoints _ y) = G.traceFunction n y := by
  have h : (directImage j).obj G = (lowerStar j).obj G := rfl
  rw [h, ← traceFunction_upperStar]
  exact traceFunction_eq_of_iso (upperStarDirectImageIso j G) n y

omit [QuasiCompact j] in
/-- A sum over the `𝔽_{qⁿ}`-points of `X₀` is the sum over the points of the open `U₀` plus the
sum over the points outside `U₀`. -/
private lemma finsum_fieldPoints_eq_add (n : ℕ)
    (f : (X ↘ Spec (CommRingCat.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ n) → ℝ) :
    ∑ᶠ y, f y = ∑ᶠ y, f (j.mapFieldPoints _ y) +
      ∑ᶠ (y) (_ : y.1.base (IsLocalRing.closedPoint _) ∉ Set.range j.base), f y := by
  have : Finite (FiniteField.galoisExtension k₀ n) := Module.finite_of_finite k₀
  have := (X ↘ Spec (CommRingCat.of k₀)).finite_fieldPoints (FiniteField.galoisExtension k₀ n)
  set s := Set.range (j.mapFieldPoints (k₀ := k₀) (FiniteField.galoisExtension k₀ n))
  rw [← finsum_mem_univ, ← Set.union_compl_self s,
    finsum_mem_union disjoint_compl_right.symm.symm (Set.toFinite _) (Set.toFinite _),
    finsum_mem_range (Scheme.Hom.mapFieldPoints_injective j)]
  congr 1
  refine finsum_congr fun y ↦ ?_
  rw [Set.mem_compl_iff, Scheme.Hom.mem_range_mapFieldPoints_iff_of_isOpenImmersion]

/-- The trace energies of the extension by zero `j_!G` are those of `G`: the trace function of
`j_!G` is that of `G` on `U₀` and vanishes outside `U₀`. -/
theorem traceEnergy_extensionByZero (G : WeilSheaf k₀ l U) (n : ℕ) :
    ((extensionByZero j).obj G).traceEnergy ι n = G.traceEnergy ι n := by
  rw [traceEnergy, finsum_fieldPoints_eq_add j n, traceEnergy]
  rw [finsum_congr fun y ↦ by rw [traceFunction_extensionByZero_mapFieldPoints]]
  refine add_eq_left.2 (finsum_eq_zero_of_forall_eq_zero fun y ↦
    (finsum_congr fun hy ↦ ?_).trans finsum_zero)
  rw [traceFunction_extensionByZero_of_notMem j G n y hy, map_zero, norm_zero,
    zero_pow two_ne_zero]

/-- The extension by zero does not change the `L²`-weight: `ν(j_!G) = ν(G)`. -/
theorem l2Weight_extensionByZero (G : WeilSheaf k₀ l U) :
    ((extensionByZero j).obj G).l2Weight ι = G.l2Weight ι :=
  le_antisymm (l2Weight_le_l2Weight_of_traceEnergy_le ι _ _ fun n ↦
      (traceEnergy_extensionByZero j ι G n).le)
    (l2Weight_le_l2Weight_of_traceEnergy_le ι _ _ fun n ↦
      (traceEnergy_extensionByZero j ι G n).ge)

/-- The trace energies of the direct image `j_*G` are those of `G` plus the contribution of the
rational points outside `U₀`: `j^* j_* G ≅ G`. -/
theorem traceEnergy_directImage_eq_add (G : WeilSheaf k₀ l U) (n : ℕ) :
    ((directImage j).obj G).traceEnergy ι n = G.traceEnergy ι n +
      ∑ᶠ (y : (X ↘ Spec (CommRingCat.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ n))
        (_ : y.1.base (IsLocalRing.closedPoint _) ∉ Set.range j.base),
        ‖ι (((directImage j).obj G).traceFunction n y)‖ ^ 2 := by
  rw [traceEnergy, finsum_fieldPoints_eq_add j n, traceEnergy]
  congr 1
  exact finsum_congr fun y ↦ by rw [traceFunction_directImage_mapFieldPoints]

end FiniteType

section Curve

/-! ### A dense open of a smooth geometrically connected affine curve -/

variable [IsAffine X] [SmoothOfRelativeDimension 1 (X ↘ Spec (CommRingCat.of k₀))]
  [GeometricallyConnected (X ↘ Spec (CommRingCat.of k₀))] [IsDominant j]

/-- A smooth curve over `k₀` is locally of finite type over `k₀`. -/
local instance locallyOfFiniteType_of_smoothCurve :
    LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀)) :=
  haveI := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (CommRingCat.of k₀))
  inferInstance

omit [QuasiCompact j] in
include j in
/-- The geometric facts about the curve `X₀` and its dense open `U₀` used below: `X₀` is an
irreducible noetherian space, and `U₀` is a nonempty smooth geometrically connected affine
curve. -/
private lemma curve_facts :
    IrreducibleSpace X ∧ IsNoetherian X ∧ Nonempty U ∧ IsAffine U ∧
      SmoothOfRelativeDimension 1 (U ↘ Spec (CommRingCat.of k₀)) ∧
      GeometricallyConnected (U ↘ Spec (CommRingCat.of k₀)) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (CommRingCat.of k₀))
  have : GeometricallyIrreducible (X ↘ Spec (CommRingCat.of k₀)) :=
    .of_smooth_of_geometricallyConnected _
  have : Nonempty X :=
    ⟨((X ↘ Spec (CommRingCat.of k₀)).surjective (IsLocalRing.closedPoint k₀)).choose⟩
  have : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (CommRingCat.of k₀))
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (CommRingCat.of k₀))
  have := IsRegular.of_smooth (X ↘ Spec (CommRingCat.of k₀))
  have := IsRegular.irreducibleSpace X
  have : IsNoetherian X := ⟨⟩
  have : Nonempty U := j.denseRange.nonempty_iff.2 ‹_›
  have : IsAffineHom j := isAffineHom_of_isOpenImmersion_of_topologicalKrullDim_le_one j
    (topologicalKrullDim_le_of_smoothOfRelativeDimension (X ↘ Spec (CommRingCat.of k₀)) 1)
  have : Surjective (j ≫ X ↘ Spec (CommRingCat.of k₀)) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary U, Subsingleton.elim (α := Spec (CommRingCat.of k₀)) _ _⟩⟩
  refine ⟨‹_›, ‹_›, ‹_›, isAffine_of_isAffineHom j, ?_, ?_⟩
  · rw [← comp_over j (Spec (CommRingCat.of k₀))]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)
  · rw [← comp_over j (Spec (CommRingCat.of k₀))]
    exact GeometricallyConnected.of_geometricallyIrreducible _

/-- The trace energies of the direct image `j_*G` of a lisse sheaf with weights at most `w`
exceed those of `G` by at most `C q^{nw}`: the boundary consists of finitely many closed points,
at which `j_*G` has weights at most `w` by the boundary semicontinuity of weights. -/
theorem exists_traceEnergy_directImage_le_add {G : WeilSheaf k₀ l U} (hG : G.IsLisse) {w : ℝ}
    (h : G.HasWeightsAtMost ι w) :
    ∃ C : ℝ, ∀ m : ℕ, ((directImage j).obj G).traceEnergy ι m ≤
      G.traceEnergy ι m + C * (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w) := by
  classical
  have hJ : ((directImage j).obj G).HasWeightsAtMost ι w := hasWeightsAtMost_directImage j ι hG h
  -- the boundary is finite, `X₀` being an irreducible noetherian space of dimension one
  have hfin : (Set.range j.base)ᶜ.Finite := by
    obtain ⟨_, _, _, -⟩ := curve_facts (k₀ := k₀) j
    exact j.isOpenEmbedding.isOpen_range.finite_compl_of_topologicalKrullDim_le_one
      (topologicalKrullDim_le_of_smoothOfRelativeDimension (X ↘ Spec (CommRingCat.of k₀)) 1)
      (Set.range_nonempty _)
  let B : Finset X.finitePoints := (hfin.preimage Subtype.val_injective.injOn).toFinset
  have hB (x : X.finitePoints) : x ∈ B ↔ x.1 ∉ Set.range j.base := by
    simp [B]
  let N : ℕ := B.sup fun x ↦ Module.finrank (PadicAlgCl l) (((directImage j).obj G).stalk x).carrier
  let d : ℕ := ∑ x ∈ B, (X ↘ Spec (CommRingCat.of k₀)).degreeOver x.1
  refine ⟨d * N ^ 2, fun m ↦ ?_⟩
  rw [traceEnergy_directImage_eq_add]
  gcongr
  have : Finite (FiniteField.galoisExtension k₀ m) := Module.finite_of_finite k₀
  have := (X ↘ Spec (CommRingCat.of k₀)).finite_fieldPoints (FiniteField.galoisExtension k₀ m)
  set s := {y : (X ↘ Spec (CommRingCat.of k₀)).fieldPoints
    (FiniteField.galoisExtension k₀ m) | y.1.base (IsLocalRing.closedPoint _) ∉ Set.range j.base}
  have hs : s.Finite := Set.toFinite s
  have hq : (0 : ℝ) ≤ Nat.card k₀ := Nat.cast_nonneg _
  -- each boundary term is at most `N² q^{mw}`
  have hterm (y) (hy : y ∈ s) : ‖ι (((directImage j).obj G).traceFunction m y)‖ ^ 2 ≤
      (N : ℝ) ^ 2 * (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w) := by
    have hb := norm_map_traceFunction_le hJ m y
    have hN : Module.finrank (PadicAlgCl l)
        (((directImage j).obj G).stalk (finitePointOfFieldPoint y)).carrier ≤ N :=
      Finset.le_sup (f := fun x ↦ Module.finrank (PadicAlgCl l)
        (((directImage j).obj G).stalk x).carrier) ((hB _).2 hy)
    have hpow : ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ m * ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ m =
        (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w) := by
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hq]
      congr 1
      push_cast
      ring
    have h0 : (0 : ℝ) ≤ ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ m := by positivity
    calc ‖ι (((directImage j).obj G).traceFunction m y)‖ ^ 2
        ≤ ((N : ℝ) * ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ m) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hb.trans (by gcongr)) 2
      _ = _ := by rw [mul_pow, sq (((Nat.card k₀ : ℝ) ^ (w / 2)) ^ m), hpow]
  -- there are at most `d` boundary points
  have hcard : hs.toFinset.card ≤ d := by
    rw [Finset.card_eq_sum_card_fiberwise (f := finitePointOfFieldPoint) (t := B)
      (fun y hy ↦ (hB _).2 (hs.mem_toFinset.1 hy))]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    calc _ ≤ Nat.card {p : (X ↘ Spec (CommRingCat.of k₀)).fieldPoints
          (FiniteField.galoisExtension k₀ m) // p.1.base (IsLocalRing.closedPoint _) = x.1} := by
          rw [← Nat.card_eq_finsetCard]
          refine Nat.card_le_card_of_injective (fun p ↦ ⟨p.1, congrArg Subtype.val
            (Finset.mem_filter.1 p.2).2⟩) fun p p' h ↦
              Subtype.ext (by simpa using congrArg Subtype.val h)
      _ ≤ _ := (X ↘ Spec (CommRingCat.of k₀)).card_fieldPoints_base_eq_le _ x.2
  change ∑ᶠ y ∈ s, _ ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  calc ∑ y ∈ hs.toFinset, ‖ι (((directImage j).obj G).traceFunction m y)‖ ^ 2
      ≤ ∑ _y ∈ hs.toFinset, (N : ℝ) ^ 2 * (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w) :=
        Finset.sum_le_sum fun y hy ↦ hterm y (hs.mem_toFinset.1 hy)
    _ = hs.toFinset.card * ((N : ℝ) ^ 2 * (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ d * ((N : ℝ) ^ 2 * (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w)) := by
        gcongr
    _ = _ := by ring

/-- The extension by zero of a nonzero lisse sheaf `G` on `U₀`, punctually `ι`-pure of weight
`w`, has `L²`-weight `ν(j_!G) = w`. -/
theorem l2Weight_extensionByZero_eq {G : WeilSheaf k₀ l U} (hG : ¬ IsZero G) (hlisse : G.IsLisse)
    {w : ℝ} (hpure : G.IsPunctuallyPureOfWeight ι w) :
    ((extensionByZero j).obj G).l2Weight ι = w := by
  obtain ⟨-, -, -, _, _, _⟩ := curve_facts (k₀ := k₀) j
  have : LocallyOfFiniteType (U ↘ Spec (CommRingCat.of k₀)) :=
    haveI := SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (CommRingCat.of k₀))
    inferInstance
  rw [l2Weight_extensionByZero]
  exact l2Weight_eq_of_isPunctuallyPureOfWeight ι G hG hlisse hpure

/-- The direct image of a nonzero lisse sheaf `G` on `U₀`, punctually `ι`-pure of weight `w`,
has `L²`-weight `ν(j_*G) = w`: its trace energies exceed those of `G` by `O(q^{nw})`. -/
theorem l2Weight_directImage_eq {G : WeilSheaf k₀ l U} (hG : ¬ IsZero G) (hlisse : G.IsLisse)
    {w : ℝ} (hpure : G.IsPunctuallyPureOfWeight ι w) :
    ((directImage j).obj G).l2Weight ι = w := by
  obtain ⟨-, -, -, _, _, _⟩ := curve_facts (k₀ := k₀) j
  have : LocallyOfFiniteType (U ↘ Spec (CommRingCat.of k₀)) :=
    haveI := SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (CommRingCat.of k₀))
    inferInstance
  have hw := l2Weight_eq_of_isPunctuallyPureOfWeight ι G hG hlisse hpure
  have hle : G.l2Weight ι ≤ ((directImage j).obj G).l2Weight ι :=
    l2Weight_le_l2Weight_of_traceEnergy_le ι _ _ fun m ↦ by
      rw [traceEnergy_directImage_eq_add]
      exact le_add_of_nonneg_right (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ sq_nonneg _)
  obtain ⟨C, hC⟩ := exists_traceEnergy_directImage_le_add j ι hlisse hpure.hasWeightsAtMost
  have hge : ((directImage j).obj G).l2Weight ι ≤ max (G.l2Weight ι) ((w - 1 : ℝ) : EReal) :=
    l2Weight_le_max_of_traceEnergy_le_add ι _ _ hC
  rw [hw, max_eq_left (EReal.coe_le_coe_iff.2 (by linarith))] at hge
  exact le_antisymm hge (hw ▸ hle)

/-- *Sums of squared traces of `j_!` and `j_*`*, first clause: let `j : U₀ ↪ X₀` be a dense open
of a smooth geometrically connected affine curve and `G` a nonzero lisse Weil sheaf on `U₀`,
punctually `ι`-pure of weight `w`. Then `ν(j_!G) = ν(j_*G)`.

Blueprint: `corollary-sums-squared-traces-j-shriek--1`. -/
theorem l2Weight_extensionByZero_eq_l2Weight_directImage {G : WeilSheaf k₀ l U}
    (hG : ¬ IsZero G) (hlisse : G.IsLisse) {w : ℝ} (hpure : G.IsPunctuallyPureOfWeight ι w) :
    ((extensionByZero j).obj G).l2Weight ι = ((directImage j).obj G).l2Weight ι := by
  rw [l2Weight_extensionByZero_eq j ι hG hlisse hpure, l2Weight_directImage_eq j ι hG hlisse hpure]

/-- *Sums of squared traces of `j_!` and `j_*`*: let `j : U₀ ↪ X₀` be a dense open of a smooth
geometrically connected affine curve and `G` a nonzero lisse Weil sheaf on `U₀`, punctually
`ι`-pure of weight `w`. Then `ν(j_!G) = ν(j_*G) = w`.

Blueprint: `corollary-sums-squared-traces-j-shriek`. -/
theorem l2Weight_extensionByZero_eq_and_l2Weight_directImage_eq {G : WeilSheaf k₀ l U}
    (hG : ¬ IsZero G) (hlisse : G.IsLisse) {w : ℝ} (hpure : G.IsPunctuallyPureOfWeight ι w) :
    ((extensionByZero j).obj G).l2Weight ι = w ∧ ((directImage j).obj G).l2Weight ι = w :=
  ⟨l2Weight_extensionByZero_eq j ι hG hlisse hpure, l2Weight_directImage_eq j ι hG hlisse hpure⟩

end Curve

end AlgebraicGeometry.WeilSheaf
