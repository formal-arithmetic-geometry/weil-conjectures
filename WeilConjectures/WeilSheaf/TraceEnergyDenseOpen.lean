/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.DeligneLaumon.AffineLine.DenseOpen
public import WeilConjectures.DeligneLaumon.AffineLine.TraceEnergy
public import WeilConjectures.WeilSheaf.ExtensionByZero
public import WeilConjectures.WeilSheaf.ArtinSchreierPurity
public import WeilConjectures.WeilSheaf.FiniteLength
public import WeilConjectures.WeilSheaf.StalkIso

/-!
# Sums of squared traces of `j_!` and `j_*`

Let `j : U₀ ↪ X₀` be a dense open of a smooth geometrically connected affine curve over `k₀`
and `G` a nonzero lisse Weil sheaf on `U₀`, punctually `ι`-pure of weight `w`. Then the
`L²`-weights (the exponents of growth of the sums of squared traces) of the extension by zero
and of the direct image are `ν(j_!G) = ν(j_*G) = w`.

## Main statements

- `AlgebraicGeometry.WeilSheaf.exists_traceEnergy_le_add_of_finite_compl`: if the trace function
  of `F` on `Y₀` restricts to that of `G` on an open `V₀` with finite complement, and `F` has
  weights at most `w`, then `S_m(F) ≤ S_m(G) + C q^{mw}`.
- `AlgebraicGeometry.WeilSheaf.l2Weight_extensionByZero_eq_l2Weight_directImage`:
  `ν(j_!G) = ν(j_*G)`.
- `AlgebraicGeometry.WeilSheaf.l2Weight_directImage_of_isPunctuallyPureOfWeight`: `ν(j_*G) = w`.
- `AlgebraicGeometry.WeilSheaf.l2Weight_extensionByZero_and_l2Weight_directImage`:
  `ν(j_!G) = w` and `ν(j_*G) = w`.

## Implementation notes

The open `U₀` need not be affine as stated, so the `L²`-rigidity
`AlgebraicGeometry.WeilSheaf.l2Weight_eq_of_isPunctuallyPureOfWeight` is applied on a nonempty
basic open `V₀ ⊆ U₀` of the affine curve `X₀`, which is affine. Both `j_!G` and `j_*G` have
the trace function of `G` on `U₀`, hence of `G|_{V₀}` on `V₀`, and weights at most `w` on all
of `X₀` (`AlgebraicGeometry.WeilSheaf.HasWeightsAtMost.extensionByZero` and the boundary
semicontinuity `AlgebraicGeometry.WeilSheaf.hasWeightsAtMost_directImage`). The complement of
`V₀` is a finite set of closed points, whose contribution to the trace energies is `O(q^{mw})`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace WeilSheaf

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

section OpenImmersion

variable {V Y : Scheme.{u}} [V.Over (Spec (CommRingCat.of k₀))]
  [Y.Over (Spec (CommRingCat.of k₀))] (φ : V ⟶ Y) [IsOpenImmersion φ]
  [φ.IsOver (Spec (CommRingCat.of k₀))]

omit [Finite k₀] in
/-- The rational points of `Y₀` whose closed point lies in the open `V₀` are the images of the
rational points of `V₀`. -/
theorem mem_range_mapFieldPoints_iff_of_isOpenImmersion (m : ℕ)
    (y : (Y ↘ Spec (CommRingCat.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ m)) :
    y ∈ Set.range (φ.mapFieldPoints (k₀ := k₀) (FiniteField.galoisExtension k₀ m)) ↔
      y.1.base (IsLocalRing.closedPoint _) ∈ Set.range φ.base := by
  constructor
  · rintro ⟨y', rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨u, hu⟩
    have hr : Set.range y.1.base ⊆ Set.range φ.base := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint _)]
      exact ⟨u, hu⟩
    refine ⟨⟨IsOpenImmersion.lift φ y.1 hr, ?_⟩, Subtype.ext (IsOpenImmersion.lift_fac _ _ _)⟩
    rw [← comp_over φ (Spec (CommRingCat.of k₀)), ← Category.assoc, IsOpenImmersion.lift_fac]
    exact y.2

variable [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (Y ↘ Spec (CommRingCat.of k₀))]

/-- If the trace function of `F` on `Y₀` restricts to that of `G` on the open `V₀`, the trace
energy of `F` is that of `G` plus the contribution of the rational points outside `V₀`. -/
theorem traceEnergy_eq_add_of_traceFunction_mapFieldPoints (ι : PadicAlgCl l →+* ℂ)
    {F : WeilSheaf k₀ l Y} {G : WeilSheaf k₀ l V}
    (h : ∀ (m : ℕ) (y : (V ↘ Spec (CommRingCat.of k₀)).fieldPoints
      (FiniteField.galoisExtension k₀ m)),
      F.traceFunction m (φ.mapFieldPoints _ y) = G.traceFunction m y) (m : ℕ) :
    F.traceEnergy ι m = G.traceEnergy ι m +
      ∑ᶠ (y : (Y ↘ Spec (CommRingCat.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ m))
        (_ : y.1.base (IsLocalRing.closedPoint _) ∉ Set.range φ.base),
        ‖ι (F.traceFunction m y)‖ ^ 2 := by
  have : Finite (FiniteField.galoisExtension k₀ m) := Module.finite_of_finite k₀
  have := (Y ↘ Spec (CommRingCat.of k₀)).finite_fieldPoints (FiniteField.galoisExtension k₀ m)
  set s := Set.range (φ.mapFieldPoints (k₀ := k₀) (FiniteField.galoisExtension k₀ m))
  rw [traceEnergy, ← finsum_mem_univ, ← Set.union_compl_self s,
    finsum_mem_union disjoint_compl_right.symm.symm (Set.toFinite _) (Set.toFinite _),
    finsum_mem_range (Scheme.Hom.mapFieldPoints_injective φ)]
  congr 1
  · exact finsum_congr fun y ↦ by rw [h]
  · refine finsum_congr fun y ↦ ?_
    rw [Set.mem_compl_iff, mem_range_mapFieldPoints_iff_of_isOpenImmersion]

/-- If the trace function of `F` on `Y₀` restricts to that of `G` on the open `V₀`, the trace
energies of `G` are at most those of `F`. -/
theorem traceEnergy_le_of_traceFunction_mapFieldPoints (ι : PadicAlgCl l →+* ℂ)
    {F : WeilSheaf k₀ l Y} {G : WeilSheaf k₀ l V}
    (h : ∀ (m : ℕ) (y : (V ↘ Spec (CommRingCat.of k₀)).fieldPoints
      (FiniteField.galoisExtension k₀ m)),
      F.traceFunction m (φ.mapFieldPoints _ y) = G.traceFunction m y) (m : ℕ) :
    G.traceEnergy ι m ≤ F.traceEnergy ι m := by
  rw [traceEnergy_eq_add_of_traceFunction_mapFieldPoints φ ι h]
  exact le_add_of_nonneg_right (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ sq_nonneg _)

/-- If the trace function of `F` on `Y₀` restricts to that of `G` on an open `V₀` with finite
complement, and `F` has weights at most `w`, then `S_m(F) ≤ S_m(G) + C q^{mw}`: there are at
most `d = ∑ deg s` rational points over the complement, each contributing at most
`N² q^{mw}`, `N` the largest rank of `F` there. -/
theorem exists_traceEnergy_le_add_of_finite_compl (ι : PadicAlgCl l →+* ℂ)
    {F : WeilSheaf k₀ l Y} {G : WeilSheaf k₀ l V}
    (h : ∀ (m : ℕ) (y : (V ↘ Spec (CommRingCat.of k₀)).fieldPoints
      (FiniteField.galoisExtension k₀ m)),
      F.traceFunction m (φ.mapFieldPoints _ y) = G.traceFunction m y)
    {w : ℝ} (hF : F.HasWeightsAtMost ι w) (hfin : (Set.range φ.base)ᶜ.Finite) :
    ∃ C : ℝ, ∀ m : ℕ, F.traceEnergy ι m ≤
      G.traceEnergy ι m + C * (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w) := by
  classical
  let B : Finset Y.finitePoints := (hfin.preimage Subtype.val_injective.injOn).toFinset
  have hB (x : Y.finitePoints) : x ∈ B ↔ x.1 ∉ Set.range φ.base := by
    simp [B]
  let N : ℕ := B.sup fun x ↦ Module.finrank (PadicAlgCl l) (F.stalk x).carrier
  let d : ℕ := ∑ x ∈ B, (Y ↘ Spec (CommRingCat.of k₀)).degreeOver x.1
  refine ⟨d * N ^ 2, fun m ↦ ?_⟩
  rw [traceEnergy_eq_add_of_traceFunction_mapFieldPoints φ ι h, add_le_add_iff_left]
  have : Finite (FiniteField.galoisExtension k₀ m) := Module.finite_of_finite k₀
  have := (Y ↘ Spec (CommRingCat.of k₀)).finite_fieldPoints (FiniteField.galoisExtension k₀ m)
  set s := {y : (Y ↘ Spec (CommRingCat.of k₀)).fieldPoints
    (FiniteField.galoisExtension k₀ m) | y.1.base (IsLocalRing.closedPoint _) ∉ Set.range φ.base}
  have hs : s.Finite := Set.toFinite s
  have hq : (0 : ℝ) ≤ Nat.card k₀ := Nat.cast_nonneg _
  -- each term over the complement is at most `N² q^{mw}`
  have hterm (y) (hy : y ∈ s) : ‖ι (F.traceFunction m y)‖ ^ 2 ≤
      (N : ℝ) ^ 2 * (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w) := by
    have hb := norm_map_traceFunction_le hF m y
    have hN : Module.finrank (PadicAlgCl l) (F.stalk (finitePointOfFieldPoint y)).carrier ≤ N :=
      Finset.le_sup (f := fun x ↦ Module.finrank (PadicAlgCl l) (F.stalk x).carrier)
        ((hB _).2 hy)
    have hpow : ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ m * ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ m =
        (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w) := by
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hq]
      congr 1
      push_cast
      ring
    have h0 : (0 : ℝ) ≤ ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ m := by positivity
    calc ‖ι (F.traceFunction m y)‖ ^ 2
        ≤ ((N : ℝ) * ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ m) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hb.trans (by gcongr)) 2
      _ = _ := by rw [mul_pow, sq (((Nat.card k₀ : ℝ) ^ (w / 2)) ^ m), hpow]
  -- there are at most `d` rational points over the complement
  have hcard : hs.toFinset.card ≤ d := by
    rw [Finset.card_eq_sum_card_fiberwise (f := finitePointOfFieldPoint) (t := B)
      (fun y hy ↦ (hB _).2 (hs.mem_toFinset.1 hy))]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    calc _ ≤ Nat.card {p : (Y ↘ Spec (CommRingCat.of k₀)).fieldPoints
          (FiniteField.galoisExtension k₀ m) // p.1.base (IsLocalRing.closedPoint _) = x.1} := by
          rw [← Nat.card_eq_finsetCard]
          refine Nat.card_le_card_of_injective (fun p ↦ ⟨p.1, congrArg Subtype.val
            (Finset.mem_filter.1 p.2).2⟩) fun p p' h ↦
              Subtype.ext (by simpa using congrArg Subtype.val h)
      _ ≤ _ := (Y ↘ Spec (CommRingCat.of k₀)).card_fieldPoints_base_eq_le _ x.2
  change ∑ᶠ y ∈ s, _ ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  calc ∑ y ∈ hs.toFinset, ‖ι (F.traceFunction m y)‖ ^ 2
      ≤ ∑ _y ∈ hs.toFinset, (N : ℝ) ^ 2 * (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w) :=
        Finset.sum_le_sum fun y hy ↦ hterm y (hs.mem_toFinset.1 hy)
    _ = hs.toFinset.card * ((N : ℝ) ^ 2 * (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ d * ((N : ℝ) ^ 2 * (Nat.card k₀ : ℝ) ^ ((m : ℝ) * w)) := by
        gcongr
    _ = _ := by ring

end OpenImmersion

section DenseOpen

variable {X U : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))] [U.Over (Spec (CommRingCat.of k₀))]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (CommRingCat.of k₀))]

/-- The trace function of the extension by zero `j_!G` at a rational point of `U₀` is that of
`G`: the stalks and local Frobenius agree there. -/
theorem traceFunction_extensionByZero_mapFieldPoints
    [LocallyOfFiniteType (U ↘ Spec (CommRingCat.of k₀))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))] (G : WeilSheaf k₀ l U) (m : ℕ)
    (y : (U ↘ Spec (CommRingCat.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ m)) :
    ((extensionByZero j).obj G).traceFunction m (j.mapFieldPoints _ y) =
      G.traceFunction m y := by
  rw [traceFunction_eq_trace, traceFunction_eq_trace]
  obtain ⟨e⟩ := nonempty_equiv_stalk_extensionByZero j G (finitePointOfFieldPoint y)
  have hx : finitePointOfFieldPoint (j.mapFieldPoints _ y) =
      ⟨j.base (finitePointOfFieldPoint y).1,
        (Scheme.Hom.mem_finitePoints_iff_of_isIso j _).2 (finitePointOfFieldPoint y).2⟩ :=
    Subtype.ext rfl
  rw [hx, e.trace_frobeniusEnd_pow, degreeOver_base_eq]

/-- The trace function of the direct image `j_*G` at a rational point of `U₀` is that of `G`:
`j^* j_* G ≅ G`. -/
theorem traceFunction_directImage_mapFieldPoints
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))] (G : WeilSheaf k₀ l U) (m : ℕ)
    (y : (U ↘ Spec (CommRingCat.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ m)) :
    ((directImage j).obj G).traceFunction m (j.mapFieldPoints _ y) = G.traceFunction m y := by
  have h : (directImage j).obj G = (lowerStar j).obj G := rfl
  rw [h, ← traceFunction_upperStar]
  exact traceFunction_eq_of_iso (upperStarDirectImageIso j G) m y

variable [IsAffine X] [SmoothOfRelativeDimension 1 (X ↘ Spec (CommRingCat.of k₀))]
  [GeometricallyConnected (X ↘ Spec (CommRingCat.of k₀))] [IsDominant j]

/-- A smooth curve `X₀` is locally of finite type over `k₀`. -/
local instance locallyOfFiniteType_traceEnergyDenseOpen :
    LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀)) :=
  haveI := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (CommRingCat.of k₀))
  inferInstance

omit [QuasiCompact j] [IsDominant j] in
/-- A Weil sheaf `F` on the smooth geometrically connected affine curve `X₀` with weights at
most `w`, whose trace function restricts on the dense open `U₀` to that of a nonzero lisse sheaf
`G` punctually `ι`-pure of weight `w`, has `L²`-weight `ν(F) = w`.

On a nonempty affine basic open `V₀ ⊆ U₀` the rigidity gives `ν(G|_{V₀}) = w`; the trace
energies of `F` are at least those of `G|_{V₀}` and exceed them by at most `C q^{mw}`. -/
theorem l2Weight_eq_of_traceFunction_mapFieldPoints (ι : PadicAlgCl l →+* ℂ)
    {F : WeilSheaf k₀ l X} {G : WeilSheaf k₀ l U}
    (h : ∀ (m : ℕ) (y : (U ↘ Spec (CommRingCat.of k₀)).fieldPoints
      (FiniteField.galoisExtension k₀ m)),
      F.traceFunction m (j.mapFieldPoints _ y) = G.traceFunction m y)
    (hG : G.IsLisse) (hG0 : ¬ IsZero G) {w : ℝ} (hpure : G.IsPunctuallyPureOfWeight ι w)
    (hF : F.HasWeightsAtMost ι w) :
    F.l2Weight ι = w := by
  have : Smooth (X ↘ Spec (CommRingCat.of k₀)) :=
    SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (CommRingCat.of k₀))
  have : GeometricallyIrreducible (X ↘ Spec (CommRingCat.of k₀)) :=
    GeometricallyIrreducible.of_smooth_of_geometricallyConnected _
  have : IrreducibleSpace X :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := X ↘ Spec (.of k₀))
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))
  have : LocallyOfFiniteType (U ↘ Spec (CommRingCat.of k₀)) := by
    rw [← comp_over j]; infer_instance
  -- a nonempty affine basic open `V₀ ⊆ U₀`
  obtain ⟨z, -⟩ := G.exists_nontrivial_stalk_of_not_isZero hG0
  obtain ⟨f, hfU, hzf⟩ := (isAffineOpen_top X).exists_basicOpen_le
    (V := j.opensRange) ⟨j.base z.1, z.1, rfl⟩ trivial
  set W := X.basicOpen f
  have : IsAffine W := (isAffineOpen_top X).basicOpen f
  have : Nonempty W := ⟨⟨_, hzf⟩⟩
  have : LocallyOfFiniteType (W.toScheme ↘ Spec (.of k₀)) := Scheme.Opens.locallyOfFiniteType W
  have : SmoothOfRelativeDimension 1 (W.toScheme ↘ Spec (.of k₀)) :=
    Scheme.Opens.smoothOfRelativeDimension_one W
  have : GeometricallyIrreducible (W.toScheme ↘ Spec (.of k₀)) :=
    Scheme.Opens.geometricallyIrreducible W
  have : GeometricallyConnected (W.toScheme ↘ Spec (.of k₀)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have : QuasiCompact (W.toScheme ↘ Spec (.of k₀)) := inferInstance
  -- the open immersion `i : V₀ ⟶ U₀` and the restriction `G|_{V₀}`
  have hWU : Set.range W.ι.base ⊆ Set.range j.base := by
    rw [Scheme.Opens.range_ι]
    exact hfU
  let i : W.toScheme ⟶ U := IsOpenImmersion.lift j W.ι hWU
  have hij : i ≫ j = W.ι := IsOpenImmersion.lift_fac _ _ _
  have : i.IsOver (Spec (CommRingCat.of k₀)) := by
    refine (Scheme.Hom.isOver_iff (Spec (CommRingCat.of k₀))).2 ?_
    rw [← comp_over j (Spec (CommRingCat.of k₀)), ← Category.assoc, hij, comp_over]
  set G' := (upperStar i).obj G
  have hG'0 : ¬ IsZero G' := by
    obtain ⟨v, hv⟩ := (W.toScheme ↘ Spec (CommRingCat.of k₀)).exists_mem_finitePoints
    intro h0
    have := subsingleton_stalk_of_isZero h0 ⟨v, hv⟩
    have hrk := finrank_stalk_upperStar i G ⟨v, hv⟩
    rw [Module.finrank_zero_of_subsingleton] at hrk
    have : Nonempty U := ⟨i.base v⟩
    have : GeometricallyIrreducible (U ↘ Spec (.of k₀)) := by
      rw [← comp_over j]
      exact GeometricallyIrreducible.comp_of_isOpenImmersion j _
    have : Smooth (U ↘ Spec (.of k₀)) := by
      rw [← comp_over j]; infer_instance
    have := irreducibleSpace_geometricFiber_of_smooth (k₀ := k₀) U
    have : Nontrivial (G.stalk ⟨i.base v, Scheme.Hom.map_mem_finitePoints i hv⟩).carrier :=
      hG.nontrivial_stalk hG0 _
    exact Module.finrank_pos.ne hrk
  have hw : G'.l2Weight ι = w :=
    l2Weight_eq_of_isPunctuallyPureOfWeight ι G' hG'0 (hG.upperStar i) (hpure.upperStar i)
  -- the trace function of `F` restricts to that of `G|_{V₀}`
  have hFW : ∀ (m : ℕ) (y : (W.toScheme ↘ Spec (CommRingCat.of k₀)).fieldPoints
      (FiniteField.galoisExtension k₀ m)),
      F.traceFunction m (W.ι.mapFieldPoints _ y) = G'.traceFunction m y := fun m y ↦ by
    have : W.ι.mapFieldPoints (k₀ := k₀) _ y = j.mapFieldPoints _ (i.mapFieldPoints _ y) :=
      Subtype.ext (by simp [hij])
    rw [this, h, traceFunction_upperStar]
  -- the complement of `V₀` is finite
  have hfin : (Set.range W.ι.base)ᶜ.Finite := by
    rw [Scheme.Opens.range_ι]
    exact W.isOpen.finite_compl_of_topologicalKrullDim_le_one
      (topologicalKrullDim_le_of_smoothOfRelativeDimension (X ↘ Spec (CommRingCat.of k₀)) 1)
      ⟨_, hzf⟩
  have hle : G'.l2Weight ι ≤ F.l2Weight ι :=
    l2Weight_le_l2Weight_of_traceEnergy_le ι _ _
      (traceEnergy_le_of_traceFunction_mapFieldPoints W.ι ι hFW)
  obtain ⟨C, hC⟩ := exists_traceEnergy_le_add_of_finite_compl W.ι ι hFW hF hfin
  have hge : F.l2Weight ι ≤ max (G'.l2Weight ι) ((w - 1 : ℝ) : EReal) :=
    l2Weight_le_max_of_traceEnergy_le_add ι _ _ hC
  rw [hw, max_eq_left (EReal.coe_le_coe_iff.2 (by linarith))] at hge
  exact le_antisymm hge (hw ▸ hle)

/-- **`ν(j_*G) = w`.** Let `j : U₀ ↪ X₀` be a dense open of a smooth geometrically connected
affine curve and `G` a nonzero lisse Weil sheaf on `U₀`, punctually `ι`-pure of weight `w`.
Then the `L²`-weight of the direct image is `ν(j_*G) = w`.

This is clause `corollary-sums-squared-traces-j-shriek--2`; the case of the affine line is
`AlgebraicGeometry.WeilSheaf.LisseOnDenseOpen.l2Weight_directImage`. -/
theorem l2Weight_directImage_of_isPunctuallyPureOfWeight (ι : PadicAlgCl l →+* ℂ)
    {G : WeilSheaf k₀ l U} (hG : G.IsLisse) (hG0 : ¬ IsZero G) {w : ℝ}
    (hpure : G.IsPunctuallyPureOfWeight ι w) :
    ((directImage j).obj G).l2Weight ι = w :=
  l2Weight_eq_of_traceFunction_mapFieldPoints j ι
    (traceFunction_directImage_mapFieldPoints j G) hG hG0 hpure
    (hasWeightsAtMost_directImage j ι hG hpure.hasWeightsAtMost)

omit [IsDominant j] in
/-- **`ν(j_!G) = w`.** Let `j : U₀ ↪ X₀` be a quasi-compact open of a smooth geometrically
connected affine curve and `G` a nonzero lisse Weil sheaf on `U₀`, punctually `ι`-pure of weight
`w`. Then the `L²`-weight of the extension by zero is `ν(j_!G) = w`; `U₀` is automatically
dense, being nonempty. -/
theorem l2Weight_extensionByZero_of_isPunctuallyPureOfWeight (ι : PadicAlgCl l →+* ℂ)
    {G : WeilSheaf k₀ l U} (hG : G.IsLisse) (hG0 : ¬ IsZero G) {w : ℝ}
    (hpure : G.IsPunctuallyPureOfWeight ι w) :
    ((extensionByZero j).obj G).l2Weight ι = w :=
  have : LocallyOfFiniteType (U ↘ Spec (CommRingCat.of k₀)) := by
    rw [← comp_over j]; infer_instance
  l2Weight_eq_of_traceFunction_mapFieldPoints j ι
    (traceFunction_extensionByZero_mapFieldPoints j G) hG hG0 hpure
    (hpure.hasWeightsAtMost.extensionByZero j)

/-- **`ν(j_!G) = ν(j_*G)`.** Let `j : U₀ ↪ X₀` be a dense open of a smooth geometrically
connected affine curve and `G` a nonzero lisse Weil sheaf on `U₀`, punctually `ι`-pure of weight
`w`. Then the extension by zero and the direct image have the same `L²`-weight.

This is clause `corollary-sums-squared-traces-j-shriek--1`. -/
theorem l2Weight_extensionByZero_eq_l2Weight_directImage (ι : PadicAlgCl l →+* ℂ)
    {G : WeilSheaf k₀ l U} (hG : G.IsLisse) (hG0 : ¬ IsZero G) {w : ℝ}
    (hpure : G.IsPunctuallyPureOfWeight ι w) :
    ((extensionByZero j).obj G).l2Weight ι = ((directImage j).obj G).l2Weight ι := by
  rw [l2Weight_extensionByZero_of_isPunctuallyPureOfWeight j ι hG hG0 hpure,
    l2Weight_directImage_of_isPunctuallyPureOfWeight j ι hG hG0 hpure]

/-- **Sums of squared traces of `j_!` and `j_*`.** Let `j : U₀ ↪ X₀` be a dense open of a smooth
geometrically connected affine curve and `G` a nonzero lisse Weil sheaf on `U₀`, punctually
`ι`-pure of weight `w`. Then `ν(j_!G) = ν(j_*G) = w`.

This is `corollary-sums-squared-traces-j-shriek`. -/
theorem l2Weight_extensionByZero_and_l2Weight_directImage (ι : PadicAlgCl l →+* ℂ)
    {G : WeilSheaf k₀ l U} (hG : G.IsLisse) (hG0 : ¬ IsZero G) {w : ℝ}
    (hpure : G.IsPunctuallyPureOfWeight ι w) :
    ((extensionByZero j).obj G).l2Weight ι = w ∧ ((directImage j).obj G).l2Weight ι = w :=
  ⟨l2Weight_extensionByZero_of_isPunctuallyPureOfWeight j ι hG hG0 hpure,
    l2Weight_directImage_of_isPunctuallyPureOfWeight j ι hG hG0 hpure⟩

end DenseOpen

end WeilSheaf

end AlgebraicGeometry
