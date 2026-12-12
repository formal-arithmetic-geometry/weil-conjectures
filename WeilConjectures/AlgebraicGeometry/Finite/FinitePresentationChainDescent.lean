/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Limits
import WeilConjectures.AlgebraicGeometry.Finite.FinitePresentationFamilyDescent
import WeilConjectures.AlgebraicGeometry.Finite.FinitePresentationArrowsDescent
import WeilConjectures.Mathlib.AlgebraicGeometry.AffineTransitionLimit
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import WeilConjectures.AlgebraicGeometry.Curve.GenericModelAux
import WeilConjectures.AlgebraicGeometry.DescendFinite
import WeilConjectures.AlgebraicGeometry.DescendSurjective
import WeilConjectures.AlgebraicGeometry.EtaleInverseLimitDescent
import WeilConjectures.AlgebraicGeometry.EventuallyProper
import WeilConjectures.AlgebraicGeometry.IsOpenImmersion.OpenImmersionInverseLimitDescent
import WeilConjectures.AlgebraicGeometry.ProperBaseChange.DescendSmoothQcqs
import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Fintype.Shrink

/-!
# Common-stage descent of finite chains with a finite comparison

## References

* Stacks Project, Limits, Tags 01ZM, 01ZO, 07RR, 07RP, 0EUU, 0C0C and 081F
* Stacks Project, More on Morphisms, Tag 0GK7 (the diagram-descent paragraph)
-/

@[expose] public section

universe u v
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry

private theorem chain_over_square {S R : Scheme.{u}} (b : R ⟶ S)
    {X Y : Over S} (f : X ⟶ Y) :
    IsPullback (pullback.fst X.hom b) ((Over.pullback b).map f).left f.left
      (pullback.fst Y.hom b) := by
  refine IsPullback.of_bot ?_ (by simp) (IsPullback.of_hasPullback Y.hom b)
  simpa [Over.w f] using IsPullback.of_hasPullback X.hom b

private theorem chain_property_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {S R : Scheme.{u}} (b : R ⟶ S) {X Y : Over S} (f : X ⟶ Y)
    {X' Y' : Scheme.{u}} (x : X' ⟶ X.left) (y : Y' ⟶ Y.left)
    (px : X' ⟶ R) (py : Y' ⟶ R) (g : X' ⟶ Y')
    (hx : IsPullback x px X.hom b) (hy : IsPullback y py Y.hom b)
    (hxy : g ≫ y = x ≫ f.left) (hg : g ≫ py = px) :
    P ((Over.pullback b).map f).left ↔ P g := by
  have he : hx.isoPullback.hom ≫ ((Over.pullback b).map f).left =
      g ≫ hy.isoPullback.hom := by
    apply pullback.hom_ext
    · simpa [Over.pullback_map_left] using hxy.symm
    · simpa [Over.pullback_map_left] using hg.symm
  rw [← P.cancel_left_of_respectsIso hx.isoPullback.hom _, he,
    P.cancel_right_of_respectsIso]

private theorem chain_property_comp (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {S T R : Scheme.{u}}
    (p : T ⟶ S) (q : R ⟶ T) {X Y : Over S} (f : X ⟶ Y)
    (hf : P ((Over.pullback p).map f).left) :
    P ((Over.pullback (q ≫ p)).map f).left := by
  let a := pullback.map X.hom (q ≫ p) X.hom p (𝟙 _) q (𝟙 _) (by simp) (by simp)
  let b := pullback.map Y.hom (q ≫ p) Y.hom p (𝟙 _) q (𝟙 _) (by simp) (by simp)
  have h : IsPullback a ((Over.pullback (q ≫ p)).map f).left
      ((Over.pullback p).map f).left b := by
    apply IsPullback.flip
    apply IsPullback.of_bot (t := (chain_over_square p f).flip) (s := ?_) ?_
    · simpa [a, b] using (chain_over_square (q ≫ p) f).flip
    · apply pullback.hom_ext <;> simp [a, b, Over.pullback_map_left]
  exact P.of_isPullback h hf

private theorem chain_eventually (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange]
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (D : Iᵒᵖ ⥤ Scheme.{u}) (i₀ : I)
    {X Y : Over (D.obj (op i₀))} (f : X ⟶ Y)
    (h : ∃ (i : I) (hi : i₀ ≤ i),
      P ((Over.pullback (D.map (homOfLE hi).op)).map f).left) :
    ∀ᶠ i in Filter.atTop, ∀ hi : i₀ ≤ i,
      P ((Over.pullback (D.map (homOfLE hi).op)).map f).left := by
  obtain ⟨i, hi, hP⟩ := h
  apply Filter.eventually_atTop.mpr
  refine ⟨i, fun j hij hj ↦ ?_⟩
  have he : D.map (homOfLE hj).op =
      D.map (homOfLE hij).op ≫ D.map (homOfLE hi).op := by
    rw [← D.map_comp]
    congr 1
  rw [he]
  exact chain_property_comp P _ _ f hP

private theorem chain_proper_stage
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : Iᵒᵖ ⥤ Scheme.{u})
    [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj (op i₀))] [QuasiSeparatedSpace (D.obj (op i₀))]
    (X Y : Over (D.obj (op i₀)))
    [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    [CompactSpace Y.left] [QuasiSeparatedSpace Y.left]
    (f : X ⟶ Y) [LocallyOfFiniteType f.left]
    (hf : IsProper ((Over.pullback (c.π.app (op i₀))).map f).left) :
    ∃ (i : I) (hi : i₀ ≤ i),
      IsProper ((Over.pullback (D.map (homOfLE hi).op)).map f).left := by
  have hf' : IsProper (pullback.map X.hom (c.π.app (op i₀)) Y.hom
      (c.π.app (op i₀)) f.left (𝟙 _) (𝟙 _) (by simp [Over.w f]) (by simp)) := by
    simpa [Over.pullback_map_left, pullback.map] using hf
  obtain ⟨i, hi, h⟩ := exists_isProper_baseChange_of_isLimit D c hc i₀
    X.hom Y.hom f.left (Over.w f) hf'
  refine ⟨i, hi, ?_⟩
  simpa [Over.pullback_map_left, pullback.map] using h

/-- Descend edges between specified vertex models. No equations between different
edges are imposed; all edges are morphisms over the base. -/
private theorem chain_descend_edges
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u})
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i : I, CompactSpace (D.obj i)]
    [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c) (i : I)
    {J : Type v} (V : J → Scheme.{u}) (q : ∀ a, V a ⟶ D.obj i)
    [∀ a, LocallyOfFinitePresentation (q a)] [∀ a, QuasiCompact (q a)]
    [∀ a, QuasiSeparated (q a)]
    (X : J → Scheme.{u}) (p : ∀ a, X a ⟶ c.pt) (h : ∀ a, X a ⟶ V a)
    (H : ∀ a, IsPullback (h a) (p a) (q a) (c.π.app i))
    {K : Type v} [Finite K] (s t : K → J)
    (f : ∀ a, X (s a) ⟶ X (t a)) (hf : ∀ a, f a ≫ p (t a) = p (s a)) :
    ∃ (j : I) (b : j ⟶ i)
      (g : ∀ a, pullback (q (s a)) (D.map b) ⟶ pullback (q (t a)) (D.map b)),
      (∀ a, g a ≫ pullback.snd _ _ = pullback.snd _ _) ∧
      ∀ a, isPullbackLift D c b (H (s a)) ≫ g a =
        f a ≫ isPullbackLift D c b (H (t a)) := by
  let ψ (a : K) : pullback (q (s a)) (c.π.app i) ⟶ V (t a) :=
    (H (s a)).isoPullback.inv ≫ f a ≫ h (t a)
  have hψ (a : K) : ψ a ≫ q (t a) =
      pullback.fst (q (s a)) (c.π.app i) ≫ q (s a) := by
    calc
      ψ a ≫ q (t a) =
          (H (s a)).isoPullback.inv ≫ f a ≫ p (t a) ≫ c.π.app i := by
        simp only [ψ, Category.assoc, (H (t a)).w]
      _ = (H (s a)).isoPullback.inv ≫ p (s a) ≫ c.π.app i := by
        rw [← Category.assoc (f a), hf a]
      _ = pullback.snd (q (s a)) (c.π.app i) ≫ c.π.app i := by
        rw [← Category.assoc, IsPullback.isoPullback_inv_snd]
      _ = _ := pullback.condition.symm
  obtain ⟨j, b, θ, hθ, heq⟩ := exists_finitePresentation_arrows_stage D c hc i
    (fun a ↦ V (s a)) (fun a ↦ V (t a)) (fun a ↦ q (s a)) (fun a ↦ q (t a)) ψ hψ
  let g (a : K) := pullback.lift (θ a) (pullback.snd (q (s a)) (D.map b))
    (hθ a |>.trans (pullback.condition))
  refine ⟨j, b, g, fun a ↦ by simp [g], fun a ↦ ?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, g, pullback.lift_fst]
    have he : isPullbackLift D c b (H (s a)) =
        (H (s a)).isoPullback.hom ≫
          pullback.map (q (s a)) (c.π.app i) (q (s a)) (D.map b)
            (𝟙 _) (c.π.app j) (𝟙 _) (by simp) (by simp) := by
      apply pullback.hom_ext <;> simp
    rw [he, Category.assoc, heq a]
    simp [ψ]
  · simp only [Category.assoc, g, pullback.lift_snd, isPullbackLift_snd]
    simpa only [Category.assoc] using
      congrArg (fun z ↦ z ≫ c.π.app j) (hf a).symm

private theorem chain_lift_natural
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u})
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    (c : Cone D) {i j : I} (b : j ⟶ i)
    {X Y : Over (D.obj i)} (f : X ⟶ Y)
    {X' Y' : Scheme.{u}} (x : X' ⟶ X.left) (y : Y' ⟶ Y.left)
    (px : X' ⟶ c.pt) (py : Y' ⟶ c.pt) (g : X' ⟶ Y')
    (hx : IsPullback x px X.hom (c.π.app i))
    (hy : IsPullback y py Y.hom (c.π.app i))
    (hxy : x ≫ f.left = g ≫ y) (hg : g ≫ py = px) :
    isPullbackLift D c b hx ≫ ((Over.pullback (D.map b)).map f).left =
      g ≫ isPullbackLift D c b hy := by
  apply pullback.hom_ext
  · simpa only [Category.assoc, Over.pullback_map_left, pullback.lift_fst,
      isPullbackLift_fst_assoc, isPullbackLift_fst] using hxy
  · simpa only [Category.assoc, Over.pullback_map_left, pullback.lift_snd,
      isPullbackLift_snd] using
      congrArg (fun m ↦ m ≫ c.π.app j) hg.symm

private theorem chain_sigma_compact {J : Type v} [Finite J]
    (V : J → Scheme.{u}) [∀ a, CompactSpace (V a)] : CompactSpace (∐ V : Scheme.{u}) := by
  let V' (k : Shrink.{u} J) := V ((equivShrink.{u, v} J).symm k)
  let e : (∐ V') ≅ ∐ V := Sigma.reindex (equivShrink.{u, v} J).symm V
  exact ((sigmaMk V').trans (Scheme.homeoOfIso e)).compactSpace

private theorem chain_sigma_qs {J : Type v} [Finite J]
    (V : J → Scheme.{u}) [∀ a, QuasiSeparatedSpace (V a)] :
    QuasiSeparatedSpace (∐ V : Scheme.{u}) := by
  classical
  let V' (k : Shrink.{u} J) := V ((equivShrink.{u, v} J).symm k)
  let e : (∐ V') ≅ ∐ V := Sigma.reindex (equivShrink.{u, v} J).symm V
  have hqs : QuasiSeparatedSpace (Σ a, V' a) := by
    constructor
    intro U W hU hcU hW hcW
    have h (a : Shrink.{u} J) : IsCompact (Sigma.mk a ⁻¹' (U ∩ W)) := by
      rw [Set.preimage_inter]
      exact QuasiSeparatedSpace.inter_isCompact _ _
        (hU.preimage continuous_sigmaMk)
        (Topology.IsClosedEmbedding.sigmaMk.isCompact_preimage hcU)
        (hW.preimage continuous_sigmaMk)
        (Topology.IsClosedEmbedding.sigmaMk.isCompact_preimage hcW)
    have he : U ∩ W = ⋃ a, Sigma.mk a '' (Sigma.mk a ⁻¹' (U ∩ W)) := by
      apply Set.Subset.antisymm
      · rintro ⟨a, x⟩ hx
        exact Set.mem_iUnion.mpr ⟨a, x, hx, rfl⟩
      · rintro x hx
        obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
        exact hy
    rw [he]
    exact isCompact_iUnion fun a ↦ (h a).image continuous_sigmaMk
  exact (quasiSeparatedSpace_congr ((sigmaMk V').trans (Scheme.homeoOfIso e))).mp hqs

private theorem chain_fp_arrow {S : Scheme.{u}} (X Y : Over S) (f : X ⟶ Y)
    [LocallyOfFinitePresentation X.hom] [LocallyOfFinitePresentation Y.hom] :
    LocallyOfFinitePresentation f.left := by
  have : LocallyOfFinitePresentation (f.left ≫ Y.hom) := by
    rw [Over.w f]
    infer_instance
  exact locallyOfFinitePresentation_of_comp f.left Y.hom

/-- Finite-presentation models at a stage `i` of the chains `A → B → C → lim D` and of the
finite map out of `∐ A`, which recover the given data after base change to the limit. -/
private structure ChainStage {I : Type u} [Preorder I] (D : Iᵒᵖ ⥤ Scheme.{u}) (c : Cone D)
    (i₀ : Iᵒᵖ) {E : Scheme.{u}} (e : E ⟶ D.obj i₀) {κ : Type v} [Finite κ]
    (A B C : κ → Scheme.{u}) (j₀ : ∀ k, A k ⟶ B k) (p₀ : ∀ k, B k ⟶ C k)
    (t₀ : ∀ k, C k ⟶ c.pt) (ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)) (i : Iᵒᵖ) where
  a : i ⟶ i₀
  Y : κ → Scheme.{u}
  Ybar : κ → Scheme.{u}
  T : κ → Scheme.{u}
  W : Scheme.{u}
  wY : ∀ k, Y k ⟶ D.obj i
  wB : ∀ k, Ybar k ⟶ D.obj i
  wT : ∀ k, T k ⟶ D.obj i
  wW : W ⟶ D.obj i
  fpY : ∀ k, LocallyOfFinitePresentation (wY k)
  fpB : ∀ k, LocallyOfFinitePresentation (wB k)
  fpT : ∀ k, LocallyOfFinitePresentation (wT k)
  fpW : LocallyOfFinitePresentation wW
  qcY : ∀ k, QuasiCompact (wY k)
  qcB : ∀ k, QuasiCompact (wB k)
  qcT : ∀ k, QuasiCompact (wT k)
  qcW : QuasiCompact wW
  qsY : ∀ k, QuasiSeparated (wY k)
  qsB : ∀ k, QuasiSeparated (wB k)
  qsT : ∀ k, QuasiSeparated (wT k)
  qsW : QuasiSeparated wW
  j : ∀ k, Y k ⟶ Ybar k
  p : ∀ k, Ybar k ⟶ T k
  ν : (∐ Y) ⟶ W
  hjw : ∀ k, j k ≫ wB k = wY k
  hpw : ∀ k, p k ≫ wT k = wB k
  hνw : ν ≫ wW = Sigma.desc wY
  hA : ∀ k, A k ⟶ Y k
  hB : ∀ k, B k ⟶ Ybar k
  hC : ∀ k, C k ⟶ T k
  hW : pullback e (c.π.app i₀) ⟶ W
  HA : ∀ k, IsPullback (hA k) (j₀ k ≫ p₀ k ≫ t₀ k) (wY k) (c.π.app i)
  HB : ∀ k, IsPullback (hB k) (p₀ k ≫ t₀ k) (wB k) (c.π.app i)
  HC : ∀ k, IsPullback (hC k) (t₀ k) (wT k) (c.π.app i)
  HW : IsPullback hW (pullback.snd e (c.π.app i₀)) wW (c.π.app i)
  hAj : ∀ k, hA k ≫ j k = j₀ k ≫ hB k
  hBp : ∀ k, hB k ≫ p k = p₀ k ≫ hC k
  hνeq : Limits.Sigma.map hA ≫ ν = ν₀ ≫ hW
  hcomm : ∀ k, Sigma.ι A k ≫ ν₀ ≫ pullback.snd _ _ = j₀ k ≫ p₀ k ≫ t₀ k
  eW : W ⟶ E
  HeW : IsPullback eW wW e (D.map a)

/-- Descend the chains and the finite map to a chain stage. -/
private theorem exists_chainStage {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (D : Iᵒᵖ ⥤ Scheme.{u}) [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i : Iᵒᵖ, CompactSpace (D.obj i)] [∀ i : Iᵒᵖ, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c) (i₀ : Iᵒᵖ) {E : Scheme.{u}} (e : E ⟶ D.obj i₀)
    [LocallyOfFinitePresentation e] [QuasiCompact e] [QuasiSeparated e]
    {κ : Type v} [Finite κ] (A B C : κ → Scheme.{u})
    (j₀ : ∀ i, A i ⟶ B i) (p₀ : ∀ i, B i ⟶ C i) (t₀ : ∀ i, C i ⟶ c.pt)
    [∀ i, LocallyOfFinitePresentation (j₀ i ≫ p₀ i ≫ t₀ i)]
    [∀ i, QuasiCompact (j₀ i ≫ p₀ i ≫ t₀ i)] [∀ i, QuasiSeparated (j₀ i ≫ p₀ i ≫ t₀ i)]
    [∀ i, LocallyOfFinitePresentation (p₀ i ≫ t₀ i)] [∀ i, QuasiCompact (p₀ i ≫ t₀ i)]
    [∀ i, QuasiSeparated (p₀ i ≫ t₀ i)] [∀ i, LocallyOfFinitePresentation (t₀ i)]
    [∀ i, QuasiCompact (t₀ i)] [∀ i, QuasiSeparated (t₀ i)]
    (ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀))
    (hcomm : ∀ i, Sigma.ι A i ≫ ν₀ ≫ pullback.snd _ _ = j₀ i ≫ p₀ i ≫ t₀ i) :
    ∃ i, Nonempty (ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) := by
  let L := κ ⊕ κ ⊕ κ
  let X : L → Scheme.{u} := Sum.elim A (Sum.elim B C)
  let r : ∀ k, X k ⟶ c.pt :=
    Sum.rec (fun k ↦ j₀ k ≫ p₀ k ≫ t₀ k) (Sum.rec (fun k ↦ p₀ k ≫ t₀ k) t₀)
  have hrfp : ∀ k, LocallyOfFinitePresentation (r k) := by
    rintro (k | k | k) <;> dsimp [r] <;> infer_instance
  have hrqc : ∀ k, QuasiCompact (r k) := by
    rintro (k | k | k) <;> dsimp [r] <;> infer_instance
  have hrqs : ∀ k, QuasiSeparated (r k) := by
    rintro (k | k | k) <;> dsimp [r] <;> infer_instance
  obtain ⟨i, V, q, h, hfp, hqc, hqs, H⟩ :=
    @exists_finitePresentation_family_stage.{u, v} Iᵒᵖ inferInstance inferInstance D
      inferInstance inferInstance inferInstance c hc L inferInstance X r hrfp hrqc hrqs
  have := hfp
  have := hqc
  have := hqs
  let i₁ := IsCofiltered.min i i₀
  let b : i₁ ⟶ i := IsCofiltered.minToLeft i i₀
  let a : i₁ ⟶ i₀ := IsCofiltered.minToRight i i₀
  let V₁ (k : L) : Scheme.{u} := pullback (q k) (D.map b)
  let q₁ (k : L) : V₁ k ⟶ D.obj i₁ := pullback.snd _ _
  let h₁ (k : L) : X k ⟶ V₁ k := isPullbackLift D c b (H k)
  have H₁ (k : L) : IsPullback (h₁ k) (r k) (q₁ k) (c.π.app i₁) :=
    isPullback_isPullbackLift b (H k)
  have hq₁fp : ∀ k, LocallyOfFinitePresentation (q₁ k) := fun k ↦ inferInstance
  have hq₁qc : ∀ k, QuasiCompact (q₁ k) := fun k ↦ inferInstance
  have hq₁qs : ∀ k, QuasiSeparated (q₁ k) := fun k ↦ inferInstance
  let E₁ : Scheme.{u} := pullback e (D.map a)
  let e₁ : E₁ ⟶ D.obj i₁ := pullback.snd _ _
  let hE₁ : pullback e (c.π.app i₀) ⟶ E₁ :=
    isPullbackLift D c a (IsPullback.of_hasPullback e (c.π.app i₀))
  have HE₁ : IsPullback hE₁ (pullback.snd _ _) e₁ (c.π.app i₁) :=
    isPullback_isPullbackLift a (IsPullback.of_hasPullback e (c.π.app i₀))
  let J := Option L
  let W : J → Scheme.{u} := Option.rec E₁ V₁
  let w : ∀ k, W k ⟶ D.obj i₁ := Option.rec e₁ q₁
  let Z : J → Scheme.{u} := Option.rec (pullback e (c.π.app i₀)) X
  let z : ∀ k, Z k ⟶ c.pt := Option.rec (pullback.snd _ _) r
  let hZ : ∀ k, Z k ⟶ W k := Option.rec hE₁ h₁
  have HW : ∀ k, IsPullback (hZ k) (z k) (w k) (c.π.app i₁) :=
    Option.rec HE₁ H₁
  have hwfp : ∀ k, LocallyOfFinitePresentation (w k) := by
    rintro (_ | k)
    · exact inferInstanceAs (LocallyOfFinitePresentation (pullback.snd e (D.map a)))
    · exact hq₁fp k
  have hwqc : ∀ k, QuasiCompact (w k) := by
    rintro (_ | k)
    · exact inferInstanceAs (QuasiCompact (pullback.snd e (D.map a)))
    · exact hq₁qc k
  have hwqs : ∀ k, QuasiSeparated (w k) := by
    rintro (_ | k)
    · exact inferInstanceAs (QuasiSeparated (pullback.snd e (D.map a)))
    · exact hq₁qs k
  let s : L → J := Sum.elim (fun k ↦ some (.inl k))
    (Sum.elim (fun k ↦ some (.inr (.inl k))) (fun k ↦ some (.inl k)))
  let t : L → J := Sum.elim (fun k ↦ some (.inr (.inl k)))
    (Sum.elim (fun k ↦ some (.inr (.inr k))) (fun _ ↦ none))
  let f : ∀ k, Z (s k) ⟶ Z (t k) :=
    Sum.rec j₀ (Sum.rec p₀ (fun k ↦ Sigma.ι A k ≫ ν₀))
  have hf : ∀ k, f k ≫ z (t k) = z (s k) := by
    rintro (k | k | k)
    · rfl
    · rfl
    · exact hcomm k
  obtain ⟨i₂, b₂, g, hgw, hg⟩ :=
    @chain_descend_edges.{u, v} Iᵒᵖ inferInstance inferInstance D
      inferInstance inferInstance inferInstance c hc i₁ J W w hwfp hwqc hwqs
      Z z hZ HW L inferInstance s t f hf
  let hpb₂ (k : J) : HasPullback (w k) (D.map b₂) :=
    (inferInstance : HasLimitsOfShape WalkingCospan Scheme.{u}).has_limit _
  let W₂ (k : J) : Scheme.{u} :=
    @pullback Scheme.{u} inferInstance (W k) (D.obj i₂) (D.obj i₁)
      (w k) (D.map b₂) (hpb₂ k)
  let w₂ (k : J) : W₂ k ⟶ D.obj i₂ :=
    @pullback.snd Scheme.{u} inferInstance (W k) (D.obj i₂) (D.obj i₁)
      (w k) (D.map b₂) (hpb₂ k)
  let h₂ (k : J) : Z k ⟶ W₂ k := isPullbackLift D c b₂ (HW k)
  have H₂ (k : J) : IsPullback (h₂ k) (z k) (w₂ k) (c.π.app i₂) :=
    isPullback_isPullbackLift b₂ (HW k)
  let Y (k : κ) : Scheme.{u} := W₂ (some (.inl k))
  let Ybar (k : κ) : Scheme.{u} := W₂ (some (.inr (.inl k)))
  let T (k : κ) : Scheme.{u} := W₂ (some (.inr (.inr k)))
  let hA₂ (k : κ) : A k ⟶ Y k := h₂ (some (.inl k))
  let j (k : κ) : Y k ⟶ Ybar k := g (.inl k)
  let p (k : κ) : Ybar k ⟶ T k := g (.inr (.inl k))
  let t₂ (k : κ) : T k ⟶ D.obj i₂ := w₂ (some (.inr (.inr k)))
  let ν : (∐ Y) ⟶ W₂ none := Sigma.desc (fun k ↦ g (.inr (.inr k)))
  have hjw (k : κ) : j k ≫ w₂ (some (.inr (.inl k))) = w₂ (some (.inl k)) :=
    hgw (.inl k)
  have hpw (k : κ) : p k ≫ t₂ k = w₂ (some (.inr (.inl k))) :=
    hgw (.inr (.inl k))
  have hνw : ν ≫ w₂ none = Sigma.desc (fun k ↦ w₂ (some (.inl k))) := by
    apply Sigma.hom_ext
    intro k
    simp only [ν, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact hgw (.inr (.inr k))
  have hw₂fp : ∀ k, LocallyOfFinitePresentation (w₂ k) := by
    intro k
    exact @MorphismProperty.pullback_snd Scheme.{u} inferInstance @LocallyOfFinitePresentation
      (W k) (D.obj i₂) (D.obj i₁) (w k) (D.map b₂) (hpb₂ k) inferInstance (hwfp k)
  have hw₂qc : ∀ k, QuasiCompact (w₂ k) := by
    intro k
    exact @MorphismProperty.pullback_snd Scheme.{u} inferInstance @QuasiCompact
      (W k) (D.obj i₂) (D.obj i₁) (w k) (D.map b₂) (hpb₂ k) inferInstance (hwqc k)
  have hw₂qs : ∀ k, QuasiSeparated (w₂ k) := by
    intro k
    exact @MorphismProperty.pullback_snd Scheme.{u} inferInstance @QuasiSeparated
      (W k) (D.obj i₂) (D.obj i₁) (w k) (D.map b₂) (hpb₂ k) inferInstance (hwqs k)
  have hνeq : ν₀ ≫ h₂ none =
      Limits.Sigma.map hA₂ ≫ ν := by
    apply Sigma.hom_ext
    intro k
    simp only [ν, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
    exact (hg (.inr (.inr k))).symm
  have HeW : IsPullback (pullback.fst (w none) (D.map b₂) ≫ pullback.fst e (D.map a))
      (w₂ none) e (D.map (b₂ ≫ a)) := by
    have hh := (IsPullback.of_hasPullback (w none) (D.map b₂)).paste_horiz
      (IsPullback.of_hasPullback e (D.map a))
    simpa [w₂, w, e₁, Functor.map_comp] using hh
  exact ⟨i₂, ⟨{
    a := b₂ ≫ a, Y := Y, Ybar := Ybar, T := T, W := W₂ none
    wY := fun k ↦ w₂ (some (.inl k)), wB := fun k ↦ w₂ (some (.inr (.inl k))), wT := t₂
    wW := w₂ none
    fpY := fun k ↦ hw₂fp (some (.inl k)), fpB := fun k ↦ hw₂fp (some (.inr (.inl k)))
    fpT := fun k ↦ hw₂fp (some (.inr (.inr k))), fpW := hw₂fp none
    qcY := fun k ↦ hw₂qc (some (.inl k)), qcB := fun k ↦ hw₂qc (some (.inr (.inl k)))
    qcT := fun k ↦ hw₂qc (some (.inr (.inr k))), qcW := hw₂qc none
    qsY := fun k ↦ hw₂qs (some (.inl k)), qsB := fun k ↦ hw₂qs (some (.inr (.inl k)))
    qsT := fun k ↦ hw₂qs (some (.inr (.inr k))), qsW := hw₂qs none
    j := j, p := p, ν := ν, hjw := hjw, hpw := hpw, hνw := hνw
    hA := hA₂, hB := fun k ↦ h₂ (some (.inr (.inl k))), hC := fun k ↦ h₂ (some (.inr (.inr k)))
    hW := h₂ none
    HA := fun k ↦ H₂ (some (.inl k)), HB := fun k ↦ H₂ (some (.inr (.inl k)))
    HC := fun k ↦ H₂ (some (.inr (.inr k))), HW := H₂ none
    hAj := fun k ↦ hg (.inl k), hBp := fun k ↦ hg (.inr (.inl k)), hνeq := hνeq.symm
    hcomm := hcomm
    eW := pullback.fst (w none) (D.map b₂) ≫ pullback.fst e (D.map a), HeW := HeW }⟩⟩

/-- The first edge of a chain stage, over the stage. -/
private abbrev ChainStage.FJ {I : Type u} [Preorder I] {D : Iᵒᵖ ⥤ Scheme.{u}}
    {c : Cone D} {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀} {κ : Type v} [Finite κ]
    {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k} {p₀ : ∀ k, B k ⟶ C k}
    {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)} {i : Iᵒᵖ}
    (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) (k : κ) :
    Over.mk (S.wY k) ⟶ Over.mk (S.wB k) :=
  Over.homMk (S.j k) (S.hjw k)

/-- The second edge of a chain stage, over the stage. -/
private abbrev ChainStage.FP {I : Type u} [Preorder I] {D : Iᵒᵖ ⥤ Scheme.{u}}
    {c : Cone D} {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀} {κ : Type v} [Finite κ]
    {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k} {p₀ : ∀ k, B k ⟶ C k}
    {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)} {i : Iᵒᵖ}
    (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) (k : κ) :
    Over.mk (S.wB k) ⟶ Over.mk (S.wT k) :=
  Over.homMk (S.p k) (S.hpw k)

/-- The structure map of the third vertex of a chain stage, over the stage. -/
private abbrev ChainStage.FT {I : Type u} [Preorder I] {D : Iᵒᵖ ⥤ Scheme.{u}}
    {c : Cone D} {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀} {κ : Type v} [Finite κ]
    {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k} {p₀ : ∀ k, B k ⟶ C k}
    {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)} {i : Iᵒᵖ}
    (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) (k : κ) :
    Over.mk (S.wT k) ⟶ Over.mk (𝟙 (D.obj i)) :=
  Over.homMk (S.wT k) (Category.comp_id _)

/-- The finite map out of the coproduct of a chain stage, over the stage. -/
private noncomputable abbrev ChainStage.Fν {I : Type u} [Preorder I] {D : Iᵒᵖ ⥤ Scheme.{u}}
    {c : Cone D} {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀} {κ : Type v} [Finite κ]
    {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k} {p₀ : ∀ k, B k ⟶ C k}
    {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)} {i : Iᵒᵖ}
    (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) :
    Over.mk (Sigma.desc S.wY) ⟶ Over.mk S.wW :=
  Over.homMk S.ν S.hνw

/-- The coproduct of the first vertices of a chain stage is a pullback of the limit data. -/
private theorem ChainStage.sigma_isPullback {I : Type u} [Preorder I] {D : Iᵒᵖ ⥤ Scheme.{u}}
    {c : Cone D} {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀} {κ : Type v} [Finite κ]
    {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k} {p₀ : ∀ k, B k ⟶ C k}
    {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)} {i : Iᵒᵖ}
    (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) :
    IsPullback (Limits.Sigma.map S.hA) (ν₀ ≫ pullback.snd _ _) (Sigma.desc S.wY)
      (c.π.app i) := by
  have hq : Sigma.desc (fun k ↦ j₀ k ≫ p₀ k ≫ t₀ k) = ν₀ ≫ pullback.snd _ _ := by
    apply Sigma.hom_ext
    intro k
    simpa using (S.hcomm k).symm
  rw [← hq]
  exact isPullback_sigmaDesc _ _ _ _ S.HA

/-- The coproduct of base changes is the base change of the coproduct. -/
private theorem ChainStage.sigma_snd_isPullback {I : Type u} [Preorder I] {D : Iᵒᵖ ⥤ Scheme.{u}}
    {c : Cone D} {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀} {κ : Type v} [Finite κ]
    {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k} {p₀ : ∀ k, B k ⟶ C k}
    {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)} {i : Iᵒᵖ}
    (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) {l : I} (hl : i.unop ≤ l) :
    IsPullback (Limits.Sigma.map (fun k ↦ pullback.fst (S.wY k) (D.map (homOfLE hl).op)))
      (Sigma.desc (fun k ↦ pullback.snd (S.wY k) (D.map (homOfLE hl).op)))
      (Sigma.desc S.wY) (D.map (homOfLE hl).op) :=
  isPullback_sigmaDesc _ _ _ _ (fun _ ↦ IsPullback.of_hasPullback _ _)

/-- The base-changed finite map lies over the base-changed coproduct. -/
private theorem ChainStage.baseChange_hνw {I : Type u} [Preorder I] {D : Iᵒᵖ ⥤ Scheme.{u}}
    {c : Cone D} {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀} {κ : Type v} [Finite κ]
    {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k} {p₀ : ∀ k, B k ⟶ C k}
    {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)} {i : Iᵒᵖ}
    (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) {l : I} (hl : i.unop ≤ l) :
    ((S.sigma_snd_isPullback hl).isoPullback.hom ≫
      ((Over.pullback (D.map (homOfLE hl).op)).map S.Fν).left) ≫
        pullback.snd S.wW (D.map (homOfLE hl).op) =
      Sigma.desc (fun k ↦ pullback.snd (S.wY k) (D.map (homOfLE hl).op)) := by
  rw [Category.assoc]
  change _ ≫ ((Over.pullback (D.map (homOfLE hl).op)).map S.Fν).left ≫
    ((Over.pullback (D.map (homOfLE hl).op)).obj (Over.mk S.wW)).hom = _
  rw [Over.w]
  exact (S.sigma_snd_isPullback hl).isoPullback_hom_snd

/-- The base-changed finite map is compatible with the lifts from the limit. -/
private theorem ChainStage.baseChange_hνeq {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    [Nonempty I] {D : Iᵒᵖ ⥤ Scheme.{u}} [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
    {c : Cone D} {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀} {κ : Type v} [Finite κ]
    {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k} {p₀ : ∀ k, B k ⟶ C k}
    {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)} {i : Iᵒᵖ}
    (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) {l : I} (hl : i.unop ≤ l) :
    Limits.Sigma.map (fun k ↦ isPullbackLift D c (homOfLE hl).op (S.HA k)) ≫
      ((S.sigma_snd_isPullback hl).isoPullback.hom ≫
        ((Over.pullback (D.map (homOfLE hl).op)).map S.Fν).left) =
      ν₀ ≫ isPullbackLift D c (homOfLE hl).op S.HW := by
  have hcomp : Limits.Sigma.map (fun k ↦ isPullbackLift D c (homOfLE hl).op (S.HA k)) =
      isPullbackLift D c (homOfLE hl).op S.sigma_isPullback ≫
        (S.sigma_snd_isPullback hl).isoPullback.inv := by
    rw [Iso.eq_comp_inv]
    apply pullback.hom_ext
    · simp only [Category.assoc, IsPullback.isoPullback_hom_fst,
        isPullbackLift_fst]
      apply Sigma.hom_ext
      intro k
      simp only [Sigma.ι_map_assoc, Sigma.ι_map]
      exact congrArg (fun m ↦ m ≫ Sigma.ι S.Y k)
        (isPullbackLift_fst (homOfLE hl).op (S.HA k))
    · simp only [Category.assoc, IsPullback.isoPullback_hom_snd,
        isPullbackLift_snd]
      apply Sigma.hom_ext
      intro k
      simp only [Sigma.ι_map_assoc, Sigma.ι_comp_desc]
      rw [isPullbackLift_snd]
      exact congrArg (fun m ↦ m ≫ c.π.app (op l)) (S.hcomm k).symm
  rw [hcomp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact chain_lift_natural D c (homOfLE hl).op S.Fν
    (Limits.Sigma.map S.hA) S.hW
    (ν₀ ≫ pullback.snd e (c.π.app i₀)) (pullback.snd e (c.π.app i₀)) ν₀
    S.sigma_isPullback S.HW S.hνeq rfl

/-- The base-changed coproduct target is the base change of `e`. -/
private theorem ChainStage.baseChange_HeW {I : Type u} [Preorder I] {D : Iᵒᵖ ⥤ Scheme.{u}}
    {c : Cone D} {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀} {κ : Type v} [Finite κ]
    {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k} {p₀ : ∀ k, B k ⟶ C k}
    {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)} {i : Iᵒᵖ}
    (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) {l : I} (hl : i.unop ≤ l) :
    IsPullback (pullback.fst S.wW (D.map (homOfLE hl).op) ≫ S.eW)
      (pullback.snd S.wW (D.map (homOfLE hl).op)) e (D.map ((homOfLE hl).op ≫ S.a)) := by
  rw [Functor.map_comp]
  exact (IsPullback.of_hasPullback S.wW (D.map (homOfLE hl).op)).paste_horiz S.HeW

/-- Base change of a chain stage to a later stage. -/
private noncomputable def ChainStage.baseChange {I : Type u} [Preorder I]
    [IsDirected I (· ≤ ·)] [Nonempty I] {D : Iᵒᵖ ⥤ Scheme.{u}}
    [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
    {c : Cone D} {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀} {κ : Type v} [Finite κ]
    {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k} {p₀ : ∀ k, B k ⟶ C k}
    {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)} {i : Iᵒᵖ}
    (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) {l : I} (hl : i.unop ≤ l) :
    ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ (op l) where
  a := (homOfLE hl).op ≫ S.a
  Y k := pullback (S.wY k) (D.map (homOfLE hl).op)
  Ybar k := pullback (S.wB k) (D.map (homOfLE hl).op)
  T k := pullback (S.wT k) (D.map (homOfLE hl).op)
  W := pullback S.wW (D.map (homOfLE hl).op)
  wY k := pullback.snd _ _
  wB k := pullback.snd _ _
  wT k := pullback.snd _ _
  wW := pullback.snd _ _
  fpY k := by have := S.fpY k; infer_instance
  fpB k := by have := S.fpB k; infer_instance
  fpT k := by have := S.fpT k; infer_instance
  fpW := by have := S.fpW; infer_instance
  qcY k := by have := S.qcY k; infer_instance
  qcB k := by have := S.qcB k; infer_instance
  qcT k := by have := S.qcT k; infer_instance
  qcW := by have := S.qcW; infer_instance
  qsY k := by have := S.qsY k; infer_instance
  qsB k := by have := S.qsB k; infer_instance
  qsT k := by have := S.qsT k; infer_instance
  qsW := by have := S.qsW; infer_instance
  j k := ((Over.pullback (D.map (homOfLE hl).op)).map (S.FJ k)).left
  p k := ((Over.pullback (D.map (homOfLE hl).op)).map (S.FP k)).left
  ν := (S.sigma_snd_isPullback hl).isoPullback.hom ≫
    ((Over.pullback (D.map (homOfLE hl).op)).map S.Fν).left
  hjw k := Over.w ((Over.pullback (D.map (homOfLE hl).op)).map (S.FJ k))
  hpw k := Over.w ((Over.pullback (D.map (homOfLE hl).op)).map (S.FP k))
  hνw := S.baseChange_hνw hl
  hA k := isPullbackLift D c (homOfLE hl).op (S.HA k)
  hB k := isPullbackLift D c (homOfLE hl).op (S.HB k)
  hC k := isPullbackLift D c (homOfLE hl).op (S.HC k)
  hW := isPullbackLift D c (homOfLE hl).op S.HW
  HA k := isPullback_isPullbackLift (homOfLE hl).op (S.HA k)
  HB k := isPullback_isPullbackLift (homOfLE hl).op (S.HB k)
  HC k := isPullback_isPullbackLift (homOfLE hl).op (S.HC k)
  HW := isPullback_isPullbackLift (homOfLE hl).op S.HW
  hAj k := chain_lift_natural D c (homOfLE hl).op (S.FJ k) (S.hA k) (S.hB k)
    (j₀ k ≫ p₀ k ≫ t₀ k) (p₀ k ≫ t₀ k) (j₀ k) (S.HA k) (S.HB k) (S.hAj k) rfl
  hBp k := chain_lift_natural D c (homOfLE hl).op (S.FP k) (S.hB k) (S.hC k)
    (p₀ k ≫ t₀ k) (t₀ k) (p₀ k) (S.HB k) (S.HC k) (S.hBp k) rfl
  hνeq := S.baseChange_hνeq hl
  hcomm := S.hcomm
  eW := pullback.fst S.wW (D.map (homOfLE hl).op) ≫ S.eW
  HeW := S.baseChange_HeW hl

/-- The limit properties of the edges of a chain stage hold at a later stage. -/
private theorem ChainStage.eventually {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    [Nonempty I] {D : Iᵒᵖ ⥤ Scheme.{u}} [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i : Iᵒᵖ, CompactSpace (D.obj i)] [∀ i : Iᵒᵖ, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c) {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀}
    {κ : Type v} [Finite κ] {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k}
    {p₀ : ∀ k, B k ⟶ C k} {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)}
    {i : Iᵒᵖ} (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i)
    (hν₀ : IsFinite ν₀ ∧ Surjective ν₀) (ht₀ : ∀ k, IsFinite (t₀ k) ∧ Etale (t₀ k))
    (hj₀ : ∀ k, IsOpenImmersion (j₀ k)) (hp₀ : ∀ k, Smooth (p₀ k) ∧ IsProper (p₀ k)) :
    ∃ (l : I) (hl : i.unop ≤ l),
      (@IsFinite ⊓ @Surjective : MorphismProperty Scheme.{u})
        ((Over.pullback (D.map (homOfLE hl).op)).map S.Fν).left ∧
      (∀ k, IsOpenImmersion ((Over.pullback (D.map (homOfLE hl).op)).map (S.FJ k)).left) ∧
      (∀ k, (@Smooth ⊓ @IsProper : MorphismProperty Scheme.{u})
        ((Over.pullback (D.map (homOfLE hl).op)).map (S.FP k)).left) ∧
      (∀ k, (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{u})
        ((Over.pullback (D.map (homOfLE hl).op)).map (S.FT k)).left) := by
  have := S.fpY
  have := S.fpB
  have := S.fpT
  have := S.fpW
  have := S.qcY
  have := S.qcB
  have := S.qcT
  have := S.qcW
  have := S.qsY
  have := S.qsB
  have := S.qsT
  have := S.qsW
  have hjlim (k : κ) : IsOpenImmersion
      ((Over.pullback (c.π.app i)).map (S.FJ k)).left := by
    apply (chain_property_iff @IsOpenImmersion (c.π.app i) (S.FJ k) (S.hA k) (S.hB k)
      (j₀ k ≫ p₀ k ≫ t₀ k) (p₀ k ≫ t₀ k) (j₀ k) (S.HA k) (S.HB k) (S.hAj k).symm rfl).mpr
    exact hj₀ k
  have hplim (k : κ) : (@Smooth ⊓ @IsProper : MorphismProperty Scheme.{u})
      ((Over.pullback (c.π.app i)).map (S.FP k)).left := by
    apply (chain_property_iff (@Smooth ⊓ @IsProper) (c.π.app i) (S.FP k) (S.hB k) (S.hC k)
      (p₀ k ≫ t₀ k) (t₀ k) (p₀ k) (S.HB k) (S.HC k) (S.hBp k).symm rfl).mpr
    exact hp₀ k
  have htlim (k : κ) : (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{u})
      ((Over.pullback (c.π.app i)).map (S.FT k)).left := by
    apply (chain_property_iff (@IsFinite ⊓ @Etale) (c.π.app i) (S.FT k)
      (S.hC k) (c.π.app i) (t₀ k) (𝟙 _) (t₀ k)
      (S.HC k) (IsPullback.id_vert _) (S.HC k).w.symm (Category.comp_id _)).mpr
    exact ht₀ k
  have hνlim : (@IsFinite ⊓ @Surjective : MorphismProperty Scheme.{u})
      ((Over.pullback (c.π.app i)).map S.Fν).left := by
    apply (chain_property_iff (@IsFinite ⊓ @Surjective) (c.π.app i) S.Fν
      (Limits.Sigma.map S.hA) S.hW (ν₀ ≫ pullback.snd _ _) (pullback.snd _ _) ν₀
      S.sigma_isPullback S.HW S.hνeq.symm rfl).mpr
    exact hν₀
  have hcY (k : κ) : CompactSpace (Over.mk (S.wY k)).left :=
    QuasiCompact.compactSpace_of_compactSpace (S.wY k)
  have hcB (k : κ) : CompactSpace (Over.mk (S.wB k)).left :=
    QuasiCompact.compactSpace_of_compactSpace (S.wB k)
  have hcT (k : κ) : CompactSpace (Over.mk (S.wT k)).left :=
    QuasiCompact.compactSpace_of_compactSpace (S.wT k)
  have hsY (k : κ) : QuasiSeparatedSpace (Over.mk (S.wY k)).left :=
    quasiSeparatedSpace_of_quasiSeparated (S.wY k)
  have hsB (k : κ) : QuasiSeparatedSpace (Over.mk (S.wB k)).left :=
    quasiSeparatedSpace_of_quasiSeparated (S.wB k)
  have hsT (k : κ) : QuasiSeparatedSpace (Over.mk (S.wT k)).left :=
    quasiSeparatedSpace_of_quasiSeparated (S.wT k)
  have hfY (k : κ) : LocallyOfFinitePresentation (Over.mk (S.wY k)).hom := S.fpY k
  have hfB (k : κ) : LocallyOfFinitePresentation (Over.mk (S.wB k)).hom := S.fpB k
  have hfT (k : κ) : LocallyOfFinitePresentation (Over.mk (S.wT k)).hom := S.fpT k
  have hOSfp : LocallyOfFinitePresentation (Over.mk (𝟙 (D.obj i))).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (𝟙 (D.obj i)))
  have hOScompact : CompactSpace (Over.mk (𝟙 (D.obj i))).left :=
    inferInstanceAs (CompactSpace (D.obj i))
  have hOSspace : QuasiSeparatedSpace (Over.mk (𝟙 (D.obj i))).left :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj i))
  have hYc (k : κ) : CompactSpace (S.Y k) := QuasiCompact.compactSpace_of_compactSpace (S.wY k)
  have hYs (k : κ) : QuasiSeparatedSpace (S.Y k) := quasiSeparatedSpace_of_quasiSeparated (S.wY k)
  have hOSigmafp : LocallyOfFinitePresentation (Over.mk (Sigma.desc S.wY)).hom :=
    IsZariskiLocalAtSource.sigmaDesc fun k ↦ S.fpY k
  have hOSigmacompact : CompactSpace (Over.mk (Sigma.desc S.wY)).left := chain_sigma_compact S.Y
  have hOSigmaspace : QuasiSeparatedSpace (Over.mk (Sigma.desc S.wY)).left := chain_sigma_qs S.Y
  have hOEcompact : CompactSpace (Over.mk S.wW).left :=
    QuasiCompact.compactSpace_of_compactSpace S.wW
  have hOEspace : QuasiSeparatedSpace (Over.mk S.wW).left :=
    quasiSeparatedSpace_of_quasiSeparated S.wW
  have hOEfp : LocallyOfFinitePresentation (Over.mk S.wW).hom := S.fpW
  have hJfp (k : κ) : LocallyOfFinitePresentation (S.FJ k).left := chain_fp_arrow _ _ _
  have hPfp (k : κ) : LocallyOfFinitePresentation (S.FP k).left := chain_fp_arrow _ _ _
  have hTfp (k : κ) : LocallyOfFinitePresentation (S.FT k).left := chain_fp_arrow _ _ _
  have hνfp : LocallyOfFinitePresentation S.Fν.left := chain_fp_arrow _ _ _
  have hνevent : ∀ᶠ l in Filter.atTop, ∀ hl : i.unop ≤ l,
      (@IsFinite ⊓ @Surjective : MorphismProperty Scheme.{u})
        ((Over.pullback (D.map (homOfLE hl).op)).map S.Fν).left := by
    have hfin := chain_eventually @IsFinite D i.unop S.Fν
      (exists_isFinite_baseChange_stage D c hc i.unop _ _ S.Fν hνlim.1)
    have hsur := chain_eventually @Surjective D i.unop S.Fν
      (exists_surjective_of_isLimit D c hc i.unop _ _ S.Fν hνlim.2)
    filter_upwards [hfin, hsur] with l hf hs using fun hl ↦ ⟨hf hl, hs hl⟩
  have hjevent (k : κ) : ∀ᶠ l in Filter.atTop, ∀ hl : i.unop ≤ l,
      IsOpenImmersion ((Over.pullback (D.map (homOfLE hl).op)).map (S.FJ k)).left := by
    obtain ⟨l, hl, h⟩ := IsOpenImmersion.eventually_of_inverseLimit D c hc i.unop
      _ _ (S.FJ k) (hjlim k)
    apply chain_eventually @IsOpenImmersion D i.unop (S.FJ k)
    exact ⟨l, hl, h l le_rfl⟩
  have hpevent (k : κ) : ∀ᶠ l in Filter.atTop, ∀ hl : i.unop ≤ l,
      (@Smooth ⊓ @IsProper : MorphismProperty Scheme.{u})
        ((Over.pullback (D.map (homOfLE hl).op)).map (S.FP k)).left := by
    obtain ⟨l, hl, h⟩ := exists_eventually_smooth_of_isLimit_qcqs D c hc i.unop
      _ _ (S.FP k) (hplim k).1
    have hsm := chain_eventually @Smooth D i.unop (S.FP k) ⟨l, hl, h l le_rfl⟩
    have hpr := chain_eventually @IsProper D i.unop (S.FP k)
      (chain_proper_stage D c hc i.unop _ _ (S.FP k) (hplim k).2)
    filter_upwards [hsm, hpr] with l hs hp using fun hl ↦ ⟨hs hl, hp hl⟩
  have htevent (k : κ) : ∀ᶠ l in Filter.atTop, ∀ hl : i.unop ≤ l,
      (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{u})
        ((Over.pullback (D.map (homOfLE hl).op)).map (S.FT k)).left := by
    have hfin := chain_eventually @IsFinite D i.unop (S.FT k)
      (exists_isFinite_baseChange_stage D c hc i.unop _ _ (S.FT k) (htlim k).1)
    have het := chain_eventually @Etale D i.unop (S.FT k)
      (Etale.exists_stage_of_inverseLimit D c hc i.unop _ _ (S.FT k) (htlim k).2)
    filter_upwards [hfin, het] with l hf he using fun hl ↦ ⟨hf hl, he hl⟩
  obtain ⟨l, hl, hνl, hjl, hpl, htl⟩ :=
    ((Filter.eventually_ge_atTop i.unop).and
      (hνevent.and ((Filter.eventually_all.mpr hjevent).and
        ((Filter.eventually_all.mpr hpevent).and
          (Filter.eventually_all.mpr htevent))))).exists
  exact ⟨l, hl, hνl hl, fun k ↦ hjl k hl, fun k ↦ hpl k hl, fun k ↦ htl k hl⟩

/-- A chain stage whose edges have the required properties gives the conclusion of
`exists_finitePresentation_chain_stage`. -/
private theorem ChainStage.conclusion {I : Type u} [Preorder I] {D : Iᵒᵖ ⥤ Scheme.{u}}
    {c : Cone D} {i₀ : Iᵒᵖ} {E : Scheme.{u}} {e : E ⟶ D.obj i₀} {κ : Type v} [Finite κ]
    {A B C : κ → Scheme.{u}} {j₀ : ∀ k, A k ⟶ B k} {p₀ : ∀ k, B k ⟶ C k}
    {t₀ : ∀ k, C k ⟶ c.pt} {ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀)} {i : Iᵒᵖ}
    (S : ChainStage D c i₀ e A B C j₀ p₀ t₀ ν₀ i) (hν : IsFinite S.ν ∧ Surjective S.ν)
    (ht : ∀ k, IsFinite (S.wT k) ∧ Etale (S.wT k)) (hj : ∀ k, IsOpenImmersion (S.j k))
    (hp : ∀ k, Smooth (S.p k) ∧ IsProper (S.p k)) :
    ∃ (i : Iᵒᵖ) (a : i ⟶ i₀)
      (T Y Ybar : κ → Scheme.{u}) (t : ∀ k, T k ⟶ D.obj i)
      (j : ∀ k, Y k ⟶ Ybar k) (p : ∀ k, Ybar k ⟶ T k)
      (ν : (∐ Y) ⟶ pullback e (D.map a)),
      IsFinite ν ∧ Surjective ν ∧
      (∀ k, Sigma.ι Y k ≫ ν ≫ pullback.snd _ _ = j k ≫ p k ≫ t k) ∧
      (∀ k, IsFinite (t k) ∧ Etale (t k)) ∧
      (∀ k, IsOpenImmersion (j k)) ∧ (∀ k, Smooth (p k) ∧ IsProper (p k)) ∧
      ∃ (hA : ∀ k, A k ⟶ Y k) (hB : ∀ k, B k ⟶ Ybar k)
        (hC : ∀ k, C k ⟶ T k),
        (∀ k, IsPullback (hA k) (j₀ k ≫ p₀ k ≫ t₀ k)
            (j k ≫ p k ≫ t k) (c.π.app i) ∧
          IsPullback (hB k) (p₀ k ≫ t₀ k) (p k ≫ t k) (c.π.app i) ∧
          IsPullback (hC k) (t₀ k) (t k) (c.π.app i) ∧
          hA k ≫ j k = j₀ k ≫ hB k ∧ hB k ≫ p k = p₀ k ≫ hC k) ∧
        ∃ aE : pullback e (c.π.app i₀) ⟶ pullback e (D.map a),
          IsPullback (Limits.Sigma.map hA) ν₀ ν aE ∧
            aE ≫ pullback.snd _ _ = pullback.snd _ _ ≫ c.π.app i := by
  let ν' := S.ν ≫ S.HeW.isoPullback.hom
  let aE := S.hW ≫ S.HeW.isoPullback.hom
  have haE : aE ≫ pullback.snd _ _ = pullback.snd _ _ ≫ c.π.app i := by
    change S.hW ≫ S.HeW.isoPullback.hom ≫ pullback.snd _ _ = _
    rw [S.HeW.isoPullback_hom_snd, S.HW.w]
  have HEfinal : IsPullback aE (pullback.snd e (c.π.app i₀))
      (pullback.snd e (D.map S.a)) (c.π.app i) := by
    exact S.HW.of_iso (Iso.refl _) S.HeW.isoPullback (Iso.refl _) (Iso.refl _)
      (by simp [aE])
      ((Category.comp_id (pullback.snd e (c.π.app i₀))).trans
        (Category.id_comp (pullback.snd e (c.π.app i₀))).symm)
      (by simp) (by simp)
  have hνfinalw : ν' ≫ pullback.snd _ _ = Sigma.desc S.wY := by
    simp only [ν', Category.assoc, IsPullback.isoPullback_hom_snd, S.hνw]
  have Hνfinal : IsPullback (Limits.Sigma.map S.hA) ν₀ ν' aE := by
    apply IsPullback.of_bot (t := HEfinal) (s := ?_) ?_
    · simpa only [hνfinalw] using S.sigma_isPullback
    · simpa only [ν', aE, ← Category.assoc] using
        congrArg (fun m ↦ m ≫ S.HeW.isoPullback.hom) S.hνeq
  have hchain (k : κ) : S.j k ≫ S.p k ≫ S.wT k = S.wY k := by
    rw [S.hpw, S.hjw]
  refine ⟨i, S.a, S.T, S.Y, S.Ybar, S.wT, S.j, S.p, ν', ?_, ?_, ?_, ht, hj, hp,
    S.hA, S.hB, S.hC, ?_, aE, Hνfinal, haE⟩
  · have := hν.1
    exact inferInstanceAs (IsFinite (S.ν ≫ S.HeW.isoPullback.hom))
  · have := hν.2
    exact inferInstanceAs (Surjective (S.ν ≫ S.HeW.isoPullback.hom))
  · intro k
    calc
      Sigma.ι S.Y k ≫ ν' ≫ pullback.snd _ _ = Sigma.ι S.Y k ≫ Sigma.desc S.wY :=
        congrArg (fun m ↦ Sigma.ι S.Y k ≫ m) hνfinalw
      _ = S.wY k := Sigma.ι_comp_desc _ _
      _ = S.j k ≫ S.p k ≫ S.wT k := (hchain k).symm
  · intro k
    exact ⟨by simpa only [hchain] using S.HA k, by simpa only [S.hpw] using S.HB k,
      S.HC k, S.hAj k, S.hBp k⟩

/-- Spread finitely many chains `A → B → C → lim D`, and a finite surjection from
`∐ A` to a specified finite-presentation model, to one common stage. The assertions
on arrows are precisely the limit properties stable under the cited descent results. -/
theorem exists_finitePresentation_chain_stage
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (D : Iᵒᵖ ⥤ Scheme.{u})
    [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i : Iᵒᵖ, CompactSpace (D.obj i)]
    [∀ i : Iᵒᵖ, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c) (i₀ : Iᵒᵖ)
    (E : Scheme.{u}) (e : E ⟶ D.obj i₀)
    [LocallyOfFinitePresentation e] [QuasiCompact e] [QuasiSeparated e]
    {κ : Type v} [Finite κ] (A B C : κ → Scheme.{u})
    (j₀ : ∀ i, A i ⟶ B i) (p₀ : ∀ i, B i ⟶ C i)
    (t₀ : ∀ i, C i ⟶ c.pt)
    [∀ i, LocallyOfFinitePresentation (j₀ i ≫ p₀ i ≫ t₀ i)]
    [∀ i, QuasiCompact (j₀ i ≫ p₀ i ≫ t₀ i)]
    [∀ i, QuasiSeparated (j₀ i ≫ p₀ i ≫ t₀ i)]
    [∀ i, LocallyOfFinitePresentation (p₀ i ≫ t₀ i)]
    [∀ i, QuasiCompact (p₀ i ≫ t₀ i)]
    [∀ i, QuasiSeparated (p₀ i ≫ t₀ i)]
    [∀ i, LocallyOfFinitePresentation (t₀ i)]
    [∀ i, QuasiCompact (t₀ i)] [∀ i, QuasiSeparated (t₀ i)]
    (ν₀ : (∐ A) ⟶ pullback e (c.π.app i₀))
    (hν₀ : IsFinite ν₀ ∧ Surjective ν₀)
    (hcomm : ∀ i, Sigma.ι A i ≫ ν₀ ≫ pullback.snd _ _ =
      j₀ i ≫ p₀ i ≫ t₀ i)
    (ht₀ : ∀ i, IsFinite (t₀ i) ∧ Etale (t₀ i))
    (hj₀ : ∀ i, IsOpenImmersion (j₀ i))
    (hp₀ : ∀ i, Smooth (p₀ i) ∧ IsProper (p₀ i)) :
    ∃ (i : Iᵒᵖ) (a : i ⟶ i₀)
      (T Y Ybar : κ → Scheme.{u}) (t : ∀ k, T k ⟶ D.obj i)
      (j : ∀ k, Y k ⟶ Ybar k) (p : ∀ k, Ybar k ⟶ T k)
      (ν : (∐ Y) ⟶ pullback e (D.map a)),
      IsFinite ν ∧ Surjective ν ∧
      (∀ k, Sigma.ι Y k ≫ ν ≫ pullback.snd _ _ = j k ≫ p k ≫ t k) ∧
      (∀ k, IsFinite (t k) ∧ Etale (t k)) ∧
      (∀ k, IsOpenImmersion (j k)) ∧ (∀ k, Smooth (p k) ∧ IsProper (p k)) ∧
      ∃ (hA : ∀ k, A k ⟶ Y k) (hB : ∀ k, B k ⟶ Ybar k)
        (hC : ∀ k, C k ⟶ T k),
        (∀ k, IsPullback (hA k) (j₀ k ≫ p₀ k ≫ t₀ k)
            (j k ≫ p k ≫ t k) (c.π.app i) ∧
          IsPullback (hB k) (p₀ k ≫ t₀ k) (p k ≫ t k) (c.π.app i) ∧
          IsPullback (hC k) (t₀ k) (t k) (c.π.app i) ∧
          hA k ≫ j k = j₀ k ≫ hB k ∧ hB k ≫ p k = p₀ k ≫ hC k) ∧
        ∃ aE : pullback e (c.π.app i₀) ⟶ pullback e (D.map a),
          IsPullback (Limits.Sigma.map hA) ν₀ ν aE ∧
            aE ≫ pullback.snd _ _ = pullback.snd _ _ ≫ c.π.app i := by
  classical
  obtain ⟨i, ⟨S⟩⟩ := exists_chainStage D c hc i₀ e A B C j₀ p₀ t₀ ν₀ hcomm
  obtain ⟨l, hl, hνl, hjl, hpl, htl⟩ := S.eventually hc hν₀ ht₀ hj₀ hp₀
  refine (S.baseChange hl).conclusion ?_ (fun k ↦ ?_) hjl hpl
  · exact (MorphismProperty.cancel_left_of_respectsIso (@IsFinite ⊓ @Surjective)
      (S.sigma_snd_isPullback hl).isoPullback.hom
      ((Over.pullback (D.map (homOfLE hl).op)).map S.Fν).left).mpr hνl
  · apply (chain_property_iff (@IsFinite ⊓ @Etale) (D.map (homOfLE hl).op) (S.FT k)
      (pullback.fst _ _) (D.map (homOfLE hl).op) ((S.baseChange hl).wT k) (𝟙 _)
      ((S.baseChange hl).wT k) (IsPullback.of_hasPullback _ _) (IsPullback.id_vert _) ?_
      (by simp)).mp (htl k)
    exact pullback.condition.symm

end AlgebraicGeometry
