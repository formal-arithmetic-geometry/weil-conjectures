/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Proj.ProjScalarExtensionTwistData
import WeilConjectures.AlgebraicGeometry.Proj.ProjScalarExtensionTwistSectionRestriction
import WeilConjectures.AlgebraicGeometry.Proj.ProjScalarExtensionTwistLocalizationProduct

/-! Multiplication part of the normalized scalar-extension twist laws. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Proj

/-- A product of two units cancels from a product equation. -/
private lemma eq_mul_of_mul_isUnit {L : Type*} [CommRing L] {v s t b d a c : L}
    (hb : IsUnit b) (hd : IsUnit d) (hs : s * b = a) (ht : t * d = c)
    (hv : v * (b * d) = a * c) : v = s * t := by
  have h : v * (b * d) = (s * t) * (b * d) := by
    rw [hv, ← hs, ← ht]
    ring
  exact (hb.mul hd).mul_right_cancel h

/-- A homogeneous element invertible on an open has invertible image at every point above it. -/
private lemma isUnit_mk_of_isScalarExtensionTwistComparison
    {A B : Type u} [CommRing A] [CommRing B]
    {σ τ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (ψ : 𝒜 →+*ᵍ ℬ) (r : Proj ℬ ⟶ Proj 𝒜)
    (θ : ∀ j : ℤ, (tensorPullback r).obj (twist 𝒜 j) ≅ twist ℬ j)
    (hθ : IsScalarExtensionTwistComparison ψ r θ) (W' : (Proj 𝒜).Opens) (xW : r ⁻¹ᵁ W')
    (ak : ℕ) (b : A) (hbk : b ∈ 𝒜 ak) (hWb : W' ≤ basicOpen 𝒜 b) :
    IsUnit (Localization.mk (ψ b) 1 :
      Localization.AtPrime xW.val.asHomogeneousIdeal.toIdeal) := by
  let tb : Γ(twist 𝒜 (-(ak : ℤ)), W') :=
    ⟨fun y ↦ HomogeneousLocalization.degreePart.mk
        (⟨1, SetLike.one_mem_graded 𝒜⟩ : 𝒜 0) ⟨b, hbk⟩ (hWb y.property) (by omega),
      ProjectiveSpectrum.Twist.isLocallyFraction_mk (by omega)
        (⟨1, SetLike.one_mem_graded 𝒜⟩ : 𝒜 0) ⟨b, hbk⟩
        (fun y ↦ hWb y.property)⟩
  have htb (y : W') :
      (tb.val y : Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
        Localization.mk b 1 = Localization.mk (1 : A) 1 := by
    have hby : b ∉ y.val.asHomogeneousIdeal.toIdeal := hWb y.property
    change Localization.mk (1 : A) ⟨b, hby⟩ * Localization.mk b 1 = _
    simp only [Localization.mk_mul, one_mul, mul_one, Localization.mk_one]
    exact Localization.mk_self ⟨b, hby⟩
  have H := hθ (-(ak : ℤ)) 0 ak 1 b (SetLike.one_mem_graded 𝒜) hbk
    (by omega) W' hWb tb htb 1 xW
  apply isUnit_iff_exists_inv'.mpr
  refine ⟨(scalarExtensionTwistSection r θ (-(ak : ℤ)) W' tb).val xW, ?_⟩
  have hOne : ((1 : Γ(Proj ℬ, r ⁻¹ᵁ W')).val xW).val = 1 :=
    HomogeneousLocalization.val_one
  simpa only [one_smul, hOne, map_one, Localization.mk_one, mul_one] using H

/- The chartwise fraction calculation proves this product clause. -/
theorem scalarExtension_twist_multiplication
    {A B : Type u} [CommRing A] [CommRing B]
    {σ τ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (ψ : 𝒜 →+*ᵍ ℬ) (r : Proj ℬ ⟶ Proj 𝒜)
    (θ : ∀ j : ℤ, (tensorPullback r).obj (twist 𝒜 j) ≅ twist ℬ j)
    (hθ : IsScalarExtensionTwistComparison ψ r θ) :
    ∀ (i j : ℤ) (U : (Proj 𝒜).Opens)
      (s : Γ(twist 𝒜 i, U)) (t : Γ(twist 𝒜 j, U))
      (v : Γ(twist 𝒜 (i + j), U)),
      (∀ x : U, (v.val x : Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal) =
        (s.val x : Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal) * t.val x) →
      ∀ x : r ⁻¹ᵁ U,
        ((scalarExtensionTwistSection r θ (i + j) U v).val x :
          Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal) =
        ((scalarExtensionTwistSection r θ i U s).val x :
          Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal) *
        (scalarExtensionTwistSection r θ j U t).val x := by
  intro i j U s t v hv x
  obtain ⟨V, hyV, e, ai, ak, hik, a, b, hb, hsval⟩ := s.property ⟨_, x.property⟩
  obtain ⟨W, hyW, ew, aj, al, hjl, c, d, hd, htval⟩ :=
    t.property ⟨r.base x.val, x.property⟩
  let W' := V ⊓ W
  have hW' : W' ≤ U := (Opens.infLELeft V W).le.trans e.le
  let ewS : W' ⟶ U := Opens.infLELeft V W ≫ e
  let ewT : W' ⟶ U := Opens.infLERight V W ≫ ew
  let sW : Γ(twist 𝒜 i, W') := (twist 𝒜 i).presheaf.map ewS.op s
  let tW : Γ(twist 𝒜 j, W') := (twist 𝒜 j).presheaf.map ewS.op t
  have heST : ewS = ewT := Subsingleton.elim _ _
  have hWb : W' ≤ basicOpen 𝒜 (b : A) := by
    intro y hy
    exact hb ⟨y, hy.1⟩
  have hWd : W' ≤ basicOpen 𝒜 (d : A) := by
    intro y hy
    exact hd ⟨y, hy.2⟩
  have hsWfrac : ∀ y : W',
      (sW.val y : Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
          Localization.mk (b : A) 1 = Localization.mk (a : A) 1 := by
    intro y
    have hsy := hsval ((Opens.infLELeft V W) y)
    change (s.val (ewS y) : _) = _ at hsy
    change (s.val (ewS y) : Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
        Localization.mk (b : A) 1 = _
    rw [hsy, HomogeneousLocalization.degreePart.coe_mk]
    rw [Localization.mk_mul]
    simpa using localization_mk_mul_denominator
      (P := y.val.asHomogeneousIdeal.toIdeal) (a := (a : A)) (b := (b : A))
      (hb := hb ⟨y, (Opens.infLELeft V W).le y.property⟩)
  have htWfrac : ∀ y : W',
      (tW.val y : Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
          Localization.mk (d : A) 1 = Localization.mk (c : A) 1 := by
    intro y
    have hty := htval ((Opens.infLERight V W) y)
    change (t.val (ewT y) : _) = _ at hty
    change (t.val (ewT y) : Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
        Localization.mk (d : A) 1 = _
    rw [hty, HomogeneousLocalization.degreePart.coe_mk]
    rw [Localization.mk_mul]
    simpa using localization_mk_mul_denominator
      (P := y.val.asHomogeneousIdeal.toIdeal) (a := (c : A)) (b := (d : A))
      (hb := hd ⟨y, (Opens.infLERight V W).le y.property⟩)
  let xW : r ⁻¹ᵁ W' := ⟨x.val, show r.base x.val ∈ W' from ⟨hyV, hyW⟩⟩
  have hsfW := hθ i ai ak a b a.property b.property hik W' hWb sW hsWfrac
    (1 : Γ(Proj ℬ, r ⁻¹ᵁ W')) xW
  have htfW := hθ j aj al c d c.property d.property hjl W' hWd tW htWfrac
    (1 : Γ(Proj ℬ, r ⁻¹ᵁ W')) xW
  let vW : Γ(twist 𝒜 (i + j), W') :=
    (twist 𝒜 (i + j)).presheaf.map ewS.op v
  have hWbd : W' ≤ basicOpen 𝒜 (b * d : A) := by
    rw [Proj.basicOpen_mul]
    exact le_inf hWb hWd
  have hvWfrac : ∀ y : W',
      (vW.val y : Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
          Localization.mk (b * d : A) 1 = Localization.mk (a * c : A) 1 := by
    intro y
    have hvy := hv (ewS y)
    change (v.val (ewS y) : Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
        Localization.mk (b * d : A) 1 = _
    rw [hvy]
    have hsy := hsWfrac y
    have hty := htWfrac y
    change (sW.val y : Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
        (tW.val y : Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
        Localization.mk (b * d : A) 1 = _
    have hmk : (Localization.mk (b * d : A) 1 :
        Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) =
        (Localization.mk (b : A) 1 :
          Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
          Localization.mk (d : A) 1 := by
      simpa using (Localization.mk_mul (M := A)
        (S := y.val.asHomogeneousIdeal.toIdeal.primeCompl) (b : A) (d : A) 1 1).symm
    calc
      _ = ((sW.val y : Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
          Localization.mk (b : A) 1) *
          ((tW.val y : Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
            Localization.mk (d : A) 1) := by
        rw [hmk]
        ring
      _ = Localization.mk (a : A) 1 * Localization.mk (c : A) 1 := by
        rw [hsWfrac y, htWfrac y]
      _ = Localization.mk (a * c : A) 1 := by
        have hmkAC : (Localization.mk (a * c : A) 1 :
            Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) =
            (Localization.mk (a : A) 1 :
              Localization.AtPrime y.val.asHomogeneousIdeal.toIdeal) *
              Localization.mk (c : A) 1 := by
          simpa using (Localization.mk_mul (M := A)
            (S := y.val.asHomogeneousIdeal.toIdeal.primeCompl) (a : A) (c : A) 1 1).symm
        exact hmkAC.symm
  have hvfW := hθ (i + j) (ai + aj) (ak + al) (a * c) (b * d)
    (SetLike.mul_mem_graded a.property c.property) (SetLike.mul_mem_graded b.property d.property)
        (by omega)
    W' hWbd vW hvWfrac (1 : Γ(Proj ℬ, r ⁻¹ᵁ W')) xW
  have hunit_b := isUnit_mk_of_isScalarExtensionTwistComparison ψ r θ hθ W' xW ak b b.property hWb
  have hunit_d := isUnit_mk_of_isScalarExtensionTwistComparison ψ r θ hθ W' xW al d d.property hWd
  have hsEq :
      ((scalarExtensionTwistSection r θ i W' sW).val xW :
        Localization.AtPrime xW.val.asHomogeneousIdeal.toIdeal) *
          Localization.mk (ψ (b : A)) 1 = Localization.mk (ψ (a : A)) 1 := by
    have hOne : ((1 : Γ(Proj ℬ, r ⁻¹ᵁ W')).val xW).val = 1 :=
      HomogeneousLocalization.val_one
    rw [hOne] at hsfW
    simpa [one_smul, map_one, Localization.mk_one] using hsfW
  have htEq :
      ((scalarExtensionTwistSection r θ j W' tW).val xW :
        Localization.AtPrime xW.val.asHomogeneousIdeal.toIdeal) *
          Localization.mk (ψ (d : A)) 1 = Localization.mk (ψ (c : A)) 1 := by
    have hOne : ((1 : Γ(Proj ℬ, r ⁻¹ᵁ W')).val xW).val = 1 :=
      HomogeneousLocalization.val_one
    rw [hOne] at htfW
    simpa [one_smul, map_one, Localization.mk_one] using htfW
  have hvEq :
      ((scalarExtensionTwistSection r θ (i + j) W' vW).val xW :
        Localization.AtPrime xW.val.asHomogeneousIdeal.toIdeal) *
          (Localization.mk (ψ (b : A)) 1 * Localization.mk (ψ (d : A)) 1) =
        Localization.mk (ψ (a : A)) 1 * Localization.mk (ψ (c : A)) 1 := by
    have hOne : ((1 : Γ(Proj ℬ, r ⁻¹ᵁ W')).val xW).val = 1 :=
      HomogeneousLocalization.val_one
    rw [hOne] at hvfW
    simpa [one_smul, map_one, Localization.mk_one, map_mul,
      Localization.mk_mul] using hvfW
  have hlocal := eq_mul_of_mul_isUnit hunit_b hunit_d hsEq htEq hvEq
  have hsresW := scalarExtensionTwistSection_restrict r θ i U W' ewS.le s xW
  have htresW := scalarExtensionTwistSection_restrict r θ j U W' ewS.le t xW
  have hvresW := scalarExtensionTwistSection_restrict r θ (i + j) U W' ewS.le v xW
  have hsresW' : (scalarExtensionTwistSection r θ i W' sW).val xW =
      (scalarExtensionTwistSection r θ i U s).val x := by
    have he : homOfLE ewS.le = ewS := Subsingleton.elim _ _
    simpa [sW, xW, he] using hsresW
  have htresW' : (scalarExtensionTwistSection r θ j W' tW).val xW =
      (scalarExtensionTwistSection r θ j U t).val x := by
    have he : homOfLE ewS.le = ewS := Subsingleton.elim _ _
    simpa [tW, xW, he] using htresW
  have hvresW' : (scalarExtensionTwistSection r θ (i + j) W' vW).val xW =
      (scalarExtensionTwistSection r θ (i + j) U v).val x := by
    have he : homOfLE ewS.le = ewS := Subsingleton.elim _ _
    simpa [vW, xW, he] using hvresW
  rw [← hvresW', ← hsresW', ← htresW']
  exact hlocal

end AlgebraicGeometry.Proj
