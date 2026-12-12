/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.ProjectiveSpectrum.Twist
public import WeilConjectures.Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Standard charts and twisting module on a polynomial Proj

`P = Proj (A[x₀,…,xₘ])` is Mathlib's `Proj` of `MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A`
(total-degree grading), `U_k = Proj.basicOpen _ (X k)`, and `𝒪_P(1)` is the twisting
sheaf `Proj.twist _ 1` on this Proj (the integral model of which `ProjectiveSpace.twist`
is the pullback), with local basis
`e_k = Proj.twistPowSection 1 (isHomogeneous_X A k)` (the fraction `x_k / 1`).
The ratio `x_l / x_k ∈ S_(x_k)` is `MvPolynomial.awayXRatio A k l`.

## References

* Stacks Project, Constructions, Tags 01NG, 01M4, 01MB, 01ME and 01MS.
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Standard polynomial Proj charts and the bases of `𝒪(1)`
(Stacks, Constructions, Tags 01NG, 01M4, 01MB, 01ME and 01MS). -/
theorem proj_polynomial_twist_chart (A : Type u) [CommRing A] (m : ℕ) :
    (⨆ k : Fin (m + 1), Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)
      (MvPolynomial.X k)) = ⊤ ∧
    (∀ k : Fin (m + 1),
      IsIso (Proj.basicOpenToSpec (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)
        (MvPolynomial.X k))) ∧
    (∀ k : Fin (m + 1),
      ∃ e : MvPolynomial {l : Fin (m + 1) // l ≠ k} A ≃ₐ[A]
        HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)
          (MvPolynomial.X k),
        ∀ l : {l : Fin (m + 1) // l ≠ k},
          e (MvPolynomial.X l) = MvPolynomial.awayXRatio A k l.val) ∧
    (∀ k : Fin (m + 1),
      Scheme.Modules.IsFreeGenerator
        (M := Proj.twist (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) 1)
        (Proj.twistPowSection 1 (MvPolynomial.isHomogeneous_X A k))) ∧
    (∀ k l : Fin (m + 1),
      (Proj.twist (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) 1).presheaf.map
        (homOfLE inf_le_right :
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) (MvPolynomial.X k) ⊓
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)
              (MvPolynomial.X l) ⟶
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)
            (MvPolynomial.X l)).op
        (Proj.twistPowSection 1 (MvPolynomial.isHomogeneous_X A l)) =
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)).presheaf.map
        (homOfLE inf_le_left :
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) (MvPolynomial.X k) ⊓
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)
              (MvPolynomial.X l) ⟶
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)
            (MvPolynomial.X k)).op
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)
          (MvPolynomial.X k) (MvPolynomial.awayXRatio A k l)) •
      (Proj.twist (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) 1).presheaf.map
        (homOfLE inf_le_left :
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) (MvPolynomial.X k) ⊓
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)
              (MvPolynomial.X l) ⟶
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)
            (MvPolynomial.X k)).op
        (Proj.twistPowSection 1 (MvPolynomial.isHomogeneous_X A k))) ∧
    (∀ k l : Fin (m + 1),
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) (MvPolynomial.X k)
          (MvPolynomial.isHomogeneous_X A k) Nat.one_pos ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) (MvPolynomial.X l) =
        PrimeSpectrum.basicOpen (MvPolynomial.awayXRatio A k l)) ∧
    ∃! q : Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) ⟶ Spec (.of A),
      ∀ k : Fin (m + 1),
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A) (MvPolynomial.X k)
            (MvPolynomial.isHomogeneous_X A k) Nat.one_pos ≫ q =
          Spec.map (CommRingCat.ofHom (algebraMap A
            (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A)
              (MvPolynomial.X k)))) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) A
  have hcover : (⨆ k : Fin (m + 1), Proj.basicOpen 𝒜 (MvPolynomial.X k)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' 𝒜 MvPolynomial.X
      (fun k ↦ ⟨1, MvPolynomial.isHomogeneous_X A k⟩)
      (MvPolynomial.adjoin_range_X_eq_top _ _)
  refine ⟨hcover, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (Proj.basicOpenIsoSpec 𝒜 _ (MvPolynomial.isHomogeneous_X A k) Nat.one_pos).isIso_hom
  · intro k
    refine ⟨(MvPolynomial.homogeneousLocalizationAwayXEquiv A k).symm, ?_⟩
    intro l
    exact MvPolynomial.homogeneousLocalizationAwayXEquiv_symm_X A k l
  · intro k
    exact Proj.isFreeGenerator_twistPowSection 1 (MvPolynomial.isHomogeneous_X A k)
  · intro k l
    refine Subtype.ext (funext fun x ↦ Subtype.ext ?_)
    change
      ((Proj.twistPowSection 1 (MvPolynomial.isHomogeneous_X A l)).val
        ⟨x.val, x.property.2⟩ : Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal) =
      ((Proj.awayToSection 𝒜 (MvPolynomial.X k) (MvPolynomial.awayXRatio A k l)).val
        ⟨x.val, x.property.1⟩).val *
      ((Proj.twistPowSection 1 (MvPolynomial.isHomogeneous_X A k)).val
        ⟨x.val, x.property.1⟩ : Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal)
    rw [Proj.val_twistPowSection_apply, Proj.val_twistPowSection_apply]
    have hratio := ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 (MvPolynomial.X k)
      (MvPolynomial.awayXRatio A k l) ⟨x.val, x.property.1⟩
    erw [hratio]
    dsimp only [MvPolynomial.awayXRatio]
    erw [HomogeneousLocalization.Away.val_mk]
    simp only [Localization.mk_eq_mk', IsLocalization.map_mk', RingHom.id_apply]
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
    simp [mul_comm]
  · intro k l
    rw [Proj.awayι_preimage_basicOpen 𝒜 (MvPolynomial.isHomogeneous_X A k) Nat.one_pos
      (MvPolynomial.isHomogeneous_X A l) Nat.one_pos, MvPolynomial.isLocalizationElem_X]
  · let q : Proj 𝒜 ⟶ Spec (.of A) := Proj.toSpecZero 𝒜 ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.homogeneousSubmoduleZeroEquiv (Fin (m + 1)) A).toRingHom)
    have hq (k : Fin (m + 1)) :
        Proj.awayι 𝒜 (MvPolynomial.X k) (MvPolynomial.isHomogeneous_X A k)
          Nat.one_pos ≫ q =
        Spec.map (CommRingCat.ofHom (algebraMap A
          (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X k)))) := by
      dsimp [q]
      rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
      congr 1
    refine ⟨q, hq, ?_⟩
    intro q' hq'
    apply Scheme.hom_ext_of_forall
    intro x
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (hcover.ge (show x ∈ (⊤ : (Proj 𝒜).Opens) from trivial))
    refine ⟨Proj.basicOpen 𝒜 (MvPolynomial.X k), hk, ?_⟩
    apply (cancel_epi
      (Proj.basicOpenIsoSpec 𝒜 _ (MvPolynomial.isHomogeneous_X A k) Nat.one_pos).inv).mp
    simpa only [← Category.assoc, Proj.basicOpenIsoSpec_inv_ι] using
      (hq' k).trans (hq k).symm

end AlgebraicGeometry
