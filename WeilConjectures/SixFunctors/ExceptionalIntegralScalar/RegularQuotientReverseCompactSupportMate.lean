/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.RegularQuotientScalarRightAdjoint
public import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.ExceptionalIntegralLeftComparisonInvertible
public import WeilConjectures.SmoothPurity.Completed.CompletedQuotientProperMate
public import WeilConjectures.SmoothPurity.PurCompactSupport.IntegralCompactSupportRestrictionComposition
import WeilConjectures.SixFunctors.PurCompactSupport.OpenComparisonConjugate
import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.RegularQuotientBoundaryDirectImage
import WeilConjectures.CategoryTheory.Adjunction.MateSymmCounit

/-! # Compact support and the reverse regular-quotient adjunction

Compact support `Rg_* j_!` commutes with derived restriction along the regular quotient
`A → A/π^(n+1)` followed by `[-1]`: the mate of the inverse compact-support comparison under the
reverse adjunctions `Res ⋙ [-1] ⊣ Ext` is invertible
(`isIso_mateEquiv_symm_regularQuotientReverseAdjunction`).

## Implementation details

Compact support is the composite of open extension `j_!` and derived direct image `Rg_*`, and
the mate of the composite square is the composite of the mates (`mateEquiv_symm_app_vcomp`).
For `j_!` the mate is invertible for formal reasons: `j_!` is a left adjoint, so by
`iterated_mateEquiv_conjugateEquiv` the mate is invertible as soon as its transpose along the
open adjunctions `j_! ⊣ j^*` is, and this transpose is the base change map `j^* ⋙ Ext ⟶ Ext ⋙ j^*`
(`PurCompactSupport.isIso_mateEquiv_symm_restrictionDerivedPullback_inv`).

The statement for `Rg_*` is not formal. The counit of the reverse adjunction at an `A`-complex
`K` is the boundary of the Koszul triangle `K → K → K/π^(n+1) → K[1]`, shifted by `[-1]`
(`regularQuotientReverseAdjunction_counit_app`), and `Rg_*` carries this boundary of `K` to that
of `Rg_* K`, through the restriction isomorphism `proEtaleRingRestrictionDerivedDirectImage` and
the shift isomorphism of `Rg_*` (`regularQuotientBoundary_directImage`, checked on K-injective
complexes with injective terms). Hence the mate is the restriction isomorphism followed by the
shift isomorphism (`mateEquiv_symm_eq_of_counit`).

## References

* [Zheng, Lemma 5.22 and Proposition 5.26]
* [Stacks, Tag 0A70], [Stacks, Tag 0A71]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralScalar
open ConstructibleExceptionalCoefficients

private theorem comp_comp_id_comp_inv_comp {C : Type*} [Category* C] {A B D : C} (p : A ⟶ B)
    (q : B ⟶ D) (q' : D ⟶ B) (e : A ⟶ A) [IsIso p] (hq : q ≫ q' = 𝟙 B) (he : e = 𝟙 A) :
    (p ≫ q) ≫ 𝟙 D ≫ q' ≫ inv p ≫ e = 𝟙 A := by
  simp [reassoc_of% hq, he]

variable (l : ℕ) [Fact l.Prime]

/-- The open coefficient comparison along a finite reduction is invertible. -/
instance isIso_openComparison_reduction (E : FieldStage.{u} l) (n : ℕ) {U V : Scheme.{u}}
    (j : U ⟶ V) [IsOpenImmersion j] :
    IsIso (PurCompactSupport.openComparison
      (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) j) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun K ↦ PurCompactSupport.openComparison_isIso _ j K)

/-- The proper coefficient comparison along a finite reduction is invertible. -/
instance isIso_properComparison_reduction (E : FieldStage.{u} l) (n : ℕ) {U V : Scheme.{u}}
    (g : U ⟶ V) :
    IsIso (PurCompactSupport.properComparison
      (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun K ↦ by
    simpa only [PurCompactSupport.properComparison, PurCompactSupport.finiteProperComparison]
      using completedQuotientProperMate l E.carrier g n _ (fun _ ↦ rfl) K)

/-- Open extension commutes with derived restriction along the regular quotient
`A → A/π^(n+1)` followed by `[-1]`: the mate of the inverse open coefficient comparison under
the reverse regular-quotient adjunctions is invertible. -/
theorem isIso_mateEquiv_symm_regularQuotientReverseAdjunction_open (E : FieldStage.{u} l)
    (n : ℕ) {U V : Scheme.{u}} (j : U ⟶ V) [IsOpenImmersion j] :
    IsIso ((mateEquiv (regularQuotientReverseAdjunction l E n U)
      (regularQuotientReverseAdjunction l E n V)).symm
      (TwoSquare.mk _ _ _ _ (@inv _ _ _ _ (PurCompactSupport.openComparison
        (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) j)
        (isIso_openComparison_reduction l E n j)))) := by
  let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
  let R := PurCompactSupport.completed l E.carrier
  let S := PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)
  let δ := proEtaleRingRestrictionDerivedPullback j (R.ring V) (S.ring V) (R.ring U) (S.ring U)
    (a.map V) (a.map U) (R.pull j) (S.pull j) (a.square j)
  let ExtU := pbcDerivedScalarAdjunction (a.map U)
  let ExtV := pbcDerivedScalarAdjunction (a.map V)
  let oR := PurCompactSupport.openDerivedAdjunction R j
  let oS := PurCompactSupport.openDerivedAdjunction S j
  have := isIso_openComparison_reduction l E n j
  have hσ := PurCompactSupport.isIso_mateEquiv_symm_restrictionDerivedPullback_inv a j
  have h1 : inv (PurCompactSupport.openComparison a j) =
      (conjugateEquiv (oR.comp ExtV) (ExtU.comp oS)).symm δ.inv := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [PurCompactSupport.openComparison_eq_conjugateEquiv_symm]
    exact ((conjugateIsoEquiv (ExtU.comp oS) (oR.comp ExtV)).symm δ).hom_inv_id
  have h2 := iterated_mateEquiv_conjugateEquiv_symm oR oS ExtU ExtV (TwoSquare.mk _ _ _ _ δ.inv)
  have h3 := iterated_mateEquiv_conjugateEquiv (regularQuotientReverseAdjunction l E n U)
    (regularQuotientReverseAdjunction l E n V) oS oR
    ((mateEquiv (regularQuotientReverseAdjunction l E n U)
      (regularQuotientReverseAdjunction l E n V)).symm
      (TwoSquare.mk _ _ _ _ (inv (PurCompactSupport.openComparison a j))))
  have h4 : mateEquiv oR oS (TwoSquare.mk _ _ _ _ (inv (PurCompactSupport.openComparison a j))) =
      (mateEquiv ExtV ExtU).symm (TwoSquare.mk _ _ _ _ δ.inv) := by
    rw [h1, ← h2, Equiv.apply_symm_apply]
  rw [Equiv.apply_symm_apply, h4] at h3
  have : IsIso (conjugateEquiv ((regularQuotientReverseAdjunction l E n U).comp oR)
      (oS.comp (regularQuotientReverseAdjunction l E n V))
      ((mateEquiv (regularQuotientReverseAdjunction l E n U)
        (regularQuotientReverseAdjunction l E n V)).symm
        (TwoSquare.mk _ _ _ _ (inv (PurCompactSupport.openComparison a j))))) := h3 ▸ hσ
  exact conjugateEquiv_of_iso ((regularQuotientReverseAdjunction l E n U).comp oR)
    (oS.comp (regularQuotientReverseAdjunction l E n V)) _

/-- Derived direct image commutes with derived restriction along the regular quotient
`A → A/π^(n+1)` followed by `[-1]`: the mate of the inverse proper coefficient comparison under
the reverse regular-quotient adjunctions is invertible. -/
theorem isIso_mateEquiv_symm_regularQuotientReverseAdjunction_proper (E : FieldStage.{u} l)
    (n : ℕ) {U V : Scheme.{u}} (g : U ⟶ V) :
    IsIso ((mateEquiv (regularQuotientReverseAdjunction l E n U)
      (regularQuotientReverseAdjunction l E n V)).symm
      (TwoSquare.mk _ _ _ _ (@inv _ _ _ _ (PurCompactSupport.properComparison
        (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g)
        (isIso_properComparison_reduction l E n g)))) := by
  let Rg := proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
    ((PurCompactSupport.completed l E.carrier).ring U)
    ((PurCompactSupport.completed l E.carrier).pull g)
  let ρ := proEtaleRingRestrictionDerivedDirectImage g
    ((PurCompactSupport.completed l E.carrier).ring V)
    ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring V)
    ((PurCompactSupport.completed l E.carrier).ring U)
    ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring U)
    ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V)
    ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map U)
    ((PurCompactSupport.completed l E.carrier).pull g)
    ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).pull g)
    ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).square g)
  let κ := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ρ (shiftFunctor _ (-1 : ℤ)) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Rg.commShiftIso (-1 : ℤ)).symm ≪≫ (Functor.associator _ _ _).symm
  have h : (mateEquiv (regularQuotientReverseAdjunction l E n U)
      (regularQuotientReverseAdjunction l E n V)).symm
      (TwoSquare.mk _ _ _ _ (@inv _ _ _ _ (PurCompactSupport.properComparison
        (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g)
        (isIso_properComparison_reduction l E n g))) = κ.hom := by
    refine mateEquiv_symm_eq_of_counit (regularQuotientReverseAdjunction l E n U)
      (regularQuotientReverseAdjunction l E n V) _ _ (fun N ↦ ?_)
    rw [regularQuotientReverseAdjunction_counit_app, regularQuotientReverseAdjunction_counit_app,
      regularQuotientBoundary_directImage]
    simp only [κ, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp, Functor.comp_map,
      Functor.map_comp, Category.assoc]
    have e₁ : (inv (PurCompactSupport.properComparison
        (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g)).app N ≫
          (PurCompactSupport.properComparison
            (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g).app N = 𝟙 _ :=
      by rw [NatIso.isIso_inv_app, IsIso.inv_hom_id]
    have e₂ := (Rg.commShiftIso (-1 : ℤ)).inv.naturality ((regularQuotientBoundary l E n U).app N)
    have e₃ := Functor.map_shiftFunctorCompIsoId_hom_app Rg N (1 : ℤ) (-1) (by omega)
    dsimp only [Functor.comp_map, Functor.comp_obj] at e₂
    erw [← Functor.map_comp_assoc, ← Functor.map_comp, e₁, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, e₃, ← reassoc_of% e₂,
      Iso.inv_hom_id_app_assoc]
    rfl
  rw [h]
  infer_instance

/-- Compact support commutes with derived restriction along the regular quotient
`A → A/π^(n+1)` followed by `[-1]`: the mate of the inverse compact-support comparison under the
reverse regular-quotient adjunctions is invertible. -/
theorem isIso_mateEquiv_symm_regularQuotientReverseAdjunction (E : FieldStage.{u} l) (n : ℕ)
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f) :
    IsIso ((mateEquiv (regularQuotientReverseAdjunction l E n X)
      (regularQuotientReverseAdjunction l E n Y)).symm
      (TwoSquare.mk _ _ _ _ (@inv _ _ _ _ (PurCompactSupport.comparison
        (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) c)
        (isIso_comparison_reduction l c E n)))) := by
  have ho := isIso_mateEquiv_symm_regularQuotientReverseAdjunction_open l E n c.i
  have hp := isIso_mateEquiv_symm_regularQuotientReverseAdjunction_proper l E n c.g
  let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun K ↦ ?_)
  have e := mateEquiv_symm_app_vcomp (regularQuotientReverseAdjunction l E n X)
    (regularQuotientReverseAdjunction l E n c.Z) (regularQuotientReverseAdjunction l E n Y)
    (G₁₂ := PurCompactSupport.image (PurCompactSupport.finite l E.carrier (n + 1)
      (Nat.succ_pos n)) c)
    (H₁₂ := PurCompactSupport.image (PurCompactSupport.completed l E.carrier) c)
    (Iso.refl _) (Iso.refl _)
    (@inv _ _ _ _ (PurCompactSupport.openComparison a c.i)
      (isIso_openComparison_reduction l E n c.i))
    (@inv _ _ _ _ (PurCompactSupport.properComparison a c.g)
      (isIso_properComparison_reduction l E n c.g))
    (@inv _ _ _ _ (PurCompactSupport.comparison a c) (isIso_comparison_reduction l c E n))
    (fun b ↦ ?_) K
  · rw [e]
    infer_instance
  · have := isIso_openComparison_reduction l E n c.i
    have := isIso_properComparison_reduction l E n c.g
    have := isIso_comparison_reduction l c E n
    simp only [NatIso.isIso_inv_app, Iso.refl_inv, Iso.refl_hom, NatTrans.id_app]
    apply IsIso.inv_eq_of_hom_inv_id
    rw [PurCompactSupport.comparison_factorization]
    exact comp_comp_id_comp_inv_comp _ _ _ _
      (by rw [← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
          rfl)
      (CategoryTheory.Functor.map_id _ _)

end WeilConjectures.ExceptionalIntegralScalar
