/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullbackCanonicalComparison
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullback

/-! # Adjoint transposes of realized completed pullback comparisons

Let `f : X ⟶ S`. A completed comparison `c : f^* M ≅ N` whose realization is read through
identifications `s`, `s'` of the realizations of `M`, `N` and a condensed comparison `e` has an
adjoint transpose whose realization is the realization of the condensed adjoint transpose of `e`,
read through `s` and `s'`. On underlying sheaves, the adjoint transpose of `c` is therefore
computed from the underlying sheaf maps of `s`, `s'` and the condensed transpose of `e`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

variable (l : ℕ) [Fact l.Prime]

/-- The realization of the adjoint transpose of a completed pullback comparison `c`, read
through the canonical ordinary direct-image comparison, is the condensed adjoint transpose of
the endpoint `e`, read through the identifications `s` and `s'`. -/
theorem completedPull_transpose_realization {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIso (diagonalCompletedCoefficientMap l f)]
    (eX : CompletedRealization l X) (eS : CompletedRealization l S)
    {M : DiagonalCompleted l S} {N : DiagonalCompleted l X}
    {A : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) S}
    {A' : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) X}
    (s : eS.F.obj M ≅ A) (s' : eX.F.obj N ≅ A')
    (e : (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).obj A ⟶ A')
    (c : (diagonalRealizationPull l f).obj M ≅ N)
    (hc : (diagonalPullbackOrdinaryComparison l f eX eS).hom.app M ≫
        (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).map s.hom ≫
          e = eX.F.map c.hom ≫ s'.hom) :
    eS.F.map ((Scheme.proEtaleRingModuleAdjunction f (Scheme.purTwistZlCompletion S l)
        (Scheme.purTwistZlCompletion X l) (diagonalPullbackCoefficientIso l f)).homEquiv _ _
          c.hom) ≫ (diagonalPullbackRightComparison l f eX eS).hom.app N =
      s.hom ≫ (CondensedRing.upperStarLowerStarAdjunction
          (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).homEquiv _ _ e ≫
        (CondensedRing.lowerStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).map s'.inv := by
  rw [← diagonalPullbackOrdinaryComparison_transpose l f eX eS M N c.hom]
  have h : (diagonalPullbackOrdinaryComparison l f eX eS).inv.app M ≫ eX.F.map c.hom =
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).map s.hom ≫
        e ≫ s'.inv := by
    rw [← cancel_epi ((diagonalPullbackOrdinaryComparison l f eX eS).hom.app M),
      Iso.hom_inv_id_app_assoc, reassoc_of% hc, Iso.hom_inv_id, Category.comp_id]
  rw [h, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]

/-- On underlying sheaves, the bridge between completed direct image and the ringed-module right
adjoint is the identity. -/
theorem diagonalPullbackPushBridge_inv_underlying {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIso (diagonalCompletedCoefficientMap l f)] (N : DiagonalCompleted l X) :
    (diagonalForget l S).map ((diagonalCompletedRestriction l S).map
      ((diagonalPullbackPushBridge l f).inv.app N)) = 𝟙 _ := by
  apply Sheaf.hom_ext
  ext U x
  rfl

/-- A chase of commutative squares: a map `H` out of `P₁` is determined by its composite with an
isomorphism `uM` and the given factorizations. -/
theorem underlying_chase {C : Type*} [Category C] {P₀ P₁ Q₀ Q₁ R₀ R₁ T₀ T₁ : C}
    (uM : P₀ ≅ P₁) {H : P₁ ⟶ Q₁} {Hm : P₀ ⟶ Q₀} {uR : Q₀ ⟶ Q₁}
    (hn1 : Hm ≫ uR = uM.hom ≫ H) {B : Q₀ ⟶ R₀} {uP : R₀ ⟶ Q₁} (hn2 : B ≫ uP = uR)
    {O : R₀ ⟶ R₁} {V : R₁ ⟶ Q₁} (hsq : O ≫ V = uP) {a : P₀ ⟶ T₀} {b : T₀ ⟶ T₁}
    {d : T₁ ⟶ R₁} (h₁ : Hm ≫ B ≫ O = a ≫ b ≫ d) :
    H = uM.inv ≫ a ≫ b ≫ d ≫ V := by
  rw [Iso.eq_inv_comp, ← hn1, ← hn2, ← hsq, reassoc_of% h₁]

set_option maxHeartbeats 400000 in
-- Identifying the underlying sheaves of the realized and the restricted direct images is slow.
/-- On underlying sheaves, the adjoint transpose of a completed pullback comparison `c` is
computed from the underlying sheaf maps of the identifications `s`, `s'` and of the condensed
adjoint transpose of the endpoint `e`. -/
theorem completedPull_transpose_underlying {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIso (diagonalCompletedCoefficientMap l f)]
    (eX : CompletedRealization l X) (eS : CompletedRealization l S)
    {M : DiagonalCompleted l S} {N : DiagonalCompleted l X}
    {A : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) S}
    {A' : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) X}
    (s : eS.F.obj M ≅ A) (s' : eX.F.obj N ≅ A')
    (e : (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).obj A ⟶ A')
    (c : (diagonalRealizationPull l f).obj M ≅ N)
    (hc : (diagonalPullbackOrdinaryComparison l f eX eS).hom.app M ≫
        (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).map s.hom ≫
          e = eX.F.map c.hom ≫ s'.hom) :
    (diagonalForget l S).map ((diagonalCompletedRestriction l S).map
        ((Scheme.proEtaleRingModuleAdjunction f (Scheme.purTwistZlCompletion S l)
          (Scheme.purTwistZlCompletion X l) (diagonalPullbackCoefficientIso l f)).homEquiv _ _
            c.hom)) =
      eS.underlying.inv.app M ≫ s.hom.hom ≫
        ((CondensedRing.upperStarLowerStarAdjunction
          (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).homEquiv _ _ e).hom ≫
        (lowerStar Ab.{u + 1} f).map s'.inv.hom ≫
          (lowerStar Ab.{u + 1} f).map (eX.underlying.hom.app N) := by
  let sq := Classical.choice (completedCoefficientOrdinarySquare_exists l f eX eS)
  have hsq := eq_of_heq (sq.normalization N)
  have h₁ := congrArg (fun φ ↦ φ.hom) (completedPull_transpose_realization l f eX eS s s' e c hc)
  simp only [Mod.comp_hom', CondensedRing.lowerStar_map_hom] at h₁
  have hRC : (diagonalPullbackRightComparison l f eX eS).hom.app N =
      eS.F.map ((diagonalPullbackPushBridge l f).inv.app N) ≫ sq.ordinary.hom.app N := rfl
  rw [hRC, Mod.comp_hom'] at h₁
  have hn1 := eS.underlying.hom.naturality
    ((Scheme.proEtaleRingModuleAdjunction f (Scheme.purTwistZlCompletion S l)
      (Scheme.purTwistZlCompletion X l) (diagonalPullbackCoefficientIso l f)).homEquiv _ _ c.hom)
  have hn2 := eS.underlying.hom.naturality ((diagonalPullbackPushBridge l f).inv.app N)
  simp only [Functor.comp_map, Mod.forget_map] at hn1 hn2
  rw [diagonalPullbackPushBridge_inv_underlying] at hn2
  erw [Category.comp_id] at hn2
  exact underlying_chase (eS.underlying.app M) hn1 hn2 hsq h₁

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
