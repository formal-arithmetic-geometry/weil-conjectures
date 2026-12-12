/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginDiagonalUnitComparison
public import WeilConjectures.CategoryTheory.Monoidal.KernelBaseChangeCube
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedCompCoherenceSquare

/-!
# The étale to pro-étale comparison and base change maps

Let `b, a : W ⟶ P` and `q, e : P ⟶ S` with `b ≫ q = a ≫ e` and `e = q`. The étale base change map
`q^* q_* M ⟶ a_* b^* M` (`CategoryTheory.Adjunction.kernelBaseChange` of the isomorphism
`q^* ⋙ a^* ≅ q^* ⋙ b^*`) and the pro-étale constant-ring base change map
`e^* q_* M ⟶ a_* b^* M` are both mates of squares of derived pullbacks. We show that the comparison
`C` from étale to pro-étale constant finite coefficients carries the first to the second, through
the commutations of `C` with derived pullbacks and direct images.

## Main statements

* `AlgebraicGeometry.ProEtale.map_leftDerivedUpperStarCompSquareIso_hom_app`: `C` carries the
  étale square `q^* ⋙ a^* ≅ q^* ⋙ b^*` to the pro-étale one.
* `AlgebraicGeometry.ProEtale.map_kernelBaseChange_comp_pushforward`: `C` carries the étale base
  change map to the pro-étale constant-ring one.

## Implementation details

The coherences are proved for abstract functors and instantiated with `transport_exact`, as in
`WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginDiagonalUnitComparison`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u) [CommRing A] [Finite A] {S P W : Scheme.{u}} (q e : P ⟶ S) (he : e = q)
  (b a : W ⟶ P) (w : b ≫ q = a ≫ e)

set_option hygiene false in
/-- The étale coefficient category of finite `A`-modules. -/
local notation "𝐌" => ModuleCat.{u + 1} (ULift.{u + 1, u} A)

/-- The comparison `C` carries the étale square `q^* ⋙ a^* ≅ q^* ⋙ b^*` of derived pullbacks to the
pro-étale constant-ring square `e^* ⋙ a^* ≅ (ae)^* = (bq)^* ≅ q^* ⋙ b^*`, through the
commutations of `C` with derived pullbacks. -/
theorem map_leftDerivedUpperStarCompSquareIso_hom_app
    (M : FiniteCoefficientEtaleDerivedCategory S (ULift.{u + 1, u} A)) :
    (proEtaleConstantRingDerivedPullback A a).map
        ((Functor.whiskerLeft (finiteCoefficientIntrinsicDerivedComparison S A)
          (eqToHom (congrArg (proEtaleConstantRingDerivedPullback A) he)) ≫
          (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A q).inv).app M) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A a).inv.app
        ((L(Etale.upperStar 𝐌 q)).obj M) ≫
      (finiteCoefficientIntrinsicDerivedComparison W A).map
        ((Etale.leftDerivedUpperStarCompSquareIso 𝐌 a b q (b ≫ q) (w.trans (by rw [he]))
          rfl).hom.app M) =
    (TwoSquare.mk (proEtaleConstantRingDerivedPullback A e)
        (proEtaleConstantRingDerivedPullback A q) (proEtaleConstantRingDerivedPullback A a)
        (proEtaleConstantRingDerivedPullback A b)
        (proEtaleConstantRingPullbackComposition a e A ≪≫
          eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback A k) w.symm) ≪≫
          (proEtaleConstantRingPullbackComposition b q A).symm).hom).app
        ((finiteCoefficientIntrinsicDerivedComparison S A).obj M) ≫
      (proEtaleConstantRingDerivedPullback A b).map
        ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A q).inv.app M) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A b).inv.app
        ((L(Etale.upperStar 𝐌 q)).obj M) := by
  subst he
  have ht := fun V ↦ finiteCoefficientIntrinsicDerivedComparisonPullbackIso_hom_app_eqToIso A
    w.symm V
  have key := CompCoherence.map_squareIso_hom_app
    (eqToIso (congrArg (fun k ↦ L(Etale.upperStar 𝐌 k)) w.symm))
    (eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback A k) w.symm))
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso_compCoherence A a e)
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso_compCoherence A b e)
    (fun V ↦ by transport_exact ht V) M
  have h₁ := Etale.leftDerivedUpperStarComp_hom_app_congr 𝐌 a e w (w.trans rfl) rfl M
  have h₂ : (Etale.leftDerivedUpperStarComp 𝐌 a e (b ≫ e) (w.trans rfl)).inv.app M =
      (Etale.leftDerivedUpperStarComp 𝐌 a e).inv.app M ≫
        eqToHom (congrArg (fun k ↦ (L(Etale.upperStar 𝐌 k)).obj M) w.symm) := by
    rw [← cancel_epi ((Etale.leftDerivedUpperStarComp 𝐌 a e (b ≫ e) (w.trans rfl)).hom.app M),
      Iso.hom_inv_id_app, h₁]
    simp
  have hsq : (Etale.leftDerivedUpperStarCompSquareIso 𝐌 a b e (b ≫ e) (w.trans rfl) rfl).hom.app M =
      ((Etale.leftDerivedUpperStarComp 𝐌 a e).symm ≪≫
        eqToIso (congrArg (fun k ↦ L(Etale.upperStar 𝐌 k)) w.symm) ≪≫
        Etale.leftDerivedUpperStarComp 𝐌 b e).hom.app M := by
    rw [Etale.leftDerivedUpperStarCompSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      h₂, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, NatTrans.comp_app,
      eqToIso.hom, eqToHom_app, Category.assoc]
  simp only [eqToHom_refl, Functor.whiskerLeft_id', Category.id_comp]
  rw [hsq]
  transport_exact key

/-- **The comparison `C` carries the étale base change map to the pro-étale one.** For a
commutative square `b ≫ q = a ≫ e` with `e = q`, the comparison `C` carries the étale base change
map `q^* q_* M ⟶ a_* b^* M` to the pro-étale constant-ring base change map
`e^* q_* (C M) ⟶ a_* b^* (C M)`, through the commutations of `C` with derived pullbacks and direct
images. -/
theorem map_kernelBaseChange_comp_pushforward
    (M : FiniteCoefficientEtaleDerivedCategory P (ULift.{u + 1, u} A)) :
    (Functor.whiskerLeft (finiteCoefficientIntrinsicDerivedComparison S A)
        (eqToHom (congrArg (proEtaleConstantRingDerivedPullback A) he)) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A q).inv).app
        ((Etale.lowerStar 𝐌 q).rightDerivedFunctor.obj M) ≫
      (finiteCoefficientIntrinsicDerivedComparison P A).map
        (Adjunction.kernelBaseChange (Etale.derivedUpperStarLowerStarAdjunction 𝐌 q)
          (Etale.derivedUpperStarLowerStarAdjunction 𝐌 a)
          (Etale.leftDerivedUpperStarCompSquareIso 𝐌 a b q (b ≫ q) (w.trans (by rw [he])) rfl)
          M) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPushforward A a).app
        ((L(Etale.upperStar 𝐌 b)).obj M) =
    (proEtaleConstantRingDerivedPullback A e).map
        ((finiteCoefficientIntrinsicDerivedComparisonPushforward A q).app M) ≫
      (mateEquiv (proEtaleConstantRingAdjunction A q).mapDerivedCategoryRightDerivedAdjunction
        (proEtaleConstantRingAdjunction A a).mapDerivedCategoryRightDerivedAdjunction
        (TwoSquare.mk (proEtaleConstantRingDerivedPullback A e)
          (proEtaleConstantRingDerivedPullback A q) (proEtaleConstantRingDerivedPullback A a)
          (proEtaleConstantRingDerivedPullback A b)
          (proEtaleConstantRingPullbackComposition a e A ≪≫
            eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback A k) w.symm) ≪≫
            (proEtaleConstantRingPullbackComposition b q A).symm).hom)).app
        ((finiteCoefficientIntrinsicDerivedComparison P A).obj M) ≫
      (proEtaleConstantRingPushforward A a).rightDerivedFunctor.map
        ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A b).inv.app M) := by
  have key := Adjunction.kernelBaseChange_cube
    (Etale.derivedUpperStarLowerStarAdjunction 𝐌 q) (Etale.derivedUpperStarLowerStarAdjunction 𝐌 a)
    (proEtaleConstantRingAdjunction A q).mapDerivedCategoryRightDerivedAdjunction
    (proEtaleConstantRingAdjunction A a).mapDerivedCategoryRightDerivedAdjunction
    (Etale.leftDerivedUpperStarCompSquareIso 𝐌 a b q (b ≫ q) (w.trans (by rw [he])) rfl)
    (TwoSquare.mk (proEtaleConstantRingDerivedPullback A e)
      (proEtaleConstantRingDerivedPullback A q) (proEtaleConstantRingDerivedPullback A a)
      (proEtaleConstantRingDerivedPullback A b)
      (proEtaleConstantRingPullbackComposition a e A ≪≫
        eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback A k) w.symm) ≪≫
        (proEtaleConstantRingPullbackComposition b q A).symm).hom)
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A q).inv
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A a).inv
    (Functor.whiskerLeft (finiteCoefficientIntrinsicDerivedComparison S A)
        (eqToHom (congrArg (proEtaleConstantRingDerivedPullback A) he)) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A q).inv)
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A b).inv
    (fun V ↦ by transport_exact map_leftDerivedUpperStarCompSquareIso_hom_app A q e he b a w V) M
  transport_exact key

end AlgebraicGeometry.ProEtale
