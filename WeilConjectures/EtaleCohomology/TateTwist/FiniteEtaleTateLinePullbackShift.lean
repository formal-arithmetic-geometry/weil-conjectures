/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLinePullbackCharacteristic
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ProjectiveLineCohomologyChartBoundary
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.PullbackTensorLineShift

/-!
# The shifted pullback of the finite étale Tate line

Let `Λ` be a ring of characteristic `m`, `a : X ⟶ Y`, `q : Y ⟶ S` with `m` invertible on `Y`. The
identification `La^* Lq^* Λ(1)[2] ≅ (a^* (μₘ ⊗ Λ))[2]` pulled back from `Lq^* Λ(1)[2] ≅ (μₘ ⊗ Λ)[2]`,
followed by the comparison `τ : a^*(μₘ ⊗ Λ) ≅ μₘ ⊗ Λ` of
`AlgebraicGeometry.Etale.exists_upperStarFiniteEtaleTateLineIso`, is the identification
`La^* Lq^* Λ(1)[2] ≅ Λ_X(1)[2] ≅ (μₘ ⊗ Λ)[2]` on `X`
(`AlgebraicGeometry.Etale.exists_upperStarFiniteEtaleTateLineIso_shift`).
-/

@[expose] public section


universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor

variable {D₀ D₁ : Type*} [Category* D₀] [Category* D₁]

/-- If `L t_P⁻¹ ≫ u = σ ≫ t ≫ t_W⁻¹`, then `L (e₀ ≪≫ S₀ t_P)` followed by the commutation of `L`
with the shifts at `L_P` and `S₁ σ`, `S₁ t` is `L e₀` followed by the commutation at `T_P`,
`S₁ u` and `S₁ t_W`. -/
lemma mapIso_trans_commShift_trans_eq (La : D₀ ⥤ D₁) (S0 : D₀ ⥤ D₀) (S1 : D₁ ⥤ D₁)
    (csLa : S0 ⋙ La ≅ La ⋙ S1) {N TP LP : D₀} {TW LW' LW : D₁} (e0 : N ≅ S0.obj TP)
    (tP : TP ≅ LP) (u : La.obj TP ≅ TW) (tW : TW ≅ LW) (σ : La.obj LP ≅ LW') (t : LW' ≅ LW)
    (h : La.map tP.inv ≫ u.hom = σ.hom ≫ t.hom ≫ tW.inv) :
    (La.mapIso (e0 ≪≫ S0.mapIso tP) ≪≫ csLa.app LP ≪≫ S1.mapIso σ) ≪≫ S1.mapIso t =
      (La.mapIso e0 ≪≫ (csLa.app TP ≪≫ S1.mapIso u)) ≪≫ S1.mapIso tW := by
  have hn := csLa.hom.naturality tP.hom
  simp only [Functor.comp_map] at hn
  have h' : u.hom ≫ tW.hom = La.map tP.hom ≫ σ.hom ≫ t.hom := by
    rw [← cancel_epi (La.map tP.inv), reassoc_of% h]
    simp [← La.map_comp_assoc]
  ext
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn]
  simp only [← Functor.map_comp, h']

end CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [NeZero (ringChar Λ)] [Finite Λ]

/-- **The shifted pullback of the finite étale Tate line.** For `a : X ⟶ Y`, `q : Y ⟶ S` and `m`
invertible on `Y`, there is a comparison `τ : a^*(μₘ ⊗ Λ) ≅ μₘ ⊗ Λ` sending `1 ⊗ ζ` to
`1 ⊗ a^* ζ`, such that the identification `La^* Lq^* Λ(1)[2] ≅ (a^*(μₘ ⊗ Λ))[2]` pulled back from
`Lq^* Λ(1)[2] ≅ (μₘ ⊗ Λ)[2]`, followed by `τ[2]`, is `La^* Lq^* Λ(1)[2] ≅ Λ_X(1)[2]` followed by
`Λ(1)[2] ≅ (μₘ ⊗ Λ)[2]`. -/
theorem exists_upperStarFiniteEtaleTateLineIso_shift (m : ℕ) [CharP Λ m] {X Y S : Scheme.{u}}
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] [HasInvertibleExponent Λ S]
    (a : X ⟶ Y) (q : Y ⟶ S) (hY : IsUnit ((m : ℕ) : Γ(Y, ⊤))) :
    ∃ τ : (upperStar (ModuleCat.{u + 1} Λ) a).obj
        (Y.finiteEtaleTateLine m Λ (CharP.cast_eq_zero Λ m)) ≅
      X.finiteEtaleTateLine m Λ (CharP.cast_eq_zero Λ m),
      (∀ (W : Y.Etaleᵒᵖ) (z : (Y.rootsOfUnitySheaf m).obj.obj W),
        ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).homEquiv _ _ τ.hom).hom.app W
            (finiteEtaleTateOneGenerator Λ m Y (CharP.cast_eq_zero Λ m) W 1 z) =
          finiteEtaleTateOneGenerator Λ m X (CharP.cast_eq_zero Λ m) _ 1
            (((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} a).homEquiv _ _
              (upperStarRootsOfUnitySheafToRootsOfUnitySheaf m a)).hom.app W z)) ∧
      leftDerivedUpperStarMapShiftSingleIso (ModuleCat.{u + 1} Λ) a
          (leftDerivedUpperStarTateTwoIso Λ q ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso
            (tateObjectOneIsoFiniteEtaleTateLine Λ m)) ≪≫
          (shiftFunctor _ (2 : ℤ)).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso τ) =
        ((upperStar (ModuleCat.{u + 1} Λ) a).leftDerivedFunctor.mapIso
            (leftDerivedUpperStarTateTwoIso Λ q) ≪≫
            leftDerivedUpperStarTateTwoIso Λ a) ≪≫
          (shiftFunctor _ (2 : ℤ)).mapIso (tateObjectOneIsoFiniteEtaleTateLine Λ m) := by
  obtain ⟨τ, hτ, hT⟩ := exists_upperStarFiniteEtaleTateLineIso Λ m a hY
  exact ⟨τ, hτ, Functor.mapIso_trans_commShift_trans_eq _ _ _ _ _ _ _ _ _ _ hT⟩

end AlgebraicGeometry.Etale
