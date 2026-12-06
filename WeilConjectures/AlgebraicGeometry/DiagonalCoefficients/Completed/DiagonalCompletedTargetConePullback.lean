/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedRestrictionPull
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedLineEndpointData
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullbackCanonicalComparison
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullbackLineComponent

/-! # The root-tower limit cone under inverse image

Let `f : X ⟶ S`. The limit cone of a root tower `H` on `S`, read through the comparison
`diagonalCompletedRestrictionPull` of restriction with inverse image, through a completed
Tate-line comparison `cl` which is normalized on the finite roots of unity, and through a termwise
comparison `ρ` of root towers normalized by the roots of unity, is the limit cone of the root
tower on `X`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients
open DiagonalTrace

variable (l : ℕ) [Fact l.Prime]

/-- The root-limit comparison followed by a projection of the root tower is the projection of
the limit of the roots of unity. -/
theorem diagonalRootLimitComparison_inv_π (X : Scheme.{u}) (H : DiagonalSystems l X)
    (roots : H ⋙ diagonalForget l X ≅
      Scheme.proEtaleRootsOfUnityTower X l (Fact.out : l.Prime)) (n : ℕ) :
    (diagonalRootLimitComparison l X H roots).inv ≫
        (diagonalForget l X).map (limit.π H (op n)) ≫ roots.hom.app (op n) =
      limit.π (Scheme.proEtaleRootsOfUnityTower X l (Fact.out : l.Prime)) (op n) := by
  simp [diagonalRootLimitComparison]

/-- A completed Tate-line comparison `cl` whose realization is the line endpoint of the canonical
integral comparison `spIntegralComparison` is normalized on the finite roots of unity: its adjoint
transpose followed by a projection of the roots of unity is the projection followed by the direct
image map of the roots of unity. -/
theorem completedLine_normalization_of_pullEndpoint {X S : Scheme.{u}} (f : X ⟶ S)
    [DiagonalTraceLocalizations l X] [DiagonalTraceLocalizations l S]
    (hX : IsUnit (l : Γ(X, ⊤))) (hS : IsUnit (l : Γ(S, ⊤)))
    (eX : CompletedRealization l X) (eS : CompletedRealization l S)
    (line : PullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) f (zlLine l S) (zlLine l X)
      (spIntegralComparison f l (bottomField l)))
    (cl : (diagonalRealizationPull l f).obj (Scheme.purTwistZlModule S l) ≅
      Scheme.purTwistZlModule X l)
    (hcl : (diagonalPullbackOrdinaryComparison l f eX eS).hom.app (Scheme.purTwistZlModule S l) ≫
        (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).map
          eS.lineIso.hom ≫ line.iso.hom =
      eX.F.map cl.hom ≫ eX.lineIso.hom)
    (n : ℕ) (U : S.ProEtᵒᵖ) (z : (Scheme.purTwistZlOne S l).obj.obj U) :
    (limit.π (Scheme.proEtaleRootsOfUnityTower X l (Fact.out : l.Prime)) (op n)).hom.app
        ((Scheme.proEtaleBaseChange f).op.obj U)
      (((Scheme.proEtaleRingModuleAdjunction f (Scheme.purTwistZlCompletion S l)
        (Scheme.purTwistZlCompletion X l)
        (asIso (diagonalCompletedCoefficientMap l f))).homEquiv _ _
          cl.hom).val.app U z) =
      (Scheme.proEtaleRootsOfUnityDirectImageMap f (l ^ (n + 1))).hom.app U
        ((limit.π (Scheme.proEtaleRootsOfUnityTower S l (Fact.out : l.Prime))
          (op n)).hom.app U z) := by
  obtain ⟨d⟩ := diagonalRealizationPullbackEndpointData_nonempty l f
    (diagonalPullbackCoefficientIso l f) rfl hX hS
  have h := ordinary_line_component l f eX eS ⟨line.iso, by
    rw [Equiv.apply_symm_apply]
    exact line.normalization⟩ d
  have hd : cl.hom = d.completedLine.hom := by
    apply eX.F.map_injective
    rw [← cancel_mono eX.lineIso.hom]
    exact hcl.symm.trans h
  rw [hd]
  exact d.completedLine_normalization n U z

/-- The limit cone of a root tower `H` on `S`, read through `diagonalCompletedRestrictionPull`,
through a completed Tate-line comparison `cl` normalized on the finite roots of unity and through
a termwise comparison `ρ` normalized by the roots of unity, is the limit cone of the root tower
`H'` on `X`. -/
theorem diagonalTargetCone_pullback_of_normalized {X S : Scheme.{u}} (f : X ⟶ S)
    [DiagonalTraceLocalizations l X] [DiagonalTraceLocalizations l S]
    (H : ℕᵒᵖ ⥤ DiagonalMod l S)
    (roots : H ⋙ diagonalForget l S ≅
      Scheme.proEtaleRootsOfUnityTower S l (Fact.out : l.Prime))
    (H' : ℕᵒᵖ ⥤ DiagonalMod l X)
    (roots' : H' ⋙ diagonalForget l X ≅
      Scheme.proEtaleRootsOfUnityTower X l (Fact.out : l.Prime))
    (t₀ : (diagonalCompletedRestriction l S).obj (Scheme.purTwistZlModule S l) ≅ limit H)
    (t₀' : (diagonalCompletedRestriction l X).obj (Scheme.purTwistZlModule X l) ≅ limit H')
    (ht₀ : HEq ((diagonalForget l S).map t₀.hom)
      (diagonalRootLimitComparison l S H roots).inv)
    (ht₀' : HEq ((diagonalForget l X).map t₀'.hom)
      (diagonalRootLimitComparison l X H' roots').inv)
    (cl : (diagonalRealizationPull l f).obj (Scheme.purTwistZlModule S l) ≅
      Scheme.purTwistZlModule X l)
    (hcl : ∀ (n : ℕ) (U : S.ProEtᵒᵖ) (z : (Scheme.purTwistZlOne S l).obj.obj U),
      (limit.π (Scheme.proEtaleRootsOfUnityTower X l (Fact.out : l.Prime)) (op n)).hom.app
          ((Scheme.proEtaleBaseChange f).op.obj U)
        (((Scheme.proEtaleRingModuleAdjunction f (Scheme.purTwistZlCompletion S l)
          (Scheme.purTwistZlCompletion X l)
          (asIso (diagonalCompletedCoefficientMap l f))).homEquiv _ _
            cl.hom).val.app U z) =
        (Scheme.proEtaleRootsOfUnityDirectImageMap f (l ^ (n + 1))).hom.app U
          ((limit.π (Scheme.proEtaleRootsOfUnityTower S l (Fact.out : l.Prime))
            (op n)).hom.app U z))
    (ρ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l f)).obj H ⟶ H')
    (hρ : ∀ n : ℕ,
      (diagonalForget l S).map
        (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).homEquiv
          _ _) (ρ.app (op n))) =
      roots.hom.app (op n) ≫ Scheme.proEtaleRootsOfUnityDirectImageMap f (l ^ (n + 1)) ≫
        (lowerStar Ab.{u + 1} f).map (roots'.inv.app (op n))) (n : ℕ) :
    (diagonalCompletedRestrictionPull l f).inv.app (Scheme.purTwistZlModule S l) ≫
        (diagonalRlimPull l f).map (t₀.hom ≫ limit.π H (op n)) ≫ ρ.app (op n) =
      (diagonalCompletedRestriction l X).map cl.hom ≫ t₀'.hom ≫ limit.π H' (op n) := by
  have : (diagonalForget l S).Faithful := by
    unfold diagonalForget
    infer_instance
  rw [← Iso.app_inv, Iso.inv_comp_eq]
  apply ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).homEquiv
    _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  apply (diagonalForget l S).map_injective
  apply (cancel_mono ((lowerStar Ab.{u + 1} f).map (roots'.hom.app (op n)))).mp
  simp only [Functor.map_comp, Category.assoc, hρ]
  rw [eq_of_heq ht₀, ← (lowerStar Ab.{u + 1} f).map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id]
  rw [Category.comp_id, reassoc_of% (diagonalRootLimitComparison_inv_π l S H roots n)]
  have hf {A B : DiagonalMod l X} (g : A ⟶ B) : (diagonalForget l S).map
      ((lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).map g) =
      (lowerStar Ab.{u + 1} f).map ((diagonalForget l X).map g) := rfl
  rw [hf, hf, hf, ← (lowerStar Ab.{u + 1} f).map_comp, ← (lowerStar Ab.{u + 1} f).map_comp,
    eq_of_heq ht₀', diagonalRootLimitComparison_inv_π]
  ext U z
  have h := eq_of_heq (diagonalCompletedRestrictionPull_homEquiv_section l f
    (Scheme.purTwistZlModule S l) U z)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, AddCommGrpCat.hom_comp,
    AddMonoidHom.coe_comp, Function.comp_apply]
  refine (hcl n U z).symm.trans (congrArg (fun w ↦ (limit.π (Scheme.proEtaleRootsOfUnityTower X l
    (Fact.out : l.Prime)) (op n)).hom.app ((Scheme.proEtaleBaseChange f).op.obj U) w) ?_)
  rw [Adjunction.homEquiv_unit]
  exact congrArg (fun w ↦ cl.hom.val.app _ w) h.symm

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
