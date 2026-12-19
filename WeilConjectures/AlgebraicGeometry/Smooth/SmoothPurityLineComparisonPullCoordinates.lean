/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTwistPullbackTermwiseSheaves
public import WeilConjectures.AlgebraicGeometry.SpTowerP1.TowerP1CoefficientCoordinates
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassRestrictRootComparison

/-!
# The pulled-back Tate line identification and the coefficient coordinates

Let `g` be a geometry of `f : X ⟶ Y` on strict towers and `p` a pullback of the Tate lines along
it. Take for `L_Y` the finite étale Tate line `μ_{ℓ^{n+1}} ⊗ Λ` on `Y`, identified with the level
`n` Tate line through coefficient coordinates on `Y`. Then the induced identification
`levelLineComparisonPullIso` of `Φ_X(f^* L_Y)` with the level `n` Tate line of `X` is the one
given by coefficient coordinates on `X`, transported along a normalized comparison
`f^* L_Y ≅ L_X` of finite étale Tate lines
(`levelLineComparisonPullIso_eq_coefficientCoordinates`).

## Main statements

* `AlgebraicGeometry.Scheme.finiteEtaleTateLine_hom_ext`
* `AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicComparison_finiteEtaleTateLine_hom_ext`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelLineComparisonPullIso_eq_coefficientCoordinates`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace AlgebraicGeometry.Scheme

/-- Maps out of the finite étale Tate line `μ_N ⊗ A` agree if they agree on the generators
`1 ⊗ z`. -/
theorem finiteEtaleTateLine_hom_ext (T : Scheme.{u}) (N : ℕ) (A : Type (u + 1)) [CommRing A]
    (hA : (N : A) = 0) {P : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} A)}
    {f g : finiteEtaleTateLine T N A hA ⟶ P}
    (h : ∀ (U : T.Etaleᵒᵖ) (z : (T.rootsOfUnitySheaf N).obj.obj U),
      f.hom.app U (finiteEtaleTateOneGenerator A N T hA U 1 z) =
        g.hom.app U (finiteEtaleTateOneGenerator A N T hA U 1 z)) :
    f = g := by
  refine Sheaf.hom_ext (sheafify_hom_ext _ _ _ P.property ?_)
  ext U : 2
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  exact h U z

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale

open Scheme

/-- **Maps out of the comparison of the finite étale Tate line.** Two maps out of
`Φ (μ_N ⊗ A)` agree if they agree on the comparisons of the generators `1 ⊗ z` over étale
objects. -/
theorem finiteCoefficientIntrinsicComparison_finiteEtaleTateLine_hom_ext (T : Scheme.{u})
    (A : Type u) [CommRing A] [Finite A] (N : ℕ) (hA : (N : ULift.{u + 1, u} A) = 0)
    {Y : proEtaleRingModules T (proEtaleConstantRing T A)}
    {f g : (finiteCoefficientIntrinsicComparison T A).obj
      (finiteEtaleTateLine T N (ULift.{u + 1, u} A) hA) ⟶ Y}
    (h : ∀ (U : T.Etale) (z : (T.rootsOfUnitySheaf N).obj.obj (op U)),
      f.val.app (op ((toProEt T).obj U)) (comparisonUnitSection T A _ U
          (finiteEtaleTateOneGenerator (ULift.{u + 1, u} A) N T hA (op U) 1 z)) =
        g.val.app (op ((toProEt T).obj U)) (comparisonUnitSection T A _ U
          (finiteEtaleTateOneGenerator (ULift.{u + 1, u} A) N T hA (op U) 1 z))) :
    f = g := by
  apply ((sfIntrinsicModuleEquivalence T A).toAdjunction.homEquiv _ _).injective
  apply ((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T).homEquiv _ _).injective
  refine finiteEtaleTateLine_hom_ext _ _ _ _ (fun U z ↦ ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply sfIntrinsicRealizationUnit_injective T A _ (op ((toProEt T).obj U.unop))
  apply sfIntrinsicModuleEquivalence_counit_app_injective T A Y (op ((toProEt T).obj U.unop))
  exact (counit_app_sfIntrinsicRealizationUnit_homEquiv T A f _ _).trans
    ((h U.unop z).trans (counit_app_sfIntrinsicRealizationUnit_homEquiv T A g _ _).symm)

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {b : SpTowerShriek.Base l E} {X Y : Scheme.{u}} {f : X ⟶ Y}
  (g : SpTowerShriek.Geometry l E b f) {cY : Chern l E Y} {cX : Chern l E X}

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))

/-- **The pulled-back Tate line identification and the coefficient coordinates.** For the finite
étale Tate line `L_Y = μ_{ℓ^{n+1}} ⊗ Λ` on `Y`, identified with the level `n` Tate line by
coefficient coordinates on `Y`, the identification `levelLineComparisonPullIso` of `Φ_X(f^* L_Y)`
with the level `n` Tate line of `X` is the identification by coefficient coordinates on `X`,
transported along a comparison `τ : f^* L_Y ≅ L_X` sending `1 ⊗ z` to `1 ⊗ f^* z`. -/
theorem levelLineComparisonPullIso_eq_coefficientCoordinates (p : LinePullback l E f g cY cX)
    (n : ℕ) [Finite (SpTowerShriek.R l E n)] {hY : IsUnit ((l ^ (n + 1) : ℕ) : Γ(Y, ⊤))}
    {hX : IsUnit ((l ^ (n + 1) : ℕ) : Γ(X, ⊤))} (cY' : SpTowerP1.CoefficientCoordinates l E n Y hY)
    (cX' : SpTowerP1.CoefficientCoordinates l E n X hX)
    (τ : (Etale.upperStar 𝐌ₙ f).obj (Y.finiteEtaleTateLine (l ^ (n + 1))
        (SpTowerP1.levelRing l E n) (SpTowerP1.levelAnnihilates l E n)) ≅
      X.finiteEtaleTateLine (l ^ (n + 1)) (SpTowerP1.levelRing l E n)
        (SpTowerP1.levelAnnihilates l E n))
    (hτ : ∀ (U : Y.Etaleᵒᵖ) (z : (Y.rootsOfUnitySheaf (l ^ (n + 1))).obj.obj U),
      ((Etale.upperStarLowerStarAdjunction 𝐌ₙ f).homEquiv _ _ τ.hom).hom.app U
          (finiteEtaleTateOneGenerator (SpTowerP1.levelRing l E n) (l ^ (n + 1)) Y
            (SpTowerP1.levelAnnihilates l E n) U 1 z) =
        finiteEtaleTateOneGenerator (SpTowerP1.levelRing l E n) (l ^ (n + 1)) X
          (SpTowerP1.levelAnnihilates l E n)
          ((MorphismProperty.Over.pullback @Etale ⊤ f).op.obj U) 1
          (((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).homEquiv _ _
            (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (l ^ (n + 1)) f)).hom.app U z)) :
    levelLineComparisonPullIso l E g p n _ (cY'.line ≪≫ (lineEvaluation l E cY n).symm) =
      (finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).mapIso τ ≪≫ cX'.line ≪≫
        (lineEvaluation l E cX n).symm := by
  ext1
  rw [← cancel_mono (lineEvaluation l E cX n).hom, ← cancel_epi
    ((finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app _)]
  apply ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).homEquiv _ _).injective
  refine finiteCoefficientIntrinsicComparison_finiteEtaleTateLine_hom_ext Y _ _ _ (fun U z ↦ ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine (proEtaleConstantRingAdjunction_unit_comp_map_val_app _ f _ _ _).trans
    (Eq.trans ?_ (proEtaleConstantRingAdjunction_unit_comp_map_val_app _ f _ _ _).symm)
  have hlY := cY'.line_sections (op U) (op ((toProEt Y).obj U)) (𝟙 _) 1 z
  have hlX := cX'.line_sections (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U))
    (op ((toProEt X).obj ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U))) (𝟙 _) 1
    (((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).homEquiv _ _
      (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (l ^ (n + 1)) f)).hom.app (op U) z)
  simp only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hlY hlX
  have hL : (finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app _ ≫
      (levelLineComparisonPullIso l E g p n _ (cY'.line ≪≫ (lineEvaluation l E cY n).symm)).hom ≫
        (lineEvaluation l E cX n).hom =
      (proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).map
        (cY'.line.hom ≫ (lineEvaluation l E cY n).inv) ≫ (levelLinePullIso l E g p n).hom ≫
        (lineEvaluation l E cX n).hom := by
    simp [levelLineComparisonPullIso]
  have hR : (finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app _ ≫
      ((finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).mapIso τ ≪≫ cX'.line ≪≫
        (lineEvaluation l E cX n).symm).hom ≫ (lineEvaluation l E cX n).hom =
      (finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app _ ≫
        (finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).map τ.hom ≫
        cX'.line.hom := by
    simp
  rw [hL, hR]
  have hnorm := p.normalization n (op ((toProEt Y).obj U))
  simp only [adjointSection_eq] at hnorm
  have hτ' : τ.hom.hom.app (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U))
      (((Etale.upperStarLowerStarAdjunction 𝐌ₙ f).unit.app _).hom.app (op U)
        (finiteEtaleTateOneGenerator (SpTowerP1.levelRing l E n) (l ^ (n + 1)) Y
          (SpTowerP1.levelAnnihilates l E n) (op U) 1 z)) =
      finiteEtaleTateOneGenerator (SpTowerP1.levelRing l E n) (l ^ (n + 1)) X
        (SpTowerP1.levelAnnihilates l E n)
        (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)) 1
        (((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).homEquiv _ _
          (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (l ^ (n + 1)) f)).hom.app (op U) z) := by
    refine Eq.trans ?_ (hτ (op U) z)
    rw [Adjunction.homEquiv_unit]
    rfl
  have h1 := (congrArg (fun k ↦ k.val.app (op ((toProEt Y).obj U))
      (comparisonUnitSection Y (SpTowerShriek.R l E n) _ U
        (finiteEtaleTateOneGenerator (SpTowerP1.levelRing l E n) (l ^ (n + 1)) Y
          (SpTowerP1.levelAnnihilates l E n) (op U) 1 z)))
      ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.naturality
        (cY'.line.hom ≫ (lineEvaluation l E cY n).inv))).symm.trans
    (congrArg (fun w ↦ ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app
      ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY))).val.app (op ((toProEt Y).obj U))
        ((lineEvaluation l E cY n).inv.val.app (op ((toProEt Y).obj U)) w)) hlY)
  have h3 := hnorm ((toSheafify (ProEt.topology Y) ((Functor.const Y.ProEtᵒᵖ).obj
      (CommRingCat.of (SpTowerP1.levelRing l E n)))).app (op ((toProEt Y).obj U)) 1)
    ((cartierRootsIso Y (l ^ (n + 1)) (pow_pos (Fact.out : l.Prime).pos _) hY).hom.hom.app
      (op ((toProEt Y).obj U)) (((comparisonAdjunction AddCommGrpCat.{u + 1} Y).unit.app
        (Y.rootsOfUnitySheaf (l ^ (n + 1)))).hom.app (op U) z))
  rw [restrictRoot_cartierRootsIso_unit l f n hY hX U z] at h3
  have hpf (V : Y.ProEtᵒᵖ)
      {M N : proEtaleRingModules X (proEtaleConstantRing X (SpTowerShriek.R l E n))}
      (φ : M ⟶ N) (x : M.val.obj (chart f V)) :
      ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f).map φ).val.app V x =
        φ.val.app (chart f V) x := rfl
  rw [hpf] at h3
  have hLHS := SheafOfModules.comp₃_val_app (V := chart f (op ((toProEt Y).obj U)))
    ((proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).map
      (cY'.line.hom ≫ (lineEvaluation l E cY n).inv)) _ _ h1 rfl h3
  have hRHS := SheafOfModules.comp₃_val_app (V := chart f (op ((toProEt Y).obj U)))
    ((finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app _)
    ((finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).map τ.hom) cX'.line.hom
    (finiteCoefficientIntrinsicComparisonPullbackIso_inv_app_unit_comparisonUnitSection
      (SpTowerShriek.R l E n) f _ U _)
    ((map_comparisonUnitSection X (SpTowerShriek.R l E n) τ.hom _ _).trans (congrArg _ hτ')) hlX
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  simp only [map_one]
  rfl

end AlgebraicGeometry.ProEtale.SpTowerCalculus
