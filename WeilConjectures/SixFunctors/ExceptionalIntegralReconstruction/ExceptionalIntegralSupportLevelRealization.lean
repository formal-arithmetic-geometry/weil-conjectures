/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSystemLeftBridge
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProSupportRealization
public import WeilConjectures.AlgebraicGeometry.Sf.SfOpenExceptionalBaseChange
public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelRealization
import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalProOpenEvaluationUnit
import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelOpenUnit
import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelProperCounit
import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProEtaleCoordinatesNaturality

/-!
# Finite evaluation of the proper/open system word through pro-étale realizations

For systems `s` over a compactification `c = (X ⟶[i] Z ⟶[g] Y)`, the level-`n` evaluation of the
proper/open system word `s.left` is identified with the intrinsic compact-support candidate
`Rg_* i_!` of the evaluated system, using only the pro-étale construction `s.properOpen`: the
coordinate/evaluation comparisons `integralExceptionalCoordinatesInvFixed`, the finite
evaluations of `s.properOpen`, the level realizations `integralExceptionalProLevelOpen` and
`integralExceptionalProLevelProper`, and the intrinsic comparisons.

For any system operations, the level-`n` evaluations of `openBridge` and `properBridge`, followed
by the evaluations of the system operations, are the corresponding open and proper
identifications (`openBridge_levelRealization`, `properBridge_levelRealization`), and hence the
level-`n` evaluation of `systemLeftBridge` is this identification.

## Main definitions

* `Systems.openLevelFixed`, `Systems.openLevelRealization`: the level-`n` evaluation of the open
  word `coordinates ⋙ j_! ⋙ coordinates⁻¹` is the extension by zero, on fixed and on intrinsic
  pro-étale sheaves.
* `Systems.properLevelFixed`, `Systems.properLevelRealization`: the level-`n` evaluation of the
  proper word `coordinates ⋙ Rg_* ⋙ coordinates⁻¹` is the derived direct image, on fixed and on
  intrinsic pro-étale sheaves.
* `Systems.supportLevelRealization`: the level-`n` evaluation of `s.left` is the intrinsic
  compact-support candidate.
* `Systems.openAdjunction`, `Systems.properAdjunction`: the adjunctions of the open and proper
  words in coordinates with sequence pullback.

## Main statements

* `Systems.openLevelRealization_inv`: the inverse of `Systems.openLevelRealization` is the
  transpose of the evaluation comparison of sequence pullback.
* `Systems.properLevelRealization_counit`: `Systems.properLevelRealization` satisfies the counit
  equation of `Systems.properAdjunction` and the finite adjunction.
* `openBridge_levelRealization`, `properBridge_levelRealization`: the level-`n` evaluations of
  `openBridge` and `properBridge` are the open and proper identifications.
* `systemLeftBridge_levelRealization`: the level-`n` evaluation of `systemLeftBridge`, followed by
  `supportEvaluation`, is `Systems.supportLevelRealization`.

## Implementation details

`openBridge` and `properBridge` are the comparisons of left and right adjoints of sequence
pullback, and the open and direct-image evaluations of the system operations are fixed by
their transpose and counit equations. So `openBridge_levelRealization` and
`properBridge_levelRealization` reduce to the corresponding equations for the pro-étale
identifications (`Systems.openLevelRealization_inv`, `Systems.properLevelRealization_counit`).
These are proved on fixed pro-étale sheaves (`Systems.openLevelFixed_unit`,
`Systems.properLevelFixed_counit`) from the unit and counit equations of the pro-étale
construction and of its level realizations, the evaluation comparison of sequence pullback
(`pullbackTensorDerivedEvaluation_hom_app_coordinatesInv`), and the intrinsic mates
(`sfIntrinsicDerivedDirectImageComparison_mate`, `sfIntrinsicDerivedOpenComparison_mate`).
Each equation is reduced to a diagram chase in an arbitrary category.

`systemLeftBridge_levelRealization` follows from the open and proper statements by the
naturality of the finite evaluation of the system direct image.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization SheafOfModules

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

/-- The intrinsic and fixed open extensions by zero agree on derived categories. -/
def sfIntrinsicDerivedOpenComparison (n : ℕ) :
    (sfIntrinsicDerivedEquivalence X (Padic.coefficientExtensionRing l E (n + 1))).functor ⋙
        (sfIntrinsicExtensionByZero c.i
          (Padic.coefficientExtensionRing l E (n + 1))).mapDerivedCategory ≅
      (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory ⋙
        (sfIntrinsicDerivedEquivalence c.Z (Padic.coefficientExtensionRing l E (n + 1))).functor :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    Functor.mapDerivedCategoryNatIso
      (ProEtale.sfIntrinsicOpenExtensionComparison (Padic.coefficientExtensionRing l E (n + 1))
        c.i) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

/-- The open word `coordinates ⋙ j_! ⋙ coordinates⁻¹` on `coordinates⁻¹ N`, evaluated at level
`n` and realized on fixed pro-étale sheaves, is the fixed extension by zero of the realized
evaluation of `coordinates⁻¹ N`: the coordinate/evaluation comparisons, the open evaluation of
`s.properOpen` and the level open realization `integralExceptionalProLevelOpen`. -/
def Systems.openLevelFixed (s : Systems l E c) (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (sfIntrinsicDerivedEquivalence c.Z (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
      ((coefficientSequenceDerivedEvaluation l E c.Z n).obj
        ((coordinates l E c.Z).inverse.obj (s.properOpen.val.derivedOpen.obj
          ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N))))) ≅
    (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.obj
      ((sfIntrinsicDerivedEquivalence X (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
        ((coefficientSequenceDerivedEvaluation l E X n).obj
          ((coordinates l E X).inverse.obj N))) :=
  let M := (coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N)
  integralExceptionalCoordinatesInvFixed l E c.Z s.siteZ.proEvaluation
      (s.properOpen.val.derivedOpen.obj M) n ≪≫
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.mapIso
      ((s.properOpen.val.openDerivedEvaluation n).app M ≪≫
        (s.properOpen.val.levelDerivedOpen n).mapIso
          ((s.siteX.proEvaluation.evaluation n).mapIso ((coordinates l E X).counitIso.app N))) ≪≫
    (integralExceptionalProLevelOpen l E c s.properOpen n).app
      ((s.siteX.proEvaluation.evaluation n).obj N) ≪≫
    (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.mapIso
      (integralExceptionalCoordinatesInvFixed l E X s.siteX.proEvaluation N n).symm

/-- The level-`n` evaluation of the open word `coordinates ⋙ j_! ⋙ coordinates⁻¹` on
`coordinates⁻¹ N` is the intrinsic extension by zero of the evaluation of `coordinates⁻¹ N`:
`Systems.openLevelFixed`, transported to intrinsic sheaves. -/
def Systems.openLevelRealization (s : Systems l E c) (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (coefficientSequenceDerivedEvaluation l E c.Z n).obj
      ((coordinates l E c.Z).inverse.obj (s.properOpen.val.derivedOpen.obj
        ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N)))) ≅
    (sfIntrinsicExtensionByZero c.i
        (Padic.coefficientExtensionRing l E (n + 1))).mapDerivedCategory.obj
      ((coefficientSequenceDerivedEvaluation l E X n).obj ((coordinates l E X).inverse.obj N)) :=
  let A := Padic.coefficientExtensionRing l E (n + 1)
  (sfIntrinsicDerivedEquivalence c.Z A).counitIso.symm.app _ ≪≫
    (sfIntrinsicDerivedEquivalence c.Z A).functor.mapIso (s.openLevelFixed l E c n N) ≪≫
    (sfIntrinsicDerivedOpenComparison l E c n).symm.app _ ≪≫
    (sfIntrinsicExtensionByZero c.i A).mapDerivedCategory.mapIso
      ((sfIntrinsicDerivedEquivalence X A).counitIso.app _)

/-- The proper word `coordinates ⋙ Rg_* ⋙ coordinates⁻¹` on `coordinates⁻¹ M`, evaluated at
level `n` and realized on fixed pro-étale sheaves, is the fixed derived direct image of the
realized evaluation of `coordinates⁻¹ M`: the coordinate/evaluation comparisons, the
direct-image evaluation of `s.properOpen` and the level proper realization
`integralExceptionalProLevelProper`. -/
def Systems.properLevelFixed (s : Systems l E c) (n : ℕ)
    (M : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (sfIntrinsicDerivedEquivalence Y (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
      ((coefficientSequenceDerivedEvaluation l E Y n).obj
        ((coordinates l E Y).inverse.obj (s.properOpen.val.properDerived.system.direct.obj
          ((coordinates l E c.Z).functor.obj ((coordinates l E c.Z).inverse.obj M))))) ≅
    (ProEtale.lowerStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).rightDerivedFunctor.obj
      ((sfIntrinsicDerivedEquivalence c.Z (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
        ((coefficientSequenceDerivedEvaluation l E c.Z n).obj
          ((coordinates l E c.Z).inverse.obj M))) :=
  let K := (coordinates l E c.Z).functor.obj ((coordinates l E c.Z).inverse.obj M)
  integralExceptionalCoordinatesInvFixed l E Y s.siteY.proEvaluation
      (s.properOpen.val.properDerived.system.direct.obj K) n ≪≫
    (integralExceptionalProRealization l E Y n).mapDerivedCategory.mapIso
      ((s.properOpen.val.properDerived.directEvaluation n).app K ≪≫
        (s.properOpen.val.properDerived.level n).direct.mapIso
          ((s.siteZ.proEvaluation.evaluation n).mapIso
            ((coordinates l E c.Z).counitIso.app M))) ≪≫
    (integralExceptionalProLevelProper l E c s.properOpen n).app
      ((s.siteZ.proEvaluation.evaluation n).obj M) ≪≫
    (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1}
      (Padic.coefficientExtensionRing l E (n + 1)))) c.g).rightDerivedFunctor.mapIso
      (integralExceptionalCoordinatesInvFixed l E c.Z s.siteZ.proEvaluation M n).symm

/-- The level-`n` evaluation of the proper word `coordinates ⋙ Rg_* ⋙ coordinates⁻¹` on
`coordinates⁻¹ M` is the intrinsic derived direct image of the evaluation of
`coordinates⁻¹ M`: `Systems.properLevelFixed`, transported to intrinsic sheaves. -/
def Systems.properLevelRealization (s : Systems l E c) (n : ℕ)
    (M : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (coefficientSequenceDerivedEvaluation l E Y n).obj
      ((coordinates l E Y).inverse.obj (s.properOpen.val.properDerived.system.direct.obj
        ((coordinates l E c.Z).functor.obj ((coordinates l E c.Z).inverse.obj M)))) ≅
    (proEtaleConstantDerivedDirectImage c.g (Padic.coefficientExtensionRing l E (n + 1))).obj
      ((coefficientSequenceDerivedEvaluation l E c.Z n).obj
        ((coordinates l E c.Z).inverse.obj M)) :=
  let A := Padic.coefficientExtensionRing l E (n + 1)
  let EY := sfIntrinsicDerivedEquivalence Y A
  let e := s.properLevelFixed l E c n M
  EY.counitIso.symm.app _ ≪≫ EY.functor.mapIso e ≪≫
    (sfIntrinsicDerivedDirectImageComparison c.g A).symm.app _ ≪≫
    (proEtaleConstantDerivedDirectImage c.g A).mapIso
      ((sfIntrinsicDerivedEquivalence c.Z A).counitIso.app _)

/-- The level-`n` evaluation of the proper/open system word `s.left` on `coordinates⁻¹ N` is
the intrinsic compact-support candidate of the evaluation of `coordinates⁻¹ N`: the coordinate
counit at `c.Z`, followed by `Systems.properLevelRealization` and the direct image of
`Systems.openLevelRealization`. -/
def Systems.supportLevelRealization (s : Systems l E c) (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (coefficientSequenceDerivedEvaluation l E Y n).obj
      ((s.left l E c).obj ((coordinates l E X).inverse.obj N)) ≅
    (sfAmbientCompactSupportCandidate (Padic.coefficientExtensionRing l E (n + 1)) c).obj
      ((coefficientSequenceDerivedEvaluation l E X n).obj ((coordinates l E X).inverse.obj N)) :=
  let M := s.properOpen.val.derivedOpen.obj
    ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N))
  (coefficientSequenceDerivedEvaluation l E Y n).mapIso ((coordinates l E Y).inverse.mapIso
      (s.properOpen.val.properDerived.system.direct.mapIso
        ((coordinates l E c.Z).counitIso.app M).symm)) ≪≫
    s.properLevelRealization l E c n M ≪≫
    (proEtaleConstantDerivedDirectImage c.g (Padic.coefficientExtensionRing l E (n + 1))).mapIso
      (s.openLevelRealization l E c n N)

/-- The adjunction between sequence pullback along `c.g` and the pro-étale proper direct image
in coordinates. -/
def Systems.properAdjunction (s : Systems l E c) :
    pull l E c.g ⊣ (coordinates l E c.Z).functor ⋙ s.properOpen.val.properDerived.system.direct ⋙
        (coordinates l E Y).inverse :=
  let adj := ((coordinates l E Y).toAdjunction.comp
    s.properOpen.val.properDerived.system.adjunction).comp
      (coordinates l E c.Z).symm.toAdjunction
  let e : ((coordinates l E Y).functor ⋙ s.properOpen.val.properDerived.system.inverse) ⋙
      (coordinates l E c.Z).inverse ≅ pull l E c.g :=
    Functor.isoWhiskerRight (derivedInverseBridge l E c.g s.properOpen.val.properDerived) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (coordinates l E c.Z).unitIso.symm ≪≫ Functor.rightUnitor _
  adj.ofNatIsoLeft e

/-- The counit of `Systems.properAdjunction` is the coordinate transport of the pro-étale
counit. -/
theorem Systems.properAdjunction_counit (s : Systems l E c)
    (M : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (s.properAdjunction l E c).counit.app ((coordinates l E c.Z).inverse.obj M) =
      (derivedInverseCoordinates l E c.g s.properOpen.val.properDerived
          (s.properOpen.val.properDerived.system.direct.obj
            ((coordinates l E c.Z).functor.obj ((coordinates l E c.Z).inverse.obj M)))).hom ≫
        (coordinates l E c.Z).inverse.map
          (s.properOpen.val.properDerived.system.adjunction.counit.app
              ((coordinates l E c.Z).functor.obj ((coordinates l E c.Z).inverse.obj M)) ≫
            (coordinates l E c.Z).counitIso.hom.app M) := by
  simp [Systems.properAdjunction, derivedInverseCoordinates, Equivalence.unitInv_app_inverse]


/-- The diagram chase for `Systems.properLevelFixed_counit`, in an arbitrary category. -/
private theorem properCounit_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ p₁ p₂ q q₁ q₁' : C}
    {a₁ : o₀ ⟶ o₁} {a₂ : o₁ ⟶ o₂} {a₃ : o₂ ⟶ o₃} {a₄ : o₃ ⟶ o₄} {xi : o₄ ⟶ o₅} {x : o₅ ⟶ o₄}
    {b₁ : o₄ ⟶ o₆} {b₂ : o₆ ⟶ o₇} {b₃ : o₇ ⟶ o₈} {b₄ : o₈ ⟶ o₉} {ε : o₉ ⟶ o₁₀}
    {d₁ : o₃ ⟶ p₁} {d₂ : p₁ ⟶ p₂} {ρ : p₂ ⟶ o₇} {εV : o₈ ⟶ q} {ci : q ⟶ o₁₀} {cv : p₂ ⟶ q}
    {k₁ : o₂ ⟶ q₁} {k₂ : q₁ ⟶ q} {r₁ : o₁ ⟶ q₁'} {r₂ : q₁' ⟶ o₁₀} {cm : o₁₀ ⟶ q}
    (hx : xi ≫ x = 𝟙 _) (hb : a₄ ≫ b₁ ≫ b₂ = d₁ ≫ d₂ ≫ ρ) (hc : b₄ ≫ ε = εV ≫ ci)
    (hd : ρ ≫ b₃ ≫ εV = cv) (he : a₃ ≫ d₁ ≫ d₂ ≫ cv = k₁ ≫ k₂)
    (hf : r₁ ≫ r₂ ≫ cm = a₂ ≫ k₁ ≫ k₂) (hm : cm ≫ ci = 𝟙 _) :
    a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ xi ≫ x ≫ b₁ ≫ b₂ ≫ b₃ ≫ b₄ ≫ ε = a₁ ≫ r₁ ≫ r₂ := by
  rw [reassoc_of% hx, reassoc_of% hb, hc, reassoc_of% hd, reassoc_of% he, ← reassoc_of% hf, hm,
    Category.comp_id]

/-- On fixed pro-étale sheaves, `Systems.properLevelFixed` satisfies the counit equation of the
adjunctions `Systems.properAdjunction` and `D(g^*) ⊣ Rg_*`, through
`derivedInverseLevelFixed`. -/
theorem Systems.properLevelFixed_counit (s : Systems l E c) (n : ℕ)
    (M : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (derivedInverseLevelFixed l E c.g s.properOpen.val.properDerived n
        (s.properOpen.val.properDerived.system.direct.obj
          ((coordinates l E c.Z).functor.obj ((coordinates l E c.Z).inverse.obj M)))).hom ≫
      (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategory.map
        (s.properLevelFixed l E c n M).hom ≫
      (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g
        ).mapDerivedCategoryRightDerivedAdjunction.counit.app
        ((sfIntrinsicDerivedEquivalence c.Z
          (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
          ((coefficientSequenceDerivedEvaluation l E c.Z n).obj
            ((coordinates l E c.Z).inverse.obj M))) =
    (sfIntrinsicDerivedEquivalence c.Z (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
      ((coefficientSequenceDerivedEvaluation l E c.Z n).map
        ((s.properAdjunction l E c).counit.app ((coordinates l E c.Z).inverse.obj M))) := by
  let PD := s.properOpen.val.properDerived
  let K := (coordinates l E c.Z).functor.obj ((coordinates l E c.Z).inverse.obj M)
  let N' := PD.system.direct.obj K
  let ρY := (integralExceptionalProRealization l E Y n).mapDerivedCategory
  let ρZ := (integralExceptionalProRealization l E c.Z n).mapDerivedCategory
  let gD := (ProEtale.upperStar (ModuleCat.{u + 1}
    (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategory
  let Rg := (ProEtale.lowerStar (ModuleCat.{u + 1}
    (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).rightDerivedFunctor
  let εF := (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
    (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g
    ).mapDerivedCategoryRightDerivedAdjunction.counit
  let ρI := integralExceptionalProLevelInverse l E c.g s.properOpen.val.properImage n (PD.level n)
  let LP := integralExceptionalProLevelProper l E c s.properOpen n
  let PYe := s.siteY.proEvaluation.evaluation n
  let PZe := s.siteZ.proEvaluation.evaluation n
  let cIZ := fun N ↦ integralExceptionalCoordinatesInvFixed l E c.Z s.siteZ.proEvaluation N n
  let cIY := fun N ↦ integralExceptionalCoordinatesInvFixed l E Y s.siteY.proEvaluation N n
  let h := (PD.directEvaluation n).hom.app K ≫
    (PD.level n).direct.map (PZe.map ((coordinates l E c.Z).counitIso.hom.app M))
  have hx : gD.map (cIY N').inv ≫ gD.map (cIY N').hom = 𝟙 _ := by
    rw [← gD.map_comp, Iso.inv_hom_id, gD.map_id]
  have hb : ρI.hom.app (PYe.obj N') ≫ gD.map (ρY.map ((PD.directEvaluation n).hom.app K)) ≫
      gD.map (ρY.map ((PD.level n).direct.map
        (PZe.map ((coordinates l E c.Z).counitIso.hom.app M)))) =
      ρZ.map ((PD.level n).inverse.map ((PD.directEvaluation n).hom.app K)) ≫
      ρZ.map ((PD.level n).inverse.map ((PD.level n).direct.map
        (PZe.map ((coordinates l E c.Z).counitIso.hom.app M)))) ≫
      ρI.hom.app ((PD.level n).direct.obj (PZe.obj M)) := by
    have := ρI.hom.naturality h
    simp only [h, Functor.comp_map, Functor.map_comp, Category.assoc] at this
    exact this.symm
  have hc : gD.map (Rg.map (cIZ M).inv) ≫ εF.app _ = εF.app (ρZ.obj (PZe.obj M)) ≫ (cIZ M).inv :=
    εF.naturality (cIZ M).inv
  have hd := integralExceptionalProLevelProper_counit l E c s.properOpen n (PZe.obj M)
  have he : ρZ.map ((PD.inverseEvaluation n).hom.app N') ≫
      ρZ.map ((PD.level n).inverse.map ((PD.directEvaluation n).hom.app K)) ≫
      ρZ.map ((PD.level n).inverse.map ((PD.level n).direct.map
        (PZe.map ((coordinates l E c.Z).counitIso.hom.app M)))) ≫
      ρZ.map ((PD.level n).adjunction.counit.app (PZe.obj M)) =
      ρZ.map (PZe.map (PD.system.adjunction.counit.app K)) ≫
      ρZ.map (PZe.map ((coordinates l E c.Z).counitIso.hom.app M)) := by
    have he₁ : (PD.inverseEvaluation n).hom.app N' ≫
        (PD.level n).inverse.map ((PD.directEvaluation n).hom.app K) ≫
        (PD.level n).adjunction.counit.app (PZe.obj K) =
        PZe.map (PD.system.adjunction.counit.app K) := PD.counit n K
    have he₂ : (PD.level n).inverse.map ((PD.level n).direct.map
        (PZe.map ((coordinates l E c.Z).counitIso.hom.app M))) ≫
        (PD.level n).adjunction.counit.app (PZe.obj M) =
        (PD.level n).adjunction.counit.app (PZe.obj K) ≫
        PZe.map ((coordinates l E c.Z).counitIso.hom.app M) :=
      (PD.level n).adjunction.counit.naturality _
    have key : (PD.inverseEvaluation n).hom.app N' ≫
        (PD.level n).inverse.map ((PD.directEvaluation n).hom.app K) ≫
        (PD.level n).inverse.map ((PD.level n).direct.map
          (PZe.map ((coordinates l E c.Z).counitIso.hom.app M))) ≫
        (PD.level n).adjunction.counit.app (PZe.obj M) =
        PZe.map (PD.system.adjunction.counit.app K) ≫
        PZe.map ((coordinates l E c.Z).counitIso.hom.app M) := by
      rw [he₂, ← he₁]
      simp only [Category.assoc]
    have := congrArg ρZ.map key
    simp only [Functor.map_comp] at this
    exact this
  have hf := integralExceptionalCoordinatesInvFixed_naturality l E c.Z s.siteZ.proEvaluation
    (PD.system.adjunction.counit.app K ≫ (coordinates l E c.Z).counitIso.hom.app M) n
  simp only [Functor.map_comp, Category.assoc] at hf
  have hm : (cIZ M).hom ≫ (cIZ M).inv = 𝟙 _ := Iso.hom_inv_id _
  simp only [Systems.properLevelFixed, derivedInverseLevelFixed, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc,
    Systems.properAdjunction_counit]
  exact properCounit_chase hx hb hc hd he hf hm


/-- The diagram chase for `Systems.properLevelRealization_counit`, in an arbitrary category. -/
private theorem properRealization_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ : C}
    {cZi : o₀ ⟶ o₁} {χ : o₁ ⟶ o₂} {lh : o₂ ⟶ o₃} {yh : o₃ ⟶ o₄} {yi : o₄ ⟶ o₃}
    {φ : o₃ ⟶ o₅} {di : o₅ ⟶ o₆} {rc : o₆ ⟶ o₇} {ε : o₇ ⟶ o₈}
    {gφ : o₂ ⟶ o₉} {lh' : o₉ ⟶ o₅} {ε' : o₆ ⟶ o₁₀} {cZh : o₁₀ ⟶ o₈} {εF : o₉ ⟶ o₁₀}
    {w : o₁ ⟶ o₁₀} {g : o₀ ⟶ o₈}
    (h₁ : yh ≫ yi = 𝟙 _) (h₂ : lh ≫ φ = gφ ≫ lh') (h₃ : rc ≫ ε = ε' ≫ cZh)
    (h₄ : lh' ≫ di ≫ ε' = εF) (h₅ : χ ≫ gφ ≫ εF = w) (h₆ : cZi ≫ w ≫ cZh = g) :
    cZi ≫ χ ≫ lh ≫ yh ≫ yi ≫ φ ≫ di ≫ rc ≫ ε = g := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, reassoc_of% h₄, reassoc_of% h₅, h₆]

/-- `Systems.properLevelRealization` satisfies the counit equation of the adjunctions
`Systems.properAdjunction` and `finiteAdj`, through the evaluation comparison of sequence
pullback. -/
theorem Systems.properLevelRealization_counit (s : Systems l E c) (n : ℕ)
    (M : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (pullbackTensorDerivedEvaluation l E c.g n).hom.app
        ((coordinates l E Y).inverse.obj (s.properOpen.val.properDerived.system.direct.obj
          ((coordinates l E c.Z).functor.obj ((coordinates l E c.Z).inverse.obj M)))) ≫
      (finiteDerivedPullback l E n c.g).map (s.properLevelRealization l E c n M).hom ≫
      (finiteAdj l E c.g n).counit.app ((coefficientSequenceDerivedEvaluation l E c.Z n).obj
        ((coordinates l E c.Z).inverse.obj M)) =
    (coefficientSequenceDerivedEvaluation l E c.Z n).map
      ((s.properAdjunction l E c).counit.app ((coordinates l E c.Z).inverse.obj M)) := by
  let A := Padic.coefficientExtensionRing l E (n + 1)
  let ιY := sfIntrinsicDerivedEquivalence Y A
  let ιZ := sfIntrinsicDerivedEquivalence c.Z A
  let fp := finiteDerivedPullback l E n c.g
  let sq := sfIntrinsicDerivedPullbackSquare A c.g
  let d := sfIntrinsicDerivedDirectImageComparison c.g A
  let εfin := (finiteAdj l E c.g n).counit
  let εF := (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A)) c.g
    ).mapDerivedCategoryRightDerivedAdjunction.counit
  let Ev := coefficientSequenceDerivedEvaluation l E c.Z n
  let K := (coordinates l E c.Z).inverse.obj M
  let N' := s.properOpen.val.properDerived.system.direct.obj ((coordinates l E c.Z).functor.obj K)
  let φ := s.properLevelFixed l E c n M
  let χ := derivedInverseLevelFixed l E c.g s.properOpen.val.properDerived n N'
  let X₀ := ιZ.inverse.obj (Ev.obj K)
  let Y₀ := (coefficientSequenceDerivedEvaluation l E Y n).obj ((coordinates l E Y).inverse.obj N')
  have h₁ : fp.map (ιY.counitIso.hom.app Y₀) ≫ fp.map (ιY.counitIso.inv.app Y₀) = 𝟙 _ := by
    rw [← fp.map_comp, Iso.hom_inv_id_app, fp.map_id]
  have h₂ := sq.hom.naturality φ.hom
  dsimp only [Functor.comp_map] at h₂
  have h₃ := εfin.naturality (ιZ.counitIso.hom.app (Ev.obj K))
  dsimp only [Functor.comp_map, Functor.id_map] at h₃
  have h₄ : sq.hom.app _ ≫ fp.map (d.inv.app X₀) ≫ εfin.app (ιZ.functor.obj X₀) =
      ιZ.functor.map (εF.app X₀) := by
    have hm := mateEquiv_counit (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} A)) c.g).mapDerivedCategoryRightDerivedAdjunction (finiteAdj l E c.g n)
      (TwoSquare.mk _ _ _ _ sq.inv) X₀
    have hmate : mateEquiv (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
        (ULift.{u + 1} A)) c.g).mapDerivedCategoryRightDerivedAdjunction (finiteAdj l E c.g n)
        (TwoSquare.mk _ _ _ _ sq.inv) = d.inv := sfIntrinsicDerivedDirectImageComparison_mate A c.g
    rw [hmate] at hm
    rw [hm, Iso.hom_inv_id_app_assoc]
  have h₅ := congrArg ιZ.functor.map (s.properLevelFixed_counit l E c n M)
  simp only [Functor.map_comp] at h₅
  have h₆ := ιZ.counitIso.inv.naturality (Ev.map ((s.properAdjunction l E c).counit.app K))
  dsimp only [Functor.comp_map, Functor.id_map] at h₆
  rw [pullbackTensorDerivedEvaluation_hom_app_coordinatesInv l E c.g s.properOpen.val.properDerived
    n N']
  simp only [derivedInverseLevelRealization, Systems.properLevelRealization, Iso.trans_hom,
    Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  refine properRealization_chase h₁ h₂.symm h₃ h₄ h₅ ?_
  rw [← reassoc_of% h₆, Iso.inv_hom_id_app]
  exact Category.comp_id _


/-- The adjunction between the pro-étale open extension in coordinates and sequence pullback
along `c.i`. -/
def Systems.openAdjunction (s : Systems l E c) :
    ((coordinates l E X).functor ⋙ s.properOpen.val.derivedOpen) ⋙
        (coordinates l E c.Z).inverse ⊣ pull l E c.i :=
  let adj := ((coordinates l E X).toAdjunction.comp
    s.properOpen.val.derivedOpenAdjunction).comp (coordinates l E c.Z).symm.toAdjunction
  let e : (coordinates l E c.Z).functor ⋙ s.properOpen.val.openDerived.system.inverse ⋙
      (coordinates l E X).inverse ≅ pull l E c.i :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedInverseBridge l E c.i s.properOpen.val.openDerived) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (coordinates l E X).unitIso.symm ≪≫ Functor.rightUnitor _
  adj.ofNatIsoRight e

/-- The unit of `Systems.openAdjunction` is the coordinate transport of the pro-étale unit. -/
theorem Systems.openAdjunction_unit (s : Systems l E c)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (s.openAdjunction l E c).unit.app ((coordinates l E X).inverse.obj N) ≫
      (derivedInverseCoordinates l E c.i s.properOpen.val.openDerived
        (s.properOpen.val.derivedOpen.obj
          ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N)))).hom =
    (coordinates l E X).inverse.map ((coordinates l E X).counitIso.inv.app N ≫
      s.properOpen.val.derivedOpenAdjunction.unit.app
        ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N))) := by
  simp [Systems.openAdjunction, derivedInverseCoordinates, Equivalence.unit_app_inverse]


/-- The diagram chase for `Systems.openLevelFixed_unit`, in an arbitrary category. -/
private theorem openUnit_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ o₄ o₅ o₆ q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ q₉ : C}
    {η : o₀ ⟶ o₁} {a₁ : o₁ ⟶ o₂} {a₂ : o₂ ⟶ o₃} {a₃ : o₃ ⟶ o₄} {a₄ : o₄ ⟶ o₅} {a₅ : o₅ ⟶ o₆}
    {c : o₀ ⟶ q₁} {ηV : q₁ ⟶ o₂} {l : q₁ ⟶ q₂} {ρ : q₂ ⟶ o₃} {b₃ : q₂ ⟶ q₃} {b₄ : q₃ ⟶ q₄}
    {ρ' : q₄ ⟶ o₅} {p₁ : q₁ ⟶ q₅} {p₂ : q₅ ⟶ q₆} {e : q₆ ⟶ q₄} {w₁ : o₀ ⟶ q₇} {w₂ : q₇ ⟶ q₈}
    {c' : q₈ ⟶ q₆} {r₁ : o₀ ⟶ q₉} {r₂ : q₉ ⟶ q₈}
    (s₁ : η ≫ a₁ = c ≫ ηV) (s₂ : ηV ≫ a₂ = l ≫ ρ) (s₃ : ρ ≫ a₃ ≫ a₄ = b₃ ≫ b₄ ≫ ρ')
    (s₄ : l ≫ b₃ ≫ b₄ = p₁ ≫ p₂ ≫ e) (s₅ : c ≫ p₁ ≫ p₂ = w₁ ≫ w₂ ≫ c')
    (s₆ : r₁ ≫ r₂ = w₁ ≫ w₂) :
    η ≫ a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ = r₁ ≫ r₂ ≫ c' ≫ e ≫ ρ' ≫ a₅ := by
  rw [reassoc_of% s₁, reassoc_of% s₂, reassoc_of% s₃, reassoc_of% s₄, reassoc_of% s₅,
    reassoc_of% s₆]

/-- On fixed pro-étale sheaves, the inverse of `Systems.openLevelFixed` satisfies the unit
equation of the adjunctions `Systems.openAdjunction` and `D(i_!) ⊣ D(i^*)`, through
`derivedInverseLevelFixed`. -/
theorem Systems.openLevelFixed_unit (s : Systems l E c) (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit.app
        ((sfIntrinsicDerivedEquivalence X (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
          ((coefficientSequenceDerivedEvaluation l E X n).obj
            ((coordinates l E X).inverse.obj N))) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
        (s.openLevelFixed l E c n N).inv =
    (sfIntrinsicDerivedEquivalence X (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceDerivedEvaluation l E X n).map
          ((s.openAdjunction l E c).unit.app ((coordinates l E X).inverse.obj N))) ≫
      (derivedInverseLevelFixed l E c.i s.properOpen.val.openDerived n
        (s.properOpen.val.derivedOpen.obj
          ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N)))).hom := by
  let PO := s.properOpen.val
  let OD := PO.openDerived
  let K := (coordinates l E X).inverse.obj N
  let M' := (coordinates l E X).functor.obj K
  let N'' := PO.derivedOpen.obj M'
  let ρX := (integralExceptionalProRealization l E X n).mapDerivedCategory
  let ρZ := (integralExceptionalProRealization l E c.Z n).mapDerivedCategory
  let iD := (ProEtale.upperStar (ModuleCat.{u + 1}
    (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory
  let ηF := (SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
    (ProEtale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit
  let ηL := (PO.levelDerivedOpenAdjunction n).unit
  let ρI := integralExceptionalProLevelInverse l E c.i PO.openImage n (OD.level n)
  let PXe := s.siteX.proEvaluation.evaluation n
  let PZe := s.siteZ.proEvaluation.evaluation n
  let cIX := fun N ↦ integralExceptionalCoordinatesInvFixed l E X s.siteX.proEvaluation N n
  let ci := (coordinates l E X).counitIso.inv.app N
  let ηS := PO.derivedOpenAdjunction.unit.app M'
  have s₁ : ηF.app _ ≫ iD.map ((ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
        (cIX N).hom) = (cIX N).hom ≫ ηF.app (ρX.obj (PXe.obj N)) :=
    (ηF.naturality (cIX N).hom).symm
  have s₂ := integralExceptionalProLevelOpen_unit l E c s.properOpen n (PXe.obj N)
  have s₃ : ρI.hom.app ((PO.levelDerivedOpen n).obj (PXe.obj N)) ≫
      iD.map (ρZ.map ((PO.levelDerivedOpen n).map (PXe.map ci))) ≫
      iD.map (ρZ.map ((PO.openDerivedEvaluation n).inv.app M')) =
      ρX.map ((OD.level n).inverse.map ((PO.levelDerivedOpen n).map (PXe.map ci))) ≫
      ρX.map ((OD.level n).inverse.map ((PO.openDerivedEvaluation n).inv.app M')) ≫
      ρI.hom.app (PZe.obj N'') := by
    have := ρI.hom.naturality ((PO.levelDerivedOpen n).map (PXe.map ci) ≫
      (PO.openDerivedEvaluation n).inv.app M')
    simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at this
    exact this.symm
  have s₄ : ρX.map (ηL.app (PXe.obj N)) ≫
      ρX.map ((OD.level n).inverse.map ((PO.levelDerivedOpen n).map (PXe.map ci))) ≫
      ρX.map ((OD.level n).inverse.map ((PO.openDerivedEvaluation n).inv.app M')) =
      ρX.map (PXe.map ci) ≫ ρX.map (PXe.map ηS) ≫
      ρX.map ((OD.inverseEvaluation n).hom.app N'') := by
    have hη : ηL.app (PXe.obj N) ≫ (OD.level n).inverse.map ((PO.levelDerivedOpen n).map
        (PXe.map ci)) = PXe.map ci ≫ ηL.app (PXe.obj M') := (ηL.naturality _).symm
    have hm := ExceptionalProCompactSupport.openDerivedEvaluation_unit s.properOpen n M'
    have key : ηL.app (PXe.obj N) ≫
        (OD.level n).inverse.map ((PO.levelDerivedOpen n).map (PXe.map ci)) ≫
        (OD.level n).inverse.map ((PO.openDerivedEvaluation n).inv.app M') =
        PXe.map ci ≫ PXe.map ηS ≫ (OD.inverseEvaluation n).hom.app N'' := by
      rw [reassoc_of% hη]
      exact congrArg (PXe.map ci ≫ ·) hm.symm
    have := congrArg ρX.map key
    simp only [Functor.map_comp] at this
    exact this
  have s₅ := integralExceptionalCoordinatesInvFixed_naturality l E X s.siteX.proEvaluation
    (ci ≫ ηS) n
  simp only [Functor.map_comp, Category.assoc] at s₅
  have s₆ := congrArg (fun t ↦ (sfIntrinsicDerivedEquivalence X
    (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
      ((coefficientSequenceDerivedEvaluation l E X n).map t)) (s.openAdjunction_unit l E c N)
  simp only [Functor.map_comp] at s₆
  simp only [Systems.openLevelFixed, derivedInverseLevelFixed, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Functor.map_comp, Category.assoc]
  exact openUnit_chase s₁ s₂ s₃ s₄ s₅.symm s₆


/-- The diagram chase for `Systems.openLevelRealization_unit`, in an arbitrary category. -/
private theorem openRealization_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ o₄ o₅ q₁ q₂ q₃ q₄ q₅ : C}
    {η : o₀ ⟶ o₁} {f₁ : o₁ ⟶ o₂} {f₂ : o₂ ⟶ o₃} {f₃ : o₃ ⟶ o₄} {f₄ : o₄ ⟶ o₅}
    {c : o₀ ⟶ q₁} {η' : q₁ ⟶ o₂} {g : q₁ ⟶ q₂} {q : q₂ ⟶ o₃} {h : q₂ ⟶ q₃} {q' : q₃ ⟶ o₄}
    {k : q₁ ⟶ q₄} {χ : q₄ ⟶ q₃} {e : o₀ ⟶ q₅} {c' : q₅ ⟶ q₄}
    (u₁ : η ≫ f₁ = c ≫ η') (u₂ : η' ≫ f₂ = g ≫ q) (u₃ : q ≫ f₃ = h ≫ q')
    (u₄ : g ≫ h = k ≫ χ) (u₅ : c ≫ k = e ≫ c') :
    η ≫ f₁ ≫ f₂ ≫ f₃ ≫ f₄ = e ≫ c' ≫ χ ≫ q' ≫ f₄ := by
  rw [reassoc_of% u₁, reassoc_of% u₂, reassoc_of% u₃, reassoc_of% u₄, reassoc_of% u₅]

/-- The inverse of `Systems.openLevelRealization` satisfies the unit equation of the adjunctions
`Systems.openAdjunction` and `finiteOpenAdj`, through the evaluation comparison of sequence
pullback. -/
theorem Systems.openLevelRealization_unit (s : Systems l E c) (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (finiteOpenAdj l E c.i n).unit.app ((coefficientSequenceDerivedEvaluation l E X n).obj
        ((coordinates l E X).inverse.obj N)) ≫
      (finiteDerivedPullback l E n c.i).map (s.openLevelRealization l E c n N).inv =
    (coefficientSequenceDerivedEvaluation l E X n).map
        ((s.openAdjunction l E c).unit.app ((coordinates l E X).inverse.obj N)) ≫
      (pullbackTensorDerivedEvaluation l E c.i n).hom.app
        ((coordinates l E c.Z).inverse.obj (s.properOpen.val.derivedOpen.obj
          ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N)))) := by
  let A := Padic.coefficientExtensionRing l E (n + 1)
  let ιX := sfIntrinsicDerivedEquivalence X A
  let ιZ := sfIntrinsicDerivedEquivalence c.Z A
  let fp := finiteDerivedPullback l E n c.i
  let jD := (sfIntrinsicExtensionByZero c.i A).mapDerivedCategory
  let sq := sfIntrinsicDerivedPullbackSquare A c.i
  let oc := sfIntrinsicDerivedOpenComparison l E c n
  let ηfin := (finiteOpenAdj l E c.i n).unit
  let Ev := coefficientSequenceDerivedEvaluation l E X n
  let K := (coordinates l E X).inverse.obj N
  let N'' := s.properOpen.val.derivedOpen.obj ((coordinates l E X).functor.obj K)
  let x := ιX.inverse.obj (Ev.obj K)
  have u₁ : ηfin.app (Ev.obj K) ≫ fp.map (jD.map (ιX.counitIso.inv.app (Ev.obj K))) =
      ιX.counitIso.inv.app (Ev.obj K) ≫ ηfin.app (ιX.functor.obj x) :=
    (ηfin.naturality _).symm
  have u₂ : ηfin.app (ιX.functor.obj x) ≫ fp.map (oc.hom.app x) =
      ιX.functor.map ((SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
          (ULift.{u + 1} A)) c.i)).unit.app x) ≫
      sq.hom.app _ := by
    have hm := unit_mateEquiv (SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
          (ULift.{u + 1} A)) c.i)) (finiteOpenAdj l E c.i n) oc.hom x
    have hmate : mateEquiv (SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
          (ULift.{u + 1} A)) c.i)) (finiteOpenAdj l E c.i n) oc.hom = sq.hom :=
      sfIntrinsicDerivedOpenComparison_mate A c.i
    rw [hmate] at hm
    exact hm.symm
  have u₃ := sq.hom.naturality (s.openLevelFixed l E c n N).inv
  dsimp only [Functor.comp_map] at u₃
  have u₄ := congrArg ιX.functor.map (s.openLevelFixed_unit l E c n N)
  simp only [Functor.map_comp] at u₄
  have u₅ := ιX.counitIso.inv.naturality (Ev.map ((s.openAdjunction l E c).unit.app K))
  dsimp only [Functor.comp_map, Functor.id_map] at u₅
  rw [pullbackTensorDerivedEvaluation_hom_app_coordinatesInv l E c.i s.properOpen.val.openDerived
    n N'']
  simp only [derivedInverseLevelRealization, Systems.openLevelRealization, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  exact openRealization_chase u₁ u₂ u₃.symm u₄ u₅.symm


/-- The inverse of `Systems.openLevelRealization` is the transpose, for the adjunctions
`Systems.openAdjunction` and `finiteOpenAdj`, of the evaluation comparison of sequence pullback. -/
theorem Systems.openLevelRealization_inv (s : Systems l E c) (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (s.openLevelRealization l E c n N).inv =
      (sfIntrinsicExtensionByZero c.i
          (Padic.coefficientExtensionRing l E (n + 1))).mapDerivedCategory.map
        ((coefficientSequenceDerivedEvaluation l E X n).map
          ((s.openAdjunction l E c).unit.app ((coordinates l E X).inverse.obj N))) ≫
      (sfIntrinsicExtensionByZero c.i
          (Padic.coefficientExtensionRing l E (n + 1))).mapDerivedCategory.map
        ((pullbackTensorDerivedEvaluation l E c.i n).hom.app
          ((coordinates l E c.Z).inverse.obj (s.properOpen.val.derivedOpen.obj
            ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N))))) ≫
      (finiteOpenAdj l E c.i n).counit.app ((coefficientSequenceDerivedEvaluation l E c.Z n).obj
        ((coordinates l E c.Z).inverse.obj (s.properOpen.val.derivedOpen.obj
          ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N))))) := by
  have h : (s.openLevelRealization l E c n N).inv = ((finiteOpenAdj l E c.i n).homEquiv _ _).symm
      ((coefficientSequenceDerivedEvaluation l E X n).map
        ((s.openAdjunction l E c).unit.app ((coordinates l E X).inverse.obj N)) ≫
      (pullbackTensorDerivedEvaluation l E c.i n).hom.app
        ((coordinates l E c.Z).inverse.obj (s.properOpen.val.derivedOpen.obj
          ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N))))) := by
    refine (Equiv.eq_symm_apply _).2 ?_
    exact ((finiteOpenAdj l E c.i n).homEquiv_unit _ _ _).trans
      (s.openLevelRealization_unit l E c n N)
  rw [h, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]

/-- The level-`n` evaluation of `openBridge`, followed by the open evaluation of the system
operations, is the pro-étale open identification `Systems.openLevelRealization`. -/
theorem openBridge_levelRealization (s : Systems l E c) (o : Operations l E) (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (coefficientSequenceDerivedEvaluation l E c.Z n).map
        ((openBridge l E c s o).hom.app ((coordinates l E X).inverse.obj N)) ≫
      ((o.openEvaluation c.i).evaluation n).hom.app ((coordinates l E X).inverse.obj N) =
    (s.openLevelRealization l E c n N).hom := by
  let K := (coordinates l E X).inverse.obj N
  let b := ((s.openAdjunction l E c).leftAdjointUniq (o.extension c.i).adj).hom.app K
  let τ := (pullbackTensorDerivedEvaluation l E c.i n).hom
  let ε := (finiteOpenAdj l E c.i n).counit
  let jD := (sfIntrinsicExtensionByZero c.i
    (Padic.coefficientExtensionRing l E (n + 1))).mapDerivedCategory
  have hb : (openBridge l E c s o).hom.app K = b := by
    simp [openBridge, b]
    rfl
  have hev : ((o.openEvaluation c.i).evaluation n).inv.app K =
      jD.map ((coefficientSequenceDerivedEvaluation l E X n).map
        ((o.extension c.i).adj.unit.app K)) ≫
      jD.map (τ.app ((Operations.shriek l E o c.i).obj K)) ≫
      ε.app ((coefficientSequenceDerivedEvaluation l E c.Z n).obj
        ((Operations.shriek l E o c.i).obj K)) := by
    rw [← (o.openEvaluation c.i).transpose n]
    simp [mateEquiv, jD, τ, ε]
  have hτ := τ.naturality b
  dsimp only [Functor.comp_map] at hτ
  have hε := ε.naturality ((coefficientSequenceDerivedEvaluation l E c.Z n).map b)
  dsimp only [Functor.comp_map, Functor.id_map] at hε
  have hu := (s.openAdjunction l E c).unit_leftAdjointUniq_hom_app (o.extension c.i).adj K
  suffices h : (s.openLevelRealization l E c n N).inv ≫
      ((coefficientSequenceDerivedEvaluation l E c.Z n).map ((openBridge l E c s o).hom.app K) ≫
        ((o.openEvaluation c.i).evaluation n).hom.app K) = 𝟙 _ by
    simpa using (Iso.inv_comp_eq _).mp h
  rw [s.openLevelRealization_inv l E c n N, hb]
  have key : jD.map (τ.app _) ≫
      jD.map ((finiteDerivedPullback l E n c.i).map
        ((coefficientSequenceDerivedEvaluation l E c.Z n).map b)) =
      jD.map ((coefficientSequenceDerivedEvaluation l E X n).map
        ((pullbackTensorSequenceDerived l E c.i).map b)) ≫
      jD.map (τ.app ((Open.derived l E (o.extension c.i)).obj K)) := by
    rw [← jD.map_comp, ← hτ, jD.map_comp]
  dsimp only [Functor.comp_obj] at hτ hε hu key ⊢
  simp only [Category.assoc]
  rw [← reassoc_of% hε, reassoc_of% key, ← jD.map_comp_assoc, ← Functor.map_comp, hu,
    ← reassoc_of% hev, Iso.inv_hom_id_app]
  rfl

/-- The level-`n` evaluation of `properBridge`, followed by the direct-image evaluation of the
system operations, is the pro-étale proper identification `Systems.properLevelRealization`. -/
theorem properBridge_levelRealization (s : Systems l E c) (o : Operations l E) (n : ℕ)
    (M : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (coefficientSequenceDerivedEvaluation l E Y n).map
        ((properBridge l E c s o).hom.app ((coordinates l E c.Z).inverse.obj M)) ≫
      ((o.evaluation c.g).evaluation n).hom.app ((coordinates l E c.Z).inverse.obj M) =
    (s.properLevelRealization l E c n M).hom := by
  let K := (coordinates l E c.Z).inverse.obj M
  let τ := (pullbackTensorDerivedEvaluation l E c.g n).hom
  apply ((finiteAdj l E c.g n).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit]
  rw [← cancel_epi (τ.app _)]
  refine Eq.trans ?_ (s.properLevelRealization_counit l E c n M).symm
  have hτ := τ.naturality ((properBridge l E c s o).hom.app K)
  dsimp only [Functor.comp_map] at hτ
  dsimp only [Functor.comp_obj]
  rw [Functor.map_comp, Category.assoc, ← reassoc_of% hτ, (o.evaluation c.g).counit n K,
    ← Functor.map_comp]
  congr 1
  exact (s.properAdjunction l E c).rightAdjointUniq_hom_app_counit (o.direct c.g).adj K

/-- The level-`n` evaluation of `systemLeftBridge`, followed by `supportEvaluation`, is the
pro-étale identification `Systems.supportLevelRealization`. -/
theorem systemLeftBridge_levelRealization (s : Systems l E c) (o : Operations l E) (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (coefficientSequenceDerivedEvaluation l E Y n).map
        ((systemLeftBridge l E c s o).hom.app ((coordinates l E X).inverse.obj N)) ≫
      (supportEvaluation l E o c n).hom.app ((coordinates l E X).inverse.obj N) =
    (s.supportLevelRealization l E c n N).hom := by
  let K := (coordinates l E X).inverse.obj N
  let M := s.properOpen.val.derivedOpen.obj ((coordinates l E X).functor.obj K)
  let ob := (openBridge l E c s o).hom.app K
  let sh := (Operations.shriek l E o c.i).obj K
  let W := (coordinates l E c.Z).inverse.obj M
  let Ev := coefficientSequenceDerivedEvaluation l E Y n
  let D := proEtaleConstantDerivedDirectImage c.g (Padic.coefficientExtensionRing l E (n + 1))
  let dir := s.properOpen.val.properDerived.system.direct
  have hslb : (systemLeftBridge l E c s o).hom.app K =
      (coordinates l E Y).inverse.map (dir.map ((coordinates l E c.Z).counitIso.inv.app M)) ≫
      (coordinates l E Y).inverse.map (dir.map ((coordinates l E c.Z).functor.map ob)) ≫
      (properBridge l E c s o).hom.app sh := by
    simp only [systemLeftBridge, ob, M, K, sh, dir, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Iso.trans_inv, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, NatTrans.comp_app, Functor.leftUnitor_inv_app,
      Functor.isoWhiskerRight_inv, Functor.comp_map, Category.id_comp]
    rfl
  have hse : (supportEvaluation l E o c n).hom.app K =
      ((o.evaluation c.g).evaluation n).hom.app sh ≫
        D.map (((o.openEvaluation c.i).evaluation n).hom.app K) := by
    simp [supportEvaluation, sh, D]
  have hq := (properBridge l E c s o).hom.naturality ob
  dsimp only [Functor.comp_map] at hq
  have hn := ((o.evaluation c.g).evaluation n).hom.naturality ob
  dsimp only [Functor.comp_map] at hn
  have key : Ev.map ((coordinates l E Y).inverse.map (dir.map ((coordinates l E c.Z).functor.map
        ob))) ≫ Ev.map ((properBridge l E c s o).hom.app sh) ≫
        ((o.evaluation c.g).evaluation n).hom.app sh =
      Ev.map ((properBridge l E c s o).hom.app W) ≫
        ((o.evaluation c.g).evaluation n).hom.app W ≫
        D.map ((coefficientSequenceDerivedEvaluation l E c.Z n).map ob) := by
    rw [← Functor.map_comp_assoc, hq, Functor.map_comp_assoc]
    exact congrArg _ hn
  have hp := properBridge_levelRealization l E c s o n M
  have ho := openBridge_levelRealization l E c s o n N
  change Ev.map ((systemLeftBridge l E c s o).hom.app K) ≫
    (supportEvaluation l E o c n).hom.app K = (s.supportLevelRealization l E c n N).hom
  rw [hslb, hse]
  simp only [Systems.supportLevelRealization, Iso.trans_hom, Functor.mapIso_hom]
  rw [← hp, ← ho]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% key]
  rfl

end WeilConjectures.ExceptionalIntegralReconstruction
