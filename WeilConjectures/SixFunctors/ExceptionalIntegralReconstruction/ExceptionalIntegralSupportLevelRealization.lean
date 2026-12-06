/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSystemLeftBridge
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProSupportRealization
public import WeilConjectures.AlgebraicGeometry.Sf.SfOpenExceptionalBaseChange

/-!
# Finite evaluation of the proper/open system word through pro-étale realizations

For systems `s` over a compactification `c = (X ⟶[i] Z ⟶[g] Y)`, the level-`n` evaluation of the
proper/open system word `s.left` is identified with the intrinsic compact-support candidate
`Rg_* i_!` of the evaluated system, using only the pro-étale construction `s.properOpen`: the
coordinate/evaluation comparisons `integralExceptionalCoordinatesInvFixed`, the finite
evaluations of `s.properOpen`, the level realizations `integralExceptionalProLevelOpen` and
`integralExceptionalProLevelProper`, and the intrinsic comparisons.

For any system operations, the level-`n` evaluation of `systemLeftBridge` is this
identification as soon as the level-`n` evaluations of `openBridge` and `properBridge`, followed
by the evaluations of the system operations, are the corresponding open and proper
identifications (`openBridge_levelRealization`, `properBridge_levelRealization`).

## Main definitions

* `Systems.openLevelFixed`, `Systems.openLevelRealization`: the level-`n` evaluation of the open
  word `coordinates ⋙ j_! ⋙ coordinates⁻¹` is the extension by zero, on fixed and on intrinsic
  pro-étale sheaves.
* `Systems.properLevelFixed`, `Systems.properLevelRealization`: the level-`n` evaluation of the
  proper word `coordinates ⋙ Rg_* ⋙ coordinates⁻¹` is the derived direct image, on fixed and on
  intrinsic pro-étale sheaves.
* `Systems.supportLevelRealization`: the level-`n` evaluation of `s.left` is the intrinsic
  compact-support candidate.

## Main statements

* `systemLeftBridge_levelRealization`: the level-`n` evaluation of `systemLeftBridge`, followed by
  `supportEvaluation`, is `Systems.supportLevelRealization`.

## Implementation details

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

/-- The level-`n` evaluation of `openBridge`, followed by the open evaluation of the system
operations, is the pro-étale open identification `Systems.openLevelRealization`. -/
theorem openBridge_levelRealization (s : Systems l E c) (o : Operations l E) (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (coefficientSequenceDerivedEvaluation l E c.Z n).map
        ((openBridge l E c s o).hom.app ((coordinates l E X).inverse.obj N)) ≫
      ((o.openEvaluation c.i).evaluation n).hom.app ((coordinates l E X).inverse.obj N) =
    (s.openLevelRealization l E c n N).hom := by
  sorry

/-- The level-`n` evaluation of `properBridge`, followed by the direct-image evaluation of the
system operations, is the pro-étale proper identification `Systems.properLevelRealization`. -/
theorem properBridge_levelRealization (s : Systems l E c) (o : Operations l E) (n : ℕ)
    (M : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (coefficientSequenceDerivedEvaluation l E Y n).map
        ((properBridge l E c s o).hom.app ((coordinates l E c.Z).inverse.obj M)) ≫
      ((o.evaluation c.g).evaluation n).hom.app ((coordinates l E c.Z).inverse.obj M) =
    (s.properLevelRealization l E c n M).hom := by
  sorry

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
