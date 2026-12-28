/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstTraceData
public import WeilConjectures.AlgebraicGeometry.RationalP1.RationalP1SectionEvaluation
public import WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondPretraceData
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientReference
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Integral.DiagonalIntegralLinePullIso
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Finite.DiagonalFiniteScalarSquares
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralFlat
import all WeilConjectures.AlgebraicGeometry.Cartesian.CartesianCoefficientTwistsSupplement
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Coefficient.CoefficientProjectionSquare
import WeilConjectures.CategoryTheory.DerivedSingleUnitExact
import WeilConjectures.CategoryTheory.DerivedSingleUnit
import WeilConjectures.CategoryTheory.DerivedCategory.Adjunction
import all WeilConjectures.CategoryTheory.Normalized.NormalizedScalarUnitAdjunction
import all WeilConjectures.AlgebraicGeometry.InternalScalarRegularPullCounit
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.NatIso
import WeilConjectures.SixFunctors.ProEtale.Adic.TwistedLatticeConjugate
import all WeilConjectures.AlgebraicGeometry.ProfinitePointPullback
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs
import all WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import all WeilConjectures.AlgebraicGeometry.ProEtaleInverseImage
import all WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Defs
import all WeilConjectures.AlgebraicGeometry.ProEtaleDerivedCategory
import all Mathlib.AlgebraicGeometry.Sites.Proetale
import all Mathlib.CategoryTheory.Sites.ConstantSheaf
import all Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import all Mathlib.Algebra.Homology.DerivedCategory.Basic
import all WeilConjectures.CategoryTheory.RingedSiteModules
import all WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
import all Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import all Mathlib.CategoryTheory.Sites.Equivalence
import all WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs
import all WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal
import all Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import all Mathlib.Algebra.Category.Grp.FilteredColimits
import all Mathlib.Algebra.Category.ModuleCat.AB
import all Mathlib.Algebra.Category.ModuleCat.Sheaf
import all Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import all Mathlib.Algebra.Homology.ShortComplex.ShortExact
import all Mathlib.CategoryTheory.Sites.Sheafification
import all WeilConjectures.CategoryTheory.Adjunction.LiftsGroupRingObjects
import all Mathlib.CategoryTheory.Monoidal.CommGrp_
import all Mathlib.CategoryTheory.Monoidal.Ring
import all Mathlib.CategoryTheory.Adjunction.Limits
import all WeilConjectures.CategoryTheory.Adjunction.LiftedCommRingBranch
import all WeilConjectures.CategoryTheory.Monoidal.Conjugate
import all WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate
import all WeilConjectures.CategoryTheory.Sites.MonObj
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedPullbackCompatibility
import all WeilConjectures.AlgebraicGeometry.RationalP1.NormalizedScalarChernModel
import WeilConjectures.AlgebraicGeometry.RationalP1.FlatCoefficientExchange
import WeilConjectures.CategoryTheory.Adjunction.ExchangeRightPaste
import all WeilConjectures.CategoryTheory.SmoothPurity.CompactSupportIdentityCalculus
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.SixFunctors.DerivedExchangeExactNormalization
public import WeilConjectures.SixFunctors.Supporting.ModCondensedCachedInstances
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTraceShift
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTracePullSquare
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTraceEndpoint

/-! # Scalar base change for the first projective-line trace
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor
open scoped AlgebraicGeometry.ProEtale.CondensedRing.CachedModInstances CategoryTheory.MonObj
namespace AlgebraicGeometry.ProEtale.RationalP1
open DiagonalCoefficients CondensedRing

attribute [local instance] _root_.instEssentiallySmallProfinite_weilConjectures
attribute [local implicit_reducible] ProEtale.sheafMonoidalCategory
  ProEtale.sheafBraidedCategory ProEtale.sheafSymmetricCategory
  GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.symmetricCategory_sheaf_of_essentiallySmall
  Sheaf.symmetricCategory Sheaf.braidedCategory
  Localization.Monoidal.instSymmetricCategoryLocalizedMonoidal SymmetricCategory.ofCurried
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
attribute [local instance 21000] CondensedRing.monoidal_upperStar
attribute [local instance 20000] AlgebraicGeometry.ProEtale.sheafBraidedCategory
  AlgebraicGeometry.ProEtale.sheafMonoidalCategory

attribute [local instance 20001] trace_sheaf_symmetric

attribute [local irreducible] Functor.leftDerivedFunctor Functor.rightDerivedFunctor
  Functor.mapDerivedCategory CondensedRing.upperStar CondensedRing.lowerStar
  CondensedRing.derivedUpperStarLowerStarAdjunction
  Mod.derivedExtendMapDerivedCategoryAdjunction Mod.monoidalCategory Mod.monoidalClosed
set_option allowUnsafeReducibility true in
attribute [local reducible] moduleObjectDerivedPullback moduleObjectDerivedPushforward
  derivedUpper derivedLower derivedScalars internalScalarExtension Mod.regular
  internalMonoidal internalTensorBundle nativeTensorBundle
attribute [local irreducible] square
attribute [local irreducible] condensedAmbientPullbackComparison

attribute [local instance] trace_pull_shift trace_push_shift trace_scalar_shift

private theorem unit_pull_scalar
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    [∀ S : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a S))]
    (Y : Scheme.{u})
    (cY : Endpoint a (Mod.regular (condensedRingObj Λ Y))
      (Mod.regular (condensedRingObj Λ' Y)) (coefficientMap a Y))
    (cP : Endpoint a (Mod.regular (condensedRingObj Λ (ProjectiveLine Y)))
      (Mod.regular (condensedRingObj Λ' (ProjectiveLine Y)))
      (coefficientMap a (ProjectiveLine Y))) :
    (derivedPullIso a (ProjectiveLine Y ↘ Y)).hom.app (unit Λ Y) ≫
        (moduleObjectDerivedPullback Λ' (ProjectiveLine Y ↘ Y)).map cY.iso.hom ≫
          (scalarUnitPullIso Λ' Y).hom =
      (derivedScalars a (ProjectiveLine Y)).map (scalarUnitPullIso Λ Y).hom ≫ cP.iso.hom := by
  have h := endpoint_pull_square a (ProjectiveLine Y ↘ Y) cY cP
    (nativeUnitPullEndpoint Λ (ProjectiveLine Y ↘ Y))
    (nativeUnitPullEndpoint Λ' (ProjectiveLine Y ↘ Y))
    (map_coefficientMap_comp_condensedPullbackHom a (ProjectiveLine Y ↘ Y))
  rw [unitPullEndpoint_eq, unitPullEndpoint_eq] at h
  coefficient_finish h

private theorem trace_eqToIso_symm
    {C : Type*} [Category C] {X Y : C} (h : X = Y) :
    (eqToIso h).symm = eqToIso h.symm := by
  subst Y
  rfl

private theorem oppositeComparison_eq
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u}) :
    (CondensedRing.leftDerivedUpperStarComp Λ (firstProjection Y)
        (ProjectiveLine Y ↘ Y)).symm ≪≫
      Functor.leftDerivedFunctorNatIso _
        (CondensedRing.upperStarCongr Λ
          (show firstProjection Y ≫ (ProjectiveLine Y ↘ Y) =
              secondProjection Y ≫ (ProjectiveLine Y ↘ Y) from pullback.condition)) ≪≫
      CondensedRing.leftDerivedUpperStarComp Λ (secondProjection Y)
        (ProjectiveLine Y ↘ Y) =
      (condensedAmbientPullbackComparison Λ (square Y)).symm := by
  rw [leftDerivedFunctorNatIso_upperStarCongr]
  unfold condensedAmbientPullbackComparison square
  simp only [Iso.trans_symm, Iso.symm_symm_eq, trace_eqToIso_symm, Iso.trans_assoc]

private theorem firstTraceExchange_eq
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (T : DerivedCategory (Modules Λ (ProjectiveLine Y)))
    (N : DerivedCategory (Modules Λ (diagonalSurface Y)))
    (e : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj T ≅ N) :
    firstTraceExchange Λ Y T N e =
      (derivedExchange Λ (ProjectiveLine Y ↘ Y) (firstProjection Y)
        (secondProjection Y) (ProjectiveLine Y ↘ Y) pullback.condition).app T ≫
        (CondensedRing.lowerStar Λ (firstProjection Y)).rightDerivedFunctor.map e.hom := by
  have hc := congrArg Iso.hom (oppositeComparison_eq Λ Y)
  have hh := congrArg
    (fun t :
      moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
          moduleObjectDerivedPullback Λ (firstProjection Y) ⟶
        moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
          moduleObjectDerivedPullback Λ (secondProjection Y) ↦
      (mateEquiv (CondensedRing.derivedUpperStarLowerStarAdjunction Λ
          (ProjectiveLine Y ↘ Y))
        (CondensedRing.derivedUpperStarLowerStarAdjunction Λ (firstProjection Y))
        (TwoSquare.mk _ _ _ _ t)).app T ≫
        (CondensedRing.lowerStar Λ (firstProjection Y)).rightDerivedFunctor.map e.hom) hc
  unfold firstTraceExchange derivedExchange
  rw [Adjunction.exchangeRight_eq_mateEquiv]
  coefficient_finish hh.symm

private theorem trace_square_transport
    {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
    (F : C ⥤ D) (F' : C' ⥤ D') (T : C ⥤ C') (U : D ⥤ D')
    (α : F ⋙ U ≅ T ⋙ F')
    {K V : C} {K' V' : C'} {J W : D} {J' W' : D'}
    (c : T.obj K ⟶ K') (m : T.obj V ⟶ V') [IsIso m]
    (d : U.obj J ⟶ J') (n : U.obj W ⟶ W')
    (u : F.obj K ⟶ J) (u' : F'.obj K' ⟶ J')
    (β : F.obj V ⟶ W) (β' : F'.obj V' ⟶ W')
    (t : V ⟶ K) (t' : V' ⟶ K') (s : W ⟶ J) (s' : W' ⟶ J')
    (hc : T.map t ≫ c = m ≫ t')
    (hd : U.map s ≫ d = n ≫ s')
    (hu : α.hom.app K ≫ F'.map c ≫ u' = U.map u ≫ d)
    (hβ : α.hom.app V ≫ F'.map m ≫ β' = U.map β ≫ n)
    (h : β ≫ s = F.map t ≫ u) : β' ≫ s' = F'.map t' ≫ u' := by
  apply (cancel_epi (α.hom.app V ≫ F'.map m)).1
  calc
    (α.hom.app V ≫ F'.map m) ≫ (β' ≫ s') =
        U.map β ≫ n ≫ s' := by
      simpa only [Category.assoc] using congrArg (fun z ↦ z ≫ s') hβ
    _ = U.map β ≫ U.map s ≫ d := by rw [← hd]
    _ = U.map (F.map t) ≫ U.map u ≫ d := by
      rw [← U.map_comp_assoc, h, U.map_comp, Category.assoc]
    _ = U.map (F.map t) ≫ α.hom.app K ≫ F'.map c ≫ u' := by rw [← hu]
    _ = α.hom.app V ≫ F'.map (T.map t) ≫ F'.map c ≫ u' := by
      simpa only [Functor.comp_map, Category.assoc] using
        α.hom.naturality_assoc t (F'.map c ≫ u')
    _ = (α.hom.app V ≫ F'.map m) ≫ (F'.map t' ≫ u') := by
      rw [← F'.map_comp_assoc, hc, F'.map_comp]
      simp only [Category.assoc]

private theorem nativeTrace_scalar
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    [∀ S : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a S))]
    {X S : Scheme.{u}} (f : X ⟶ S)
    {M : Modules Λ X} {M' : Modules Λ' X} {m : M.X ⟶ M'.X}
    (cU : Endpoint a (Mod.regular (condensedRingObj Λ S))
      (Mod.regular (condensedRingObj Λ' S)) (coefficientMap a S))
    (cL : Endpoint a M M' m)
    (R : DiagonalRightDerived (CondensedRing.lowerStar Λ f))
    (R' : DiagonalRightDerived (CondensedRing.lowerStar Λ' f))
    (e : R.R = (CondensedRing.lowerStar Λ f).rightDerivedFunctor)
    (e' : R'.R = (CondensedRing.lowerStar Λ' f).rightDerivedFunctor)
    (he : IsCanonicalRightDerived (CondensedRing.lowerStar Λ f) R e)
    (he' : IsCanonicalRightDerived (CondensedRing.lowerStar Λ' f) R' e')
    (t : R.R.obj (((DerivedCategory.singleFunctor (Modules Λ X) 0).obj M) ⟦(2 : ℤ)⟧) ⟶
      unit Λ S)
    (t' : R'.R.obj (((DerivedCategory.singleFunctor (Modules Λ' X) 0).obj M') ⟦(2 : ℤ)⟧) ⟶
      unit Λ' S)
    (s : TraceCompatibility a f cU cL R R' t t') :
    (derivedScalars a S).map ((eqToIso e).inv.app _ ≫ t) ≫ cU.iso.hom =
      (derivedPushHom a f).app _ ≫
        (CondensedRing.lowerStar Λ' f).rightDerivedFunctor.map (cL.shift a) ≫
          (eqToIso e').inv.app _ ≫ t' := by
  apply (cancel_epi ((derivedScalars a S).map ((eqToIso e).hom.app _))).1
  simp only [Functor.map_comp, Category.assoc]
  rw [← (derivedScalars a S).map_comp_assoc]
  simp only [Iso.hom_inv_id_app]
  erw [(derivedScalars a S).map_id, Category.id_comp]
  have hn := normalized_push a f R R' e e' he he' s.square
    (((DerivedCategory.singleFunctor (Modules Λ X) 0).obj M) ⟦(2 : ℤ)⟧)
  rw [reassoc_of% hn]
  rw [← (eqToIso e').hom.naturality_assoc (cL.shift a)]
  simp only [Iso.hom_inv_id_app_assoc]
  exact s.trace

private theorem nativeTrace_pullback
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X S X' S' : Scheme.{u}}
    (f : X ⟶ S) (f' : X' ⟶ S') (hX : X' ⟶ X) (hS : S' ⟶ S)
    (h : f' ≫ hS = hX ≫ f)
    (D : DiagonalRightDerived (CondensedRing.lowerStar Λ f))
    (D' : DiagonalRightDerived (CondensedRing.lowerStar Λ f'))
    (e : D.R = derivedLower Λ f) (e' : D'.R = derivedLower Λ f')
    {L : Modules Λ X} {L' : Modules Λ X'}
    {m : (upperStar Ab.{u + 1} hX).obj L.X ⟶ L'.X}
    (line : PullEndpoint Λ hX L L' m) (c : UnitPullEndpoint Λ hS)
    (t : D.R.obj (((DerivedCategory.singleFunctor (Modules Λ X) 0).obj L) ⟦(2 : ℤ)⟧) ⟶
      unit Λ S)
    (t' : D'.R.obj (((DerivedCategory.singleFunctor (Modules Λ X') 0).obj L') ⟦(2 : ℤ)⟧) ⟶
      unit Λ S')
    (ht : TracePullback Λ f f' hX hS h D D' e e' line c t t') :
    (derivedExchange Λ f f' hX hS h).app _ ≫
      (derivedLower Λ f').map (nativePullEndpointShift line) ≫ (eqToIso e').inv.app _ ≫ t' =
    (derivedUpper Λ hS).map ((eqToIso e).inv.app _ ≫ t) ≫ c.derived := by
  apply (cancel_epi ((derivedUpper Λ hS).map ((eqToIso e).hom.app _))).1
  simp only [Functor.map_comp, Category.assoc]
  rw [← (derivedUpper Λ hS).map_comp_assoc]
  simp only [Iso.hom_inv_id_app]
  erw [(derivedUpper Λ hS).map_id, Category.id_comp]
  rw [(eqToIso e').inv.naturality_assoc (nativePullEndpointShift line)]
  simpa only [modelExchange, nativePullEndpointShift, Category.assoc] using ht.2.symm

attribute [local irreducible] linePullIso adicComparison lineComparison shiftedLineComparison

set_option allowUnsafeReducibility true in
attribute [local irreducible] coefficient

private def oppositeSquare (Y : Scheme.{u}) :
    ChosenCartesianSquare (secondProjection Y) (firstProjection Y)
      (ProjectiveLine Y ↘ Y) (ProjectiveLine Y ↘ Y) where
  w := pullback.condition.symm
  isoPullback := pullbackSymmetry _ _
  hom_fst := pullbackSymmetry_hom_comp_fst _ _
  hom_snd := pullbackSymmetry_hom_comp_snd _ _

private theorem oppositeExchange_eq
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u}) :
    derivedExchange Λ (ProjectiveLine Y ↘ Y) (firstProjection Y)
        (secondProjection Y) (ProjectiveLine Y ↘ Y) pullback.condition =
      condensedAmbientExchange Λ (oppositeSquare Y) := by
  have hc :
      (CondensedRing.leftDerivedUpperStarComp Λ (firstProjection Y)
          (ProjectiveLine Y ↘ Y)).symm ≪≫
        Functor.leftDerivedFunctorNatIso _
          (CondensedRing.upperStarCongr Λ
            (show firstProjection Y ≫ (ProjectiveLine Y ↘ Y) =
                secondProjection Y ≫ (ProjectiveLine Y ↘ Y) from pullback.condition)) ≪≫
        CondensedRing.leftDerivedUpperStarComp Λ (secondProjection Y)
          (ProjectiveLine Y ↘ Y) =
        condensedAmbientPullbackComparison Λ (oppositeSquare Y) := by
    rw [leftDerivedFunctorNatIso_upperStarCongr]
    unfold condensedAmbientPullbackComparison oppositeSquare
    rfl
  have hh := congrArg
    (fun t :
      moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
          moduleObjectDerivedPullback Λ (firstProjection Y) ⟶
        moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
          moduleObjectDerivedPullback Λ (secondProjection Y) ↦
      (mateEquiv (CondensedRing.derivedUpperStarLowerStarAdjunction Λ
          (ProjectiveLine Y ↘ Y))
        (CondensedRing.derivedUpperStarLowerStarAdjunction Λ (firstProjection Y))
        (TwoSquare.mk _ _ _ _ t))) (congrArg Iso.hom hc)
  unfold derivedExchange condensedAmbientExchange
  rw [Adjunction.exchangeRight_eq_mateEquiv]
  coefficient_finish hh

private def NativeTraceSquare
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (L : ∀ X : Scheme.{u}, Modules Λ X) (d : Diagram Λ Y L)
    (e : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
        (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
          (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ⟶
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) : Prop :=
  (condensedAmbientExchange Λ (oppositeSquare Y)).app _ ≫
      (moduleObjectDerivedPushforward Λ (firstProjection Y)).map e ≫
        (eqToIso d.p₁_canonical).inv.app _ ≫ d.trace₁ =
    (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map
      ((eqToIso d.q_canonical).inv.app _ ≫ d.traceq) ≫ (scalarUnitPullIso Λ Y).hom

attribute [local irreducible] derivedPullIso derivedPushHom

-- Paste normalized squares while keeping the coefficient category instances folded.
private theorem nativeTraceSquare_scalar
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    [∀ S : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a S))]
    (Y : Scheme.{u})
    (L : ∀ X : Scheme.{u}, Modules Λ X) (L' : ∀ X : Scheme.{u}, Modules Λ' X)
    (m : ∀ X : Scheme.{u}, (L X).X ⟶ (L' X).X)
    (d : Diagram Λ Y L) (d' : Diagram Λ' Y L')
    (s : ScalarCompatibility a Y L L' m d d')
    {r : (upperStar Ab.{u + 1} (secondProjection Y)).obj
      (L (ProjectiveLine Y)).X ⟶ (L (diagonalSurface Y)).X}
    {r' : (upperStar Ab.{u + 1} (secondProjection Y)).obj
      (L' (ProjectiveLine Y)).X ⟶ (L' (diagonalSurface Y)).X}
    (e : PullEndpoint Λ (secondProjection Y) (L (ProjectiveLine Y))
      (L (diagonalSurface Y)) r)
    (e' : PullEndpoint Λ' (secondProjection Y) (L' (ProjectiveLine Y))
      (L' (diagonalSurface Y)) r')
    (hr : (upperStar Ab.{u + 1} (secondProjection Y)).map (m (ProjectiveLine Y)) ≫ r' =
      r ≫ m (diagonalSurface Y))
    (h : NativeTraceSquare Λ Y L d (nativePullEndpointShift e)) :
    NativeTraceSquare Λ' Y L' d' (nativePullEndpointShift e') := by
  let V := ((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
    (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧
  let b := (derivedPushHom a (ProjectiveLine Y ↘ Y)).app V ≫
    (moduleObjectDerivedPushforward Λ' (ProjectiveLine Y ↘ Y)).map (s.lineP.shift a)
  have hb : IsIso b := by
    have hp := normalized_push a (ProjectiveLine Y ↘ Y) d.Rq d'.Rq
      d.q_canonical d'.q_canonical d.q_unit d'.q_unit s.q.square V
    have : IsIso ((s.q.square.mate a).app V) := s.q.comparison_iso
    have : IsIso ((derivedPushHom a (ProjectiveLine Y ↘ Y)).app V) := by
      apply IsIso.of_isIso_fac_left hp
    dsimp only [b]
    unfold Endpoint.shift
    infer_instance
  have hq := nativeTrace_scalar a (ProjectiveLine Y ↘ Y)
    (s.units Y) s.lineP d.Rq d'.Rq d.q_canonical d'.q_canonical
    d.q_unit d'.q_unit d.traceq d'.traceq s.q
  have hp := nativeTrace_scalar a (firstProjection Y)
    (s.units (ProjectiveLine Y)) s.lineW d.R₁ d'.R₁ d.p₁_canonical d'.p₁_canonical
    d.p₁_unit d'.p₁_unit d.trace₁ d'.trace₁ s.p₁
  have hu := unit_pull_scalar a Y (s.units Y)
    (s.units (ProjectiveLine Y))
  have he := endpoint_pull_square_shift a (secondProjection Y) s.lineP s.lineW e e' hr
  have hx := coefficient_exchange_line
    (condensedAmbientExchange Λ (oppositeSquare Y))
    (condensedAmbientExchange Λ' (oppositeSquare Y))
    (derivedPullIso a (ProjectiveLine Y ↘ Y))
    (derivedPullIso a (secondProjection Y)).hom
    (derivedPushHom a (ProjectiveLine Y ↘ Y)) (derivedPushHom a (firstProjection Y))
    (s.lineP.shift a) (nativePullEndpointShift e) (nativePullEndpointShift e') (s.lineW.shift a)
    (flat_coefficient_exchange a (oppositeSquare Y) V) he
  have hh := trace_square_transport
    (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y))
    (moduleObjectDerivedPullback Λ' (ProjectiveLine Y ↘ Y))
    (derivedScalars a Y) (derivedScalars a (ProjectiveLine Y))
    (derivedPullIso a (ProjectiveLine Y ↘ Y))
    (s.units Y).iso.hom b (s.units (ProjectiveLine Y)).iso.hom
    ((derivedPushHom a (firstProjection Y)).app _ ≫
      (moduleObjectDerivedPushforward Λ' (firstProjection Y)).map (s.lineW.shift a))
    (scalarUnitPullIso Λ Y).hom (scalarUnitPullIso Λ' Y).hom
    _ _ _ _ _ _
    (by simpa only [b, Category.assoc] using hq)
    (by simpa only [Category.assoc] using hp) hu hx
    (by
      have h₀ := h
      dsimp only [NativeTraceSquare] at h₀
      simp only [Category.assoc] at h₀ ⊢
      coefficient_finish h₀)
  unfold NativeTraceSquare
  simp only [Category.assoc] at hh ⊢
  coefficient_finish hh

-- Compose equalities of the two boundaries without dependent rewriting of the square.
private theorem nativeTraceSquare_of_pullback
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (L : ∀ X : Scheme.{u}, Modules Λ X) (d : Diagram Λ Y L)
    {r : (upperStar Ab.{u + 1} (secondProjection Y)).obj
      (L (ProjectiveLine Y)).X ⟶ (L (diagonalSurface Y)).X}
    (e : PullEndpoint Λ (secondProjection Y) (L (ProjectiveLine Y))
      (L (diagonalSurface Y)) r)
    (h : TracePullback Λ (ProjectiveLine Y ↘ Y) (firstProjection Y)
      (secondProjection Y) (ProjectiveLine Y ↘ Y) pullback.condition
      d.Rq d.R₁ d.q_canonical d.p₁_canonical e
      (nativeUnitPullEndpoint Λ (ProjectiveLine Y ↘ Y)) d.traceq d.trace₁) :
    NativeTraceSquare Λ Y L d (nativePullEndpointShift e) := by
  have hh := nativeTrace_pullback Λ (ProjectiveLine Y ↘ Y) (firstProjection Y)
    (secondProjection Y) (ProjectiveLine Y ↘ Y) pullback.condition
    d.Rq d.R₁ d.q_canonical d.p₁_canonical e
    (nativeUnitPullEndpoint Λ (ProjectiveLine Y ↘ Y)) d.traceq d.trace₁ h
  have hu := unitPullEndpoint_eq Λ Y
    (nativeUnitPullEndpoint Λ (ProjectiveLine Y ↘ Y))
  unfold NativeTraceSquare
  rw [← oppositeExchange_eq]
  have h' := hh.trans (congrArg
    (fun t ↦ (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map
      ((eqToIso d.q_canonical).inv.app _ ≫ d.traceq) ≫ t) hu)
  coefficient_finish h'

private theorem nativeTraceSquare_to_first
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (L : ∀ X : Scheme.{u}, Modules Λ X) (d : Diagram Λ Y L)
    (e : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
        (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
          (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (h : NativeTraceSquare Λ Y L d e.hom) :
    firstTraceExchange Λ Y _ _ e ≫
      firstNativeFunctional Λ Y L d _ d.trace₁ ≫
        (singleUnitIso Λ (ProjectiveLine Y)).hom =
      (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map
        (trace Λ Y L d ≫ (singleUnitIso Λ Y).hom) ≫
          (secondTraceUnitIso Λ Y).hom := by
  have ht' := congrArg
    (fun z ↦ z ≫ (singleUnitIso Λ (ProjectiveLine Y)).hom) h
  rw [firstTraceExchange_eq, oppositeExchange_eq]
  simp only [firstNativeFunctional, trace, scalarUnitPullIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, id_eq] at ht' ⊢
  coefficient_finish ht'

-- Assemble the integral, rational, and closure squares in their fixed coefficient types.
private theorem native_scalar_trace
    (l : ℕ) [Fact l.Prime] (c : Option (PadicAlgCl.FiniteIntermediateField l))
    (Y : Scheme.{u})
    [∀ x : Y, Invertible (l : Y.residueField x)]
    [∀ x : ProjectiveLine Y, Invertible (l : (ProjectiveLine Y).residueField x)]
    [∀ x : diagonalSurface Y, Invertible (l : (diagonalSurface Y).residueField x)]
    [IsNoetherian Y] [IsNoetherian (ProjectiveLine Y)] [IsNoetherian (diagonalSurface Y)]
    [DiagonalTraceLocalizations l Y]
    [DiagonalTraceLocalizations l (ProjectiveLine Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    (δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y)
    (family : Family l Y) (reference : Reference l Y δ family)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hP : IsUnit (l : Γ(ProjectiveLine Y, ⊤))) :
    NativeTraceSquare (coefficient l c).X Y (line l c) (diagram l c Y family)
      (shiftedLineComparison l c (secondProjection Y)).hom := by
  obtain ⟨line₀⟩ := zlPullEndpoint_nonempty l (secondProjection Y)
  let c₀ : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l])
      (ProjectiveLine Y ↘ Y) :=
    nativeUnitPullEndpoint _ _
  have hz := tracePullback_of_realized l
    (ProjectiveLine Y ↘ Y) (firstProjection Y) (secondProjection Y)
    (ProjectiveLine Y ↘ Y)
    (by simpa only [firstProjection, secondProjection] using
      (IsPullback.of_hasPullback (ProjectiveLine Y ↘ Y) (ProjectiveLine Y ↘ Y)).flip)
    hY hP reference.eP reference.eY reference.eW reference.eP reference.tq reference.t₁
    family.zl.Rq family.zl.R₁ family.zl.q_canonical family.zl.p₁_canonical
    family.zl.q_unit family.zl.p₁_unit reference.q_square reference.p₁_square line₀ c₀
    _ _ reference.q_trace reference.p₁_trace
  have hzl := nativeTraceSquare_of_pullback _ Y (zlLine l) family.zl line₀ hz
  have hi (E : PadicAlgCl.FiniteIntermediateField l) :
      NativeTraceSquare (Profinite.padicIntegersRingObj.{u} l E.val) Y
        (fun X ↦ spIntegralTwist X l E) (family.integral E)
        (nativePullEndpointShift (integralPullEndpoint l E (secondProjection Y))) := by
    have : ∀ S : Scheme.{u}, PreservesFiniteLimits
        (Mod.extendScalars (coefficientMap (integralMap l E) S)) :=
      (integralScalarComparison_isIso l E (ProjectiveLine Y ↘ Y)).choose
    apply nativeTraceSquare_scalar (integralMap l E) Y _ _ _ _ _
      (family.toIntegral E) line₀ (integralPullEndpoint l E (secondProjection Y)) _ hzl
    exact (adicComparison l (secondProjection Y)).integral_inclusion
      (bottomField l) E (by
        change (⊥ : IntermediateField ℚ_[l] (PadicAlgCl l)) ≤ E.val
        exact bot_le)
  have hr (E : PadicAlgCl.FiniteIntermediateField l) :
      NativeTraceSquare (Profinite.continuousMapRingObj.{u} E.val) Y
        (fun X ↦ spRationalTwist X l E) (family.rational E)
        (nativePullEndpointShift (nativeRationalEndpoint l E (secondProjection Y))) := by
    have : ∀ S : Scheme.{u}, PreservesFiniteLimits
        (Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj l E) S)) :=
      fun S ↦ preservesFiniteLimits_extendScalars_padicIntegersToPadicSubfield l E S
    exact nativeTraceSquare_scalar (padicIntegersRingObjToContinuousMapRingObj l E) Y
      _ _ _ _ _ (family.toRational E) (integralPullEndpoint l E (secondProjection Y))
      (nativeRationalEndpoint l E (secondProjection Y))
      (rational_root_scalar_square l E (secondProjection Y)) (hi E)
  have hc : NativeTraceSquare (Profinite.padicAlgClRingObj.{u} l) Y
      (fun X ↦ spQbarTwist X l) family.closure
      (nativePullEndpointShift (nativeClosureEndpoint l (secondProjection Y))) := by
    have : ∀ S : Scheme.{u}, PreservesFiniteLimits
        (Mod.extendScalars
          (coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl l (bottomField l)) S)) :=
      fun S ↦ CondensedRing.preservesFiniteLimits_extendScalars_padicSubfieldRingObjToPadicAlgCl
        l S (bottomField l)
    exact nativeTraceSquare_scalar (Profinite.padicSubfieldRingObjToPadicAlgCl l
      (bottomField l)) Y _ _ _ _ _ (family.toClosure (bottomField l))
      (nativeRationalEndpoint l (bottomField l) (secondProjection Y))
      (nativeClosureEndpoint l (secondProjection Y))
      ((adicComparison l (secondProjection Y)).qbar_coprojection (bottomField l))
      (hr (bottomField l))
  have ht : NativeTraceSquare (coefficient l c).X Y (line l c) (diagram l c Y family)
      (shiftedLineComparison l c (secondProjection Y)).hom := by
    cases c with
    | some E =>
      have h := hr E
      have hs := rationalPullEndpoint_shift l E (secondProjection Y)
      unfold nativeRationalEndpoint at h
      unfold coefficient line at hs
      unfold coefficient line diagram
      rw [← hs]
      exact h
    | none =>
      have hs := closurePullEndpoint_shift l (secondProjection Y)
      unfold nativeClosureEndpoint at hc
      unfold coefficient line at hs
      unfold coefficient line diagram
      rw [← hs]
      exact hc
  exact ht

-- Assemble the completed square and the three concrete scalar transports.
/-- Base change of the normalized q trace to the first projection. -/
theorem first_scalar_trace
    (l : ℕ) [Fact l.Prime] (c : Option (PadicAlgCl.FiniteIntermediateField l))
    (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hpl : p ≠ l)
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    [IsSeparated (Y ↘ Spec (.of k))]
    [IsNoetherian Y] [IsNoetherian (ProjectiveLine Y)] [IsNoetherian (diagonalSurface Y)]
    [DiagonalTraceLocalizations l Y]
    [DiagonalTraceLocalizations l (ProjectiveLine Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    (δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y)
    (family : Family l Y) (reference : Reference l Y δ family) :
    firstTraceExchange (coefficient l c).X Y
        (((DerivedCategory.singleFunctor (Modules (coefficient l c).X (ProjectiveLine Y))
          0).obj (line l c (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)
        (((DerivedCategory.singleFunctor (Modules (coefficient l c).X (diagonalSurface Y))
          0).obj (line l c (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
        (secondLineComparison l c k p hpl Y) ≫
      firstNativeFunctional (coefficient l c).X Y (line l c) (diagram l c Y family)
        (((DerivedCategory.singleFunctor (Modules (coefficient l c).X (diagonalSurface Y))
          0).obj (line l c (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
        (diagram l c Y family).trace₁ ≫
      (singleUnitIso (coefficient l c).X (ProjectiveLine Y)).hom =
    (moduleObjectDerivedPullback (coefficient l c).X (ProjectiveLine Y ↘ Y)).map
      (trace (coefficient l c).X Y (line l c) (diagram l c Y family) ≫
        (singleUnitIso (coefficient l c).X Y).hom) ≫
      (secondTraceUnitIso (coefficient l c).X Y).hom := by
  let : ∀ x : Y, Invertible (l : Y.residueField x) :=
    fun x ↦ (residueIsUnit l k p hpl _ (Y ↘ Spec (.of k)) x).invertible
  let : ∀ x : ProjectiveLine Y, Invertible (l : (ProjectiveLine Y).residueField x) :=
    fun x ↦ (residueIsUnit l k p hpl _
      ((ProjectiveLine Y ↘ Y) ≫ (Y ↘ Spec (.of k))) x).invertible
  let : ∀ x : diagonalSurface Y, Invertible (l : (diagonalSurface Y).residueField x) :=
    fun x ↦ (residueIsUnit l k p hpl _
      (secondProjection Y ≫ (ProjectiveLine Y ↘ Y) ≫ (Y ↘ Spec (.of k))) x).invertible
  have hY : IsUnit (l : Γ(Y, ⊤)) := by
    have hl : IsUnit (l : k) :=
      (CharP.isUnit_natCast_iff (Fact.out : p.Prime)).2
        (fun h ↦ hpl ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
          (Fact.out : l.Prime)).1 h))
    simpa only [map_natCast] using
      hl.map ((Y ↘ Spec (.of k)).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have hP : IsUnit (l : Γ(ProjectiveLine Y, ⊤)) := by
    simpa only [map_natCast] using hY.map (ProjectiveLine Y ↘ Y).appTop.hom
  apply nativeTraceSquare_to_first _ Y _ _ (secondLineComparison l c k p hpl Y)
  unfold secondLineComparison
  exact native_scalar_trace l c Y δ family reference hY hP

end AlgebraicGeometry.ProEtale.RationalP1
