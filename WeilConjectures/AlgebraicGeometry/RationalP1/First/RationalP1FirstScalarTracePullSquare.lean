/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalP1.FlatCoefficientExchange
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientExchange
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientPullbackEndpoints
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
import WeilConjectures.CategoryTheory.Adjunction.ExchangeRightPaste
import WeilConjectures.Tactic.ExactByKernel
import all WeilConjectures.CategoryTheory.SmoothPurity.CompactSupportIdentityCalculus
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.SixFunctors.DerivedExchangeExactNormalization
public import WeilConjectures.SixFunctors.Supporting.ModCondensedCachedInstances
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTraceShift

/-! # Pulling back endpoint squares along a scalar extension

The derived pullback of a normalized endpoint square along a morphism of schemes, before and
after the shift by `2`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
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

-- Compare the full derived-unit normalization before cancelling the single comparison.
private theorem endpoint_hom
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    [∀ S : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a S))]
    {X : Scheme.{u}} {M : Modules Λ X} {N : Modules Λ' X} {m : M.X ⟶ N.X}
    (e : Endpoint a M N m) :
    e.iso.hom =
      (Mod.extendScalars (coefficientMap a X)).singleFunctorCompLeftDerivedFunctorIso.hom.app M ≫
        (DerivedCategory.singleFunctor (Modules Λ' X) 0).map
          (((Mod.extendRestrictAdjunction (coefficientMap a X)).homEquiv M N).symm
            e.semilinear.hom) := by
  let b := Mod.extendRestrictAdjunction (coefficientMap a X)
  let v := (b.homEquiv M N).symm e.semilinear.hom
  let t :=
    (Mod.extendScalars (coefficientMap a X)).singleFunctorCompLeftDerivedFunctorIso.hom.app M ≫
      (DerivedCategory.singleFunctor (Modules Λ' X) 0).map v
  apply ((Mod.derivedExtendMapDerivedCategoryAdjunction
    (coefficientMap a X)).homEquiv _ _).injective
  have hn : (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap a X)).homEquiv _ _ e.iso.hom =
      (DerivedCategory.singleFunctor (Modules Λ X) 0).map e.semilinear.hom ≫
        ((Mod.comap (coefficientMap a X)).mapDerivedCategorySingleFunctor 0).inv.app N := by
    have hh := e.normalization
    coefficient_finish hh
  have hv : (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap a X)).homEquiv _ _ t ≫
        ((Mod.comap (coefficientMap a X)).mapDerivedCategorySingleFunctor 0).hom.app N =
      (DerivedCategory.singleFunctor (Modules Λ X) 0).map e.semilinear.hom := by
    have h := Adjunction.derivedSingleUnit_comp_comparison b M N v
    dsimp only [v] at h
    rw [Equiv.apply_symm_apply] at h
    have ht : (Mod.derivedExtendMapDerivedCategoryAdjunction
        (coefficientMap a X)).homEquiv _ _ t ≫
          ((Mod.comap (coefficientMap a X)).mapDerivedCategorySingleFunctor 0).hom.app N =
        Adjunction.derivedSingleUnit b M N v ≫
          (Mod.comap (coefficientMap a X)).singleFunctorCompRightDerivedFunctorIso.hom.app N := by
      simp only [Mod.derivedExtendMapDerivedCategoryAdjunction,
        Adjunction.homEquiv_ofNatIsoRight_apply, Category.assoc,
        Functor.singleFunctorCompRightDerivedFunctorIso,
        Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.whiskerLeft_app]
      simp only [Adjunction.derivedSingleUnit_eq, Mod.derivedExtendRestrictAdjunction,
        Mod.rightDerivedComapIsoMapDerivedCategory, Adjunction.homEquiv_unit, b, t,
        Category.assoc]
    exact ht.trans h
  let c := ((Mod.comap (coefficientMap a X)).mapDerivedCategorySingleFunctor 0).app N
  exact hn.trans ((c.eq_comp_inv).2 hv).symm

-- Keep both composite adjunctions fixed while identifying the normalized conjugate.
private theorem derivedPull_eq_path
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    [∀ S : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a S))]
    {X S : Scheme.{u}} (f : X ⟶ S) :
    derivedPullIso a f =
      ((CondensedRing.upperStar Λ f).leftDerivedFunctorCompIso
        (Mod.extendScalars (coefficientMap a X))).symm ≪≫
      Functor.leftDerivedFunctorNatIso _ (CondensedRing.pullIso a f) ≪≫
      (Mod.extendScalars (coefficientMap a S)).leftDerivedFunctorCompIso
        (CondensedRing.upperStar Λ' f) := by
  have h := path_conjugate a f
  have he : coefficientScalarPathIso a f = (derivedPullIso a f).symm := by
    apply Iso.ext
    apply (conjugateEquiv
      ((CondensedRing.derivedUpperStarLowerStarAdjunction Λ f).comp
        (Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a X)))
      ((Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a S)).comp
        (CondensedRing.derivedUpperStarLowerStarAdjunction Λ' f))).injective
    exact h.trans ((conjugateEquiv _ _).apply_symm_apply _).symm
  have hh := congrArg Iso.symm he
  have hl : derivedPullIso a f = (coefficientScalarPathIso a f).symm :=
    (Iso.symm_symm_eq (derivedPullIso a f)).symm.trans hh.symm
  refine Eq.trans hl ?_
  simp only [coefficientScalarPathIso, Functor.leftDerivedFunctorCompNatIso,
    Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  have hi := Functor.leftDerivedFunctorNatIso_symm
    (CondensedRing.upperStar Λ f ⋙ Mod.extendScalars (coefficientMap a X))
    (CondensedRing.pullIso a f)
  have hsym := congrArg
    (fun z ↦ ((CondensedRing.upperStar Λ f).leftDerivedFunctorCompIso
        (Mod.extendScalars (coefficientMap a X))).symm ≪≫ z.symm ≪≫
      (Mod.extendScalars (coefficientMap a S)).leftDerivedFunctorCompIso
        (CondensedRing.upperStar Λ' f)) hi
  simp only [Iso.symm_symm_eq] at hsym
  coefficient_finish hsym

section OrdinaryEndpointSquare

set_option allowUnsafeReducibility true in
attribute [local reducible] CondensedRing.lowerStar Mod.comap

-- Transpose the module square twice without expanding sheafification data.
private theorem ordinary_endpoint_square
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a] {X S : Scheme.{u}} (f : X ⟶ S)
    {M : Modules Λ S} {N : Modules Λ X} {M' : Modules Λ' S} {N' : Modules Λ' X}
    {mS : M.X ⟶ M'.X} {mX : N.X ⟶ N'.X}
    {r : (upperStar Ab.{u + 1} f).obj M.X ⟶ N.X}
    {r' : (upperStar Ab.{u + 1} f).obj M'.X ⟶ N'.X}
    (cS : Semilinear a M M' mS) (cX : Semilinear a N N' mX)
    (e : PullEndpoint Λ f M N r) (e' : PullEndpoint Λ' f M' N' r')
    (hr : (upperStar Ab.{u + 1} f).map mS ≫ r' = r ≫ mX) :
    (CondensedRing.pullIso a f).hom.app M ≫
        (CondensedRing.upperStar Λ' f).map
          (((Mod.extendRestrictAdjunction (coefficientMap a S)).homEquiv M M').symm cS.hom) ≫
        e'.iso.hom =
      (Mod.extendScalars (coefficientMap a X)).map e.iso.hom ≫
        (((Mod.extendRestrictAdjunction (coefficientMap a X)).homEquiv N N').symm cX.hom) := by
  apply (cancel_epi ((CondensedRing.pullIso a f).inv.app M)).1
  simp only [Iso.inv_hom_id_app_assoc]
  apply (((Mod.extendRestrictAdjunction (coefficientMap a S)).comp
    (CondensedRing.upperStarLowerStarAdjunction Λ' f)).homEquiv _ _).injective
  rw [Adjunction.comp_homEquiv]
  dsimp only
  erw [Equiv.trans_apply, Equiv.trans_apply]
  -- Reassociate the two transpositions into the order of the composite adjunction.
  erw [Adjunction.homEquiv_naturality_left]
  unfold CondensedRing.pullIso
  suffices hs : (Mod.extendRestrictAdjunction (coefficientMap a S)).homEquiv M _
        (((Mod.extendRestrictAdjunction (coefficientMap a S)).homEquiv M M').symm cS.hom ≫
          (CondensedRing.upperStarLowerStarAdjunction Λ' f).homEquiv M' N' e'.iso.hom) =
      (CondensedRing.upperStarLowerStarAdjunction Λ f).homEquiv _ _
          ((Mod.extendRestrictAdjunction (coefficientMap a X)).homEquiv _ _
            ((Mod.extendScalars (coefficientMap a X)).map e.iso.hom ≫
              ((Mod.extendRestrictAdjunction (coefficientMap a X)).homEquiv N N').symm cX.hom)) ≫
        (CondensedRing.comapLowerStarIso a f).inv.app N' by
    exact_by_kernel hs.trans (Adjunction.homEquiv_homEquiv_pullIsoOfComapIso_inv
      (Mod.extendRestrictAdjunction (coefficientMap a X))
      (Mod.extendRestrictAdjunction (coefficientMap a S))
      (CondensedRing.upperStarLowerStarAdjunction Λ f)
      (CondensedRing.upperStarLowerStarAdjunction Λ' f) (CondensedRing.comapLowerStarIso a f) M
      ((Mod.extendScalars (coefficientMap a X)).map e.iso.hom ≫
        ((Mod.extendRestrictAdjunction (coefficientMap a X)).homEquiv N N').symm cX.hom)).symm
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right]
  have hi : ((CondensedRing.comapLowerStarIso a f).inv.app N').hom = 𝟙 _ := by
    have hh := congrArg Mod.Hom.hom
      ((CondensedRing.comapLowerStarIso a f).hom_inv_id_app N')
    simp only [Mod.comp_hom', Mod.id_hom', CondensedRing.comapLowerStarIso,
      Mod.comapMapModComapIso_hom_app_hom] at hh
    erw [Category.id_comp] at hh
    exact hh
  apply Mod.hom_ext
  simp only [Mod.comp_hom', CondensedRing.lowerStar_map_hom, hi, e.normalization,
    e'.normalization, cS.underlying, cX.underlying]
  have hh := congrArg ((upperStarLowerStarAdjunction Ab.{u + 1} f).homEquiv _ _) hr
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at hh
  exact hh

end OrdinaryEndpointSquare

-- Identify the two exact-derived composition paths on a single module.
private theorem derivedPull_single
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    [∀ S : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a S))]
    {X S : Scheme.{u}} (f : X ⟶ S) (M : Modules Λ S) :
    (derivedPullIso a f).hom.app ((DerivedCategory.singleFunctor (Modules Λ S) 0).obj M) ≫
        (CondensedRing.upperStar Λ' f).leftDerivedFunctor.map
          ((Mod.extendScalars (coefficientMap a S)).singleFunctorCompLeftDerivedFunctorIso.hom.app
            M) ≫
        (CondensedRing.upperStar Λ' f).singleFunctorCompLeftDerivedFunctorIso.hom.app _ =
      (derivedScalars a X).map
          ((CondensedRing.upperStar Λ f).singleFunctorCompLeftDerivedFunctorIso.hom.app M) ≫
        (Mod.extendScalars (coefficientMap a X)).singleFunctorCompLeftDerivedFunctorIso.hom.app _ ≫
        (DerivedCategory.singleFunctor (Modules Λ' X) 0).map
          ((CondensedRing.pullIso a f).hom.app M) := by
  apply (cancel_epi (((CondensedRing.upperStar Λ f).leftDerivedFunctorCompIso
    (Mod.extendScalars (coefficientMap a X))).hom.app _)).1
  rw [derivedPull_eq_path a f]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.hom_inv_id_app_assoc]
  rw [Functor.leftDerivedFunctorCompIso_hom_app_singleFunctor_obj
    (Mod.extendScalars (coefficientMap a S)) (CondensedRing.upperStar Λ' f) M]
  rw [Functor.leftDerivedFunctorNatIso_hom_app_singleFunctor_obj
    (CondensedRing.upperStar Λ f ⋙ Mod.extendScalars (coefficientMap a X))
    (Mod.extendScalars (coefficientMap a S) ⋙ CondensedRing.upperStar Λ' f)
    (CondensedRing.pullIso a f) M]
  rw [reassoc_of% (Functor.leftDerivedFunctorCompIso_hom_app_singleFunctor_obj
    (CondensedRing.upperStar Λ f) (Mod.extendScalars (coefficientMap a X)) M)]

-- Paste naturality squares before specializing to the concrete derived functors.
private theorem comparison_endpoint_paste
    {B C D B' C' D' : Type*}
    [Category B] [Category C] [Category D] [Category B'] [Category C'] [Category D']
    (G : B ⥤ D) (I : C ⥤ D) (SB : B ⥤ B') (SC : C ⥤ C') (SD : D ⥤ D')
    (LG : B' ⥤ D') (LI : C' ⥤ D')
    (cG : SB ⋙ LG ⟶ G ⋙ SD) (cI : SC ⋙ LI ⟶ I ⋙ SD)
    {M N : B} {M' N' : C} {Q : D} {K : D'}
    (x : K ⟶ LG.obj (SB.obj M)) (y : K ⟶ LI.obj (SC.obj M'))
    (c : G.obj M ⟶ I.obj M') (e : M ⟶ N) (m : M' ⟶ N')
    (n : G.obj N ⟶ Q) (r : I.obj N' ⟶ Q)
    (hc : y ≫ cI.app M' = x ≫ cG.app M ≫ SD.map c)
    (ho : c ≫ I.map m ≫ r = G.map e ≫ n) :
    y ≫ LI.map (SC.map m) ≫ cI.app N' ≫ SD.map r =
      x ≫ LG.map (SB.map e) ≫ cG.app N ≫ SD.map n := by
  have hi := cI.naturality m
  have hg := cG.naturality e
  dsimp only [Functor.comp_map] at hi hg
  rw [reassoc_of% hi, reassoc_of% hc]
  have hh := congrArg SD.map ho
  simp only [Functor.map_comp] at hh
  rw [hh, ← reassoc_of% hg]

/-- The derived pullback comparison `derivedPullIso a f` forms a commutative square with
the derived endpoint maps of `e`, `e'` and the scalar extension endpoints `cS`, `cX`. -/
theorem endpoint_pull_square
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    [∀ S : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a S))]
    {X S : Scheme.{u}} (f : X ⟶ S)
    {M : Modules Λ S} {N : Modules Λ X} {M' : Modules Λ' S} {N' : Modules Λ' X}
    {mS : M.X ⟶ M'.X} {mX : N.X ⟶ N'.X}
    {r : (upperStar Ab.{u + 1} f).obj M.X ⟶ N.X}
    {r' : (upperStar Ab.{u + 1} f).obj M'.X ⟶ N'.X}
    (cS : Endpoint a M M' mS) (cX : Endpoint a N N' mX)
    (e : PullEndpoint Λ f M N r) (e' : PullEndpoint Λ' f M' N' r')
    (hr : (upperStar Ab.{u + 1} f).map mS ≫ r' = r ≫ mX) :
    (derivedPullIso a f).hom.app ((DerivedCategory.singleFunctor (Modules Λ S) 0).obj M) ≫
        (derivedUpper Λ' f).map cS.iso.hom ≫ e'.derived =
      (derivedScalars a X).map e.derived ≫ cX.iso.hom := by
  have h := comparison_endpoint_paste
    (Mod.extendScalars (coefficientMap a X)) (CondensedRing.upperStar Λ' f)
    (DerivedCategory.singleFunctor (Modules Λ X) 0)
    (DerivedCategory.singleFunctor (Modules Λ' S) 0)
    (DerivedCategory.singleFunctor (Modules Λ' X) 0)
    (derivedScalars a X) (derivedUpper Λ' f)
    (Mod.extendScalars (coefficientMap a X)).singleFunctorCompLeftDerivedFunctorIso.hom
    (CondensedRing.upperStar Λ' f).singleFunctorCompLeftDerivedFunctorIso.hom
    ((derivedScalars a X).map
      ((CondensedRing.upperStar Λ f).singleFunctorCompLeftDerivedFunctorIso.hom.app M))
    ((derivedPullIso a f).hom.app ((DerivedCategory.singleFunctor (Modules Λ S) 0).obj M) ≫
      (derivedUpper Λ' f).map
        ((Mod.extendScalars (coefficientMap a S)).singleFunctorCompLeftDerivedFunctorIso.hom.app M))
    ((CondensedRing.pullIso a f).hom.app M) e.iso.hom
    (((Mod.extendRestrictAdjunction (coefficientMap a S)).homEquiv M M').symm
      cS.semilinear.hom)
    (((Mod.extendRestrictAdjunction (coefficientMap a X)).homEquiv N N').symm
      cX.semilinear.hom) e'.iso.hom
    (by simpa only [Category.assoc] using derivedPull_single a f M)
    (ordinary_endpoint_square a f cS.semilinear cX.semilinear e e' hr)
  rw [endpoint_hom a cS, endpoint_hom a cX]
  unfold PullEndpoint.derived singlePullback
  simpa only [Functor.map_comp, Category.assoc, Iso.app_hom] using h

-- Supply the shift compatibilities of the full derived composite adjunctions.
private theorem derivedPull_commShift
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    [∀ S : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a S))]
    {X S : Scheme.{u}} (f : X ⟶ S) :
    NatTrans.CommShift (derivedPullIso a f).hom ℤ := by
  have := rightCompExactIso_shift (CondensedRing.lowerStar Λ' f)
    (Mod.comap (coefficientMap a S))
  have := rightNatIso_shift (CondensedRing.comapLowerStarIso a f)
  have := rightCompIso_shift (Mod.comap (coefficientMap a X))
    (CondensedRing.lowerStar Λ f)
  have := rightExactIso_shift
    (Mod.comap (coefficientMap a X) : Modules Λ' X ⥤ Modules Λ X)
  have hr : NatTrans.CommShift (derivedComapLowerStarIso a f).hom ℤ := by
    unfold derivedComapLowerStarIso
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  have := CondensedRing.derivedAdjunction_shift Λ f
  have := CondensedRing.derivedAdjunction_shift Λ' f
  have : (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap a X)).CommShift ℤ :=
    (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap a X)).commShift_of_rightAdjoint ℤ
  have : (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap a S)).CommShift ℤ :=
    (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap a S)).commShift_of_rightAdjoint ℤ
  have hcomp : ((Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap a S)).comp
        (CondensedRing.derivedUpperStarLowerStarAdjunction Λ' f)).CommShift ℤ := by
    exact Adjunction.CommShift.instComp
      (adj := Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a S))
      (adj' := CondensedRing.derivedUpperStarLowerStarAdjunction Λ' f) (A := ℤ)
  have hcomp' : ((CondensedRing.derivedUpperStarLowerStarAdjunction Λ f).comp
      (Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a X))).CommShift ℤ := by
    exact Adjunction.CommShift.instComp
      (adj := CondensedRing.derivedUpperStarLowerStarAdjunction Λ f)
      (adj' := Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a X)) (A := ℤ)
  unfold derivedPullIso Adjunction.pullIsoOfComapIso
  exact @inverseConjugate_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcomp hcomp' _ hr

private theorem shifted_pull_square
    {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
    [HasShift C ℤ] [HasShift D ℤ] [HasShift C' ℤ] [HasShift D' ℤ]
    (F : C ⥤ D) (F' : C' ⥤ D') (T : C ⥤ C') (U : D ⥤ D')
    [F.CommShift ℤ] [F'.CommShift ℤ] [T.CommShift ℤ] [U.CommShift ℤ]
    (α : F ⋙ U ≅ T ⋙ F') [NatTrans.CommShift α.hom ℤ]
    {M : C} {N : D} {M' : C'} {N' : D'}
    (m : T.obj M ⟶ M') (n : U.obj N ⟶ N')
    (e : F.obj M ⟶ N) (e' : F'.obj M' ⟶ N')
    (h : α.hom.app M ≫ F'.map m ≫ e' = U.map e ≫ n) (i : ℤ) :
    α.hom.app (M⟦i⟧) ≫
        F'.map ((T.commShiftIso i).hom.app M ≫ m⟦i⟧') ≫
        (F'.commShiftIso i).hom.app M' ≫ e'⟦i⟧' =
      U.map ((F.commShiftIso i).hom.app M ≫ e⟦i⟧') ≫
        (U.commShiftIso i).hom.app N ≫ n⟦i⟧' := by
  have hm := (F'.commShiftIso i).hom.naturality m
  have he := (U.commShiftIso i).hom.naturality e
  dsimp only [Functor.comp_map, Functor.comp_obj] at hm he
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hm]
  have ha := NatTrans.shift_app_comm α.hom i M
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at ha
  rw [← reassoc_of% ha]
  have hh := congrArg (fun z ↦ (shiftFunctor D' i).map z) h
  simp only [Functor.map_comp] at hh
  rw [hh, ← reassoc_of% he]

/-- The square of `endpoint_pull_square` still commutes after shifting all endpoints by `2`. -/
theorem endpoint_pull_square_shift
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    [∀ S : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a S))]
    {X S : Scheme.{u}} (f : X ⟶ S)
    {M : Modules Λ S} {N : Modules Λ X} {M' : Modules Λ' S} {N' : Modules Λ' X}
    {mS : M.X ⟶ M'.X} {mX : N.X ⟶ N'.X}
    {r : (upperStar Ab.{u + 1} f).obj M.X ⟶ N.X}
    {r' : (upperStar Ab.{u + 1} f).obj M'.X ⟶ N'.X}
    (cS : Endpoint a M M' mS) (cX : Endpoint a N N' mX)
    (e : PullEndpoint Λ f M N r) (e' : PullEndpoint Λ' f M' N' r')
    (hr : (upperStar Ab.{u + 1} f).map mS ≫ r' = r ≫ mX) :
    PullEndpointSquare (derivedPullIso a f).hom (cS.shift a) e.shift e'.shift
      (cX.shift a) := by
  have := derivedPull_commShift a f
  unfold PullEndpointSquare PullEndpoint.shift
  rw [derivedUpper_commShiftIso_eq, derivedUpper_commShiftIso_eq]
  have h := shifted_pull_square _ _ _ _ (derivedPullIso a f) cS.iso.hom cX.iso.hom
    e.derived e'.derived (endpoint_pull_square a f cS cX e e' hr) (2 : ℤ)
  coefficient_finish h

end AlgebraicGeometry.ProEtale.RationalP1
