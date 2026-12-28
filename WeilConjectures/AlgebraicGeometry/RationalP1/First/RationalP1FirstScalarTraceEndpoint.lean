/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalP1.Scalar.RationalP1ScalarChernMaps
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
import WeilConjectures.AlgebraicGeometry.RationalP1.FlatCoefficientExchange
import WeilConjectures.CategoryTheory.Adjunction.ExchangeRightPaste
import all WeilConjectures.CategoryTheory.SmoothPurity.CompactSupportIdentityCalculus
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.SixFunctors.DerivedExchangeExactNormalization
public import WeilConjectures.SixFunctors.Supporting.ModCondensedCachedInstances
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTraceShift

/-! # Unit and line endpoints for the scalar base change of the first trace

The native unit endpoints of derived pullbacks and the integral, rational and closure line
endpoints, with their shifts by `2`.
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

private theorem extensionUnit_pull_natural
    {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
    [HasCoequalizers C] [HasCoequalizers D]
    [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorLeft Z)]
    [∀ Z : C, PreservesColimitsOfSize.{0, 0} (tensorRight Z)]
    [∀ Z : D, PreservesColimitsOfSize.{0, 0} (tensorLeft Z)]
    [∀ Z : D, PreservesColimitsOfSize.{0, 0} (tensorRight Z)]
    (F : C ⥤ D) [F.Monoidal]
    {R A : C} [MonObj R] [MonObj A] [IsCommMonObj R]
    {S B : D} [MonObj S] [MonObj B] [IsCommMonObj S]
    (p : R ⟶ A) [IsMonHom p] (q : S ⟶ B) [IsMonHom q]
    (c : F.obj A ⟶ B) [IsMonHom c] (M : Mod C R) (N : Mod D S)
    (g : F.obj M.X ⟶ N.X)
    (r : F.obj (Mod.extendScalarsObj p M).X ⟶ (Mod.extendScalarsObj q N).X)
    (h : F.map (Mod.extendπ p M) ≫ r =
      Functor.OplaxMonoidal.δ F A M.X ≫ (c ⊗ₘ g) ≫ Mod.extendπ q N) :
    F.map (Mod.extendUnitHom p M) ≫ r = g ≫ Mod.extendUnitHom q N := by
  have hc : F.map η[A] ≫ c = Functor.OplaxMonoidal.η F ≫ η[B] := by
    apply (cancel_epi (Functor.LaxMonoidal.ε F)).1
    rw [← Category.assoc]
    change η[F.obj A] ≫ c = _
    rw [IsMonHom.one_hom, Functor.Monoidal.ε_η_assoc]
  simp only [Mod.extendUnitHom, Functor.map_comp, Category.assoc]
  rw [h, ← Functor.OplaxMonoidal.δ_natural_left_assoc]
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc]
  rw [← Functor.OplaxMonoidal.left_unitality_assoc]
  rw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

private theorem rational_root_scalar_square (l : ℕ) [Fact l.Prime]
    (E : PadicAlgCl.FiniteIntermediateField l) {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (l : X.residueField x)]
    [∀ x : S, Invertible (l : S.residueField x)] :
    (upperStar Ab.{u + 1} f).map (rationalLineMap l E S) ≫
        (adicComparison l f).rational E =
      spIntegralComparison f l E ≫ rationalLineMap l E X := by
  exact extensionUnit_pull_natural (upperStar Ab.{u + 1} f)
    (padicIntegersToPadicSubfield S l E) (padicIntegersToPadicSubfield X l E)
    (condensedPullbackHom (Profinite.continuousMapRingObj.{u} E.val) f)
    (spIntegralTwist S l E) (spIntegralTwist X l E)
    (spIntegralComparison f l E) ((adicComparison l f).rational E)
    ((adicComparison l f).rational_scalar E)

section NativeUnits
set_option allowUnsafeReducibility true in
attribute [local reducible] Mod.monoidalCategory Mod.derivedMonoidalCategory
  DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory
  ProEtale.sheafMonoidalCategory ProEtale.sheafBraidedCategory ProEtale.sheafSymmetricCategory
  GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.symmetricCategory_sheaf_of_essentiallySmall
  Sheaf.symmetricCategory Sheaf.braidedCategory trace_sheaf_symmetric
  CondensedRing.lowerStar Mod.comap Mod.forget
attribute [local semireducible] Mod.monoidalClosed
set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] Mod.monoidalCategory Mod.derivedMonoidalCategory
  DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory

private theorem singleUnitIso_hom
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (X : Scheme.{u}) :
    (singleUnitIso Λ X).hom = 𝟙 _ := by
  have h := (singleUnit_existsUnique Λ X).exists.choose_spec
  unfold internalMonoidal internalTensorBundle nativeTensorBundle at *
  rw [show singleUnitIso Λ X = DerivedCategory.singleFunctorObjUnitIso (Modules Λ X)
    from eq_of_heq h]
  exact SheafExactDegreeZero.single_unit_hom

private theorem singleUnitIso_inv
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (X : Scheme.{u}) :
    (singleUnitIso Λ X).inv = 𝟙 _ := by
  have h := (singleUnit_existsUnique Λ X).exists.choose_spec
  unfold internalMonoidal internalTensorBundle nativeTensorBundle at *
  rw [show singleUnitIso Λ X = DerivedCategory.singleFunctorObjUnitIso (Modules Λ X)
    from eq_of_heq h]
  exact SheafExactDegreeZero.single_unit_inv

private theorem singlePullback_unit
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X S : Scheme.{u}} (f : X ⟶ S) :
    (singlePullback Λ f (Mod.regular (condensedRingObj Λ S))).hom ≫
      (DerivedCategory.singleFunctor (Modules Λ X) 0).map
        (Functor.Monoidal.εIso (CondensedRing.upperStar Λ f)).inv =
      (CondensedRing.leftDerivedUpperStarUnitIso Λ f).hom := by
  unfold singlePullback
  exact (QuotientChange.exact_unit Λ f).symm

private def nativeUnitPullEndpoint
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X S : Scheme.{u}} (f : X ⟶ S) :
    UnitPullEndpoint Λ f where
  iso := (Functor.Monoidal.εIso (CondensedRing.upperStar Λ f)).symm
  normalization := by
    have hu : condensedPushforwardHom Λ f =
        ((upperStarLowerStarAdjunction Ab.{u + 1} f).homEquiv _ _)
          (condensedPullbackHom Λ f) := by
      rw [Adjunction.homEquiv_unit]
      rfl
    erw [CondensedRing.homEquiv_εIso_inv_hom Λ f]
    exact hu

/-- The derived map of a unit pull endpoint for `ℙ¹_Y → Y` is the native unit isomorphism
`scalarUnitPullIso`. -/
theorem unitPullEndpoint_eq
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (e : UnitPullEndpoint Λ (ProjectiveLine Y ↘ Y)) :
    e.derived = (scalarUnitPullIso Λ Y).hom := by
  have he' : e.iso.hom =
      (nativeUnitPullEndpoint Λ (ProjectiveLine Y ↘ Y)).iso.hom := by
    apply ((CondensedRing.upperStarLowerStarAdjunction Λ
      (ProjectiveLine Y ↘ Y)).homEquiv _ _).injective
    apply Mod.hom_ext
    erw [e.normalization,
      (nativeUnitPullEndpoint Λ (ProjectiveLine Y ↘ Y)).normalization]
  have he : e.iso.hom =
      (Functor.Monoidal.εIso (CondensedRing.upperStar Λ (ProjectiveLine Y ↘ Y))).inv := by
    dsimp only [nativeUnitPullEndpoint, Iso.symm_hom] at he'
    exact he'
  unfold PullEndpoint.derived
  erw [he, singlePullback_unit]
  unfold scalarUnitPullIso
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  erw [singleUnitIso_hom, singleUnitIso_inv]
  erw [(moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map_id (unit Λ Y)]
  erw [Category.id_comp, Category.comp_id]
  unfold secondTraceUnitIso secondTracePullMonoidal moduleObjectDerivedPullback
  rfl

end NativeUnits

/-- The left derived functors of the pullbacks along equal morphisms `f = g` are identified by
the derived natural isomorphism of `upperStarCongr`, which is `eqToIso`. -/
theorem leftDerivedFunctorNatIso_upperStarCongr
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X S : Scheme.{u}}
    (f g : X ⟶ S) (h : f = g) :
    Functor.leftDerivedFunctorNatIso _ (CondensedRing.upperStarCongr Λ h) =
      eqToIso (congrArg (fun a : X ⟶ S ↦
        (CondensedRing.upperStar Λ a).leftDerivedFunctor) h) := by
  subst g
  simp only [CondensedRing.upperStarCongr_self, Functor.leftDerivedFunctorNatIso]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapDerivedCategoryNatIso_refl,
    Category.id_comp, Iso.hom_inv_id, eqToIso_refl, Iso.refl_hom]

section IntegralRootPullback

set_option allowUnsafeReducibility true in
attribute [local reducible] CondensedRing.lowerStar Mod.comap Mod.forget

private theorem pullEndpoint_normalization_of_forget
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X S : Scheme.{u}} (f : X ⟶ S)
    (M : Modules Λ S) (N : Modules Λ X)
    (m : (upperStar Ab.{u + 1} f).obj M.X ⟶ N.X)
    (e : (CondensedRing.upperStar Λ f).obj M ≅ N)
    (h : (profinitePointModuleForgetPullbackIso Λ f).inv.app M ≫ e.hom.hom = m) :
    (((CondensedRing.upperStarLowerStarAdjunction Λ f).homEquiv M N) e.hom).hom =
      (Scheme.proEtaleSheafAdjunction f Ab.{u + 1}).homEquiv M.X N.X m := by
  have hn :
      (((CondensedRing.upperStarLowerStarAdjunction Λ f).homEquiv M N) e.hom).hom =
        (Scheme.proEtaleSheafAdjunction f Ab.{u + 1}).homEquiv M.X N.X
          ((profinitePointModuleForgetPullbackIso Λ f).inv.app M ≫ e.hom.hom) := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    change ((CondensedRing.upperStarLowerStarAdjunction Λ f).unit.app M).hom ≫
      (lowerStar Ab.{u + 1} f).map e.hom.hom = _
    erw [(Scheme.proEtaleSheafDirectImage f Ab.{u + 1}).map_comp, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ (lowerStar Ab.{u + 1} f).map e.hom.hom)
      (moduleUnit_forget_inv Λ f M).symm
  exact hn.trans (congrArg
    ((Scheme.proEtaleSheafAdjunction f Ab.{u + 1}).homEquiv M.X N.X) h)

private theorem restrictedPullEndpoint_nonempty
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a] {X S : Scheme.{u}} (f : X ⟶ S)
    (M : Modules Λ' S) (N : Modules Λ' X)
    (c : ((upperStar Ab.{u + 1} f).mapMod (condensedRingObj Λ' S)).obj M ⟶
      (Mod.comap (condensedPullbackHom Λ' f)).obj N) [hc : IsIso c.hom] :
    Nonempty (PullEndpoint Λ f ((Mod.comap (coefficientMap a S)).obj M)
      ((Mod.comap (coefficientMap a X)).obj N) c.hom) := by
  obtain ⟨d, hd⟩ := restrict_semilinear (upperStar Ab.{u + 1} f)
    (coefficientMap a S) (coefficientMap a X)
    (condensedPullbackHom Λ f) (condensedPullbackHom Λ' f)
    (map_coefficientMap_comp_condensedPullbackHom a f) M N c
  have : IsIso d.hom := hd.symm ▸ hc
  obtain ⟨e, he⟩ := ordinaryLift_iso f Λ _ _ d
  refine ⟨⟨e, ?_⟩⟩
  apply pullEndpoint_normalization_of_forget Λ f _ _ _ e
  exact he.trans hd

private theorem zlPullEndpoint_nonempty (l : ℕ) [Fact l.Prime]
    {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (l : X.residueField x)]
    [∀ x : S, Invertible (l : S.residueField x)] :
    Nonempty (PullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) f
      (zlLine l S) (zlLine l X) (spIntegralComparison f l (bottomField l))) := by
  obtain ⟨c, hc⟩ := integralModuleComparison_exists f l (bottomField l)
  have : IsIso c.hom := by
    rw [hc]
    exact nativeIntegralComparison_isIso f l (bottomField l)
  have h := restrictedPullEndpoint_nonempty (integralMap l (bottomField l)) f
    (spIntegralTwist S l (bottomField l)) (spIntegralTwist X l (bottomField l)) c
  erw [hc] at h
  exact h

end IntegralRootPullback

set_option allowUnsafeReducibility true in
attribute [local reducible] CondensedRing.lowerStar Mod.comap Mod.forget in
private def cartesianPullEndpoint
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X S : Scheme.{u}} (f : X ⟶ S)
    (M : Modules Λ S) (N : Modules Λ X)
    (r : (upperStar Ab.{u + 1} f).obj M.X ⟶ N.X)
    (hr : SpInternalCartesian f Λ M N r) : PullEndpoint Λ f M N r where
  iso := linePullIso Λ f M N r hr
  normalization := by
    exact eq_of_heq (linePull_existsUnique Λ f M N r hr).exists.choose_spec

set_option allowUnsafeReducibility true in
attribute [local reducible] CondensedRing.lowerStar Mod.comap Mod.forget in
private theorem chosenPullEndpoint_normalization
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X S : Scheme.{u}} (f : X ⟶ S)
    (M : Modules Λ S) (N : Modules Λ X)
    (r : (upperStar Ab.{u + 1} f).obj M.X ⟶ N.X)
    (hr : SpInternalCartesian f Λ M N r)
    (j : (CondensedRing.upperStar Λ f).obj M ≅ N)
    (hj : j = linePullIso Λ f M N r hr) :
    (((CondensedRing.upperStarLowerStarAdjunction Λ f).homEquiv M N) j.hom).hom =
      (upperStarLowerStarAdjunction Ab.{u + 1} f).homEquiv M.X N.X r := by
  rw [hj]
  exact eq_of_heq (linePull_existsUnique Λ f M N r hr).exists.choose_spec

private def chosenPullEndpoint_normalized
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X S : Scheme.{u}} (f : X ⟶ S)
    (M : Modules Λ S) (N : Modules Λ X)
    (r : (upperStar Ab.{u + 1} f).obj M.X ⟶ N.X)
    (hr : SpInternalCartesian f Λ M N r)
    (j : (CondensedRing.upperStar Λ f).obj M ≅ N)
    (hj : j = linePullIso Λ f M N r hr) :
    PullEndpoint Λ f M N r where
  iso := j
  normalization := chosenPullEndpoint_normalization Λ f M N r hr j hj

set_option allowUnsafeReducibility true in
attribute [local reducible] coefficient line diagram

private def integralPullEndpoint (l : ℕ) [Fact l.Prime]
    (E : PadicAlgCl.FiniteIntermediateField l) {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (l : X.residueField x)]
    [∀ x : S, Invertible (l : S.residueField x)] :
    PullEndpoint (Profinite.padicIntegersRingObj.{u} l E.val) f
      (spIntegralTwist S l E) (spIntegralTwist X l E) (spIntegralComparison f l E) :=
  cartesianPullEndpoint _ f _ _ _ ((adicComparison l f).integral_rational_cartesian E).1

private def rationalPullEndpoint (l : ℕ) [Fact l.Prime]
    (E : PadicAlgCl.FiniteIntermediateField l) {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (l : X.residueField x)]
    [∀ x : S, Invertible (l : S.residueField x)] :
    PullEndpoint (coefficient l (some E)).X f
      (line l (some E) S) (line l (some E) X) ((adicComparison l f).rational E) :=
  chosenPullEndpoint_normalized _ f _ _ _
    ((adicComparison l f).integral_rational_cartesian E).2 (lineComparison l (some E) f) rfl

private def closurePullEndpoint (l : ℕ) [Fact l.Prime]
    {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (l : X.residueField x)]
    [∀ x : S, Invertible (l : S.residueField x)] :
    PullEndpoint (coefficient l none).X f
      (line l none S) (line l none X) (adicComparison l f).qbar :=
  chosenPullEndpoint_normalized _ f _ _ _ (adicComparison l f).qbar_cartesian
    (lineComparison l none f) rfl

-- Unfold only the selected coefficient and line when fixing the native endpoints.
private def nativeRationalEndpoint (l : ℕ) [Fact l.Prime]
    (E : PadicAlgCl.FiniteIntermediateField l) {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (l : X.residueField x)]
    [∀ x : S, Invertible (l : S.residueField x)] :
    PullEndpoint (Profinite.continuousMapRingObj.{u} E.val) f
      (spRationalTwist S l E) (spRationalTwist X l E)
      ((adicComparison l f).rational E) := by
  have e := rationalPullEndpoint l E f
  unfold coefficient line at e
  exact e

-- Unfold only the selected coefficient and line when fixing the native endpoints.
private def nativeClosureEndpoint (l : ℕ) [Fact l.Prime]
    {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (l : X.residueField x)]
    [∀ x : S, Invertible (l : S.residueField x)] :
    PullEndpoint (Profinite.padicAlgClRingObj.{u} l) f
      (spQbarTwist S l) (spQbarTwist X l) (adicComparison l f).qbar := by
  have e := closurePullEndpoint l f
  unfold coefficient line at e
  exact e

attribute [local irreducible] linePullIso adicComparison lineComparison shiftedLineComparison

private theorem endpointShift_iso_formula
    {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] {X S : Scheme.{u}} {f : X ⟶ S}
    {M : Modules Λ S} {N : Modules Λ X}
    {m : (upperStar Ab.{u + 1} f).obj M.X ⟶ N.X}
    (e : PullEndpoint Λ f M N m) :
    nativePullEndpointShift e =
      (((moduleObjectDerivedPullback Λ f).commShiftIso (2 : ℤ)).app
        ((DerivedCategory.singleFunctor (Modules Λ S) 0).obj M) ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso
          (((CondensedRing.upperStar Λ f).singleFunctorCompLeftDerivedFunctorIso.app M) ≪≫
            (by
              simp only [Functor.comp_obj]
              exact (DerivedCategory.singleFunctor _ 0).mapIso e.iso))).hom := by
  rw [nativePullEndpointShift_formula]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp]
  rfl

private theorem rationalPullEndpoint_shift (l : ℕ) [Fact l.Prime]
    (E : PadicAlgCl.FiniteIntermediateField l) {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (l : X.residueField x)]
    [∀ x : S, Invertible (l : S.residueField x)] :
    nativePullEndpointShift (rationalPullEndpoint l E f) =
      (shiftedLineComparison l (some E) f).hom := by
  have h := endpointShift_iso_formula (rationalPullEndpoint l E f)
  unfold shiftedLineComparison
  exact h

private theorem closurePullEndpoint_shift (l : ℕ) [Fact l.Prime]
    {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (l : X.residueField x)]
    [∀ x : S, Invertible (l : S.residueField x)] :
    nativePullEndpointShift (closurePullEndpoint l f) = (shiftedLineComparison l none f).hom := by
  have h := endpointShift_iso_formula (closurePullEndpoint l f)
  unfold shiftedLineComparison
  exact h

end AlgebraicGeometry.ProEtale.RationalP1
