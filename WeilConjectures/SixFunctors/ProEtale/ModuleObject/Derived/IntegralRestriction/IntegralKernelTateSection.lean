/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Homology.Localization
import all Mathlib.Algebra.Homology.Localization
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralRestriction.IntegralKernelTateComparison
public import WeilConjectures.AlgebraicGeometry.RationalP1.Projective.ProjectiveDiagonalPullback
import all WeilConjectures.AlgebraicGeometry.RationalP1.Tate.RationalTateLineComposition
import all WeilConjectures.AlgebraicGeometry.RationalP1.Tate.RationalTateSection
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.SixFunctors.DerivedExchangeExactNormalization
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Trace.TraceBaseChangeFirst
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFunctor
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.SixFunctors.ModuleDerivedFunctorCompositorShifts

/-! # The shifted integral Tate line along a retraction of the diagonal

We show that the comparisons `f^*(𝒪_E(1)[2]) ≅ 𝒪_E(1)[2]` of the shifted integral Tate line are
compatible with composition, and deduce that for a retraction `f` of the diagonal of
`ℙ¹_Y ×_Y ℙ¹_Y` the pullback of the comparison along `f` restricts along the diagonal to the
canonical section.

## Implementation details

The arguments are those of `lineComparison_comp` and `shiftedLineComparison_section` for the
rational coefficients, with the integral root comparison `spIntegralComparison`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

attribute [local instance 20000]
  DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory
attribute [local instance 25000]
  AlgebraicGeometry.ProEtale.CondensedRing.projectionModuleMonoidal
  AlgebraicGeometry.ProEtale.CondensedRing.projectionModuleAbelian
  AlgebraicGeometry.ProEtale.CondensedRing.projectionModuleHasDerived
  AlgebraicGeometry.ProEtale.CondensedRing.projectionDerivedMonoidal
attribute [local instance 30000]
  AlgebraicGeometry.ProEtale.CondensedRing.projectionSheafMonoidal
  AlgebraicGeometry.ProEtale.CondensedRing.projectionCoefficientMonObj
  AlgebraicGeometry.ProEtale.CondensedRing.projectionModuleCategory
attribute [local instance 20000] CategoryTheory.traceSheafSymmetric
attribute [local irreducible] DerivedCategory.Qh
  CategoryTheory.Functor.leftDerivedFunctor CategoryTheory.Functor.mapDerivedCategory
  CategoryTheory.Functor.leftDerivedTensorComparison CategoryTheory.Functor.leftDerivedFunctorCounit
  CategoryTheory.Mod.monoidalClosed CategoryTheory.Sheaf.monObj_sheafCompose_obj
  AlgebraicGeometry.ProEtale.upperStarFromPoint

-- Expose only the canonical structure aliases when checking implicit arguments.
attribute [local implicit_reducible]
  AlgebraicGeometry.ProEtale.sheafSymmetricCategory
  AlgebraicGeometry.ProEtale.sheafBraidedCategory
  CategoryTheory.GrothendieckTopology.symmetricCategory_sheaf_of_essentiallySmall
  CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall
  CategoryTheory.Sheaf.symmetricCategory
  CategoryTheory.Mod.derivedMonoidalCategory

universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing.IntegralRestriction
open DiagonalCoefficients RationalP1

attribute [-instance] RationalP1.internalMonoidal RationalP1.internalTensorCommShift

attribute [local instance 20000] traceModuleGrothendieck traceModuleFlat
  traceTensorLeft traceTensorRight traceGradedTensor traceGradedTensorLeft
  traceGradedTensorRight traceGradedTensorFour

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- The comparisons of the integral root line along two composable morphisms compose to the
comparison along the composite. -/
theorem integralLinePullIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [∀ x : X, Invertible (ℓ : X.residueField x)]
    [∀ x : Y, Invertible (ℓ : Y.residueField x)]
    [∀ x : Z, Invertible (ℓ : Z.residueField x)] :
    (CondensedRing.upperStarComp (Profinite.padicIntegersRingObj ℓ E.val) f g).hom.app
        (spIntegralTwist Z ℓ E) ≫
      (CondensedRing.upperStar (Profinite.padicIntegersRingObj ℓ E.val) f).map
        (integralLinePullIso ℓ E g).hom ≫ (integralLinePullIso ℓ E f).hom =
      (integralLinePullIso ℓ E (f ≫ g)).hom := by
  unfold integralLinePullIso
  exact module_comparison_comp (Profinite.padicIntegersRingObj ℓ E.val) f g _ _ _
    (spIntegralComparison g ℓ E) (spIntegralComparison f ℓ E) (spIntegralComparison (f ≫ g) ℓ E)
    _ _ _ (linePull_adjunct _ g _ _ _ _) (linePull_adjunct _ f _ _ _ _)
    (linePull_adjunct _ (f ≫ g) _ _ _ _) (integral_comp ℓ E f g)

attribute [local irreducible] CondensedRing.upperStar integralLinePullIso
attribute [local instance 40000] moduleObjectDerivedPullbackCommShift

/-- The comparison of the shifted integral root line `𝒪_E(1)[2]` along a morphism, in the
degree-zero model. -/
def integralShiftedTwistPullIso {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (ℓ : X.residueField x)]
    [∀ x : S, Invertible (ℓ : S.residueField x)] :
    (moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val) f).obj
      (((DerivedCategory.singleFunctor
        (Modules (Profinite.padicIntegersRingObj ℓ E.val) S) 0).obj
          (spIntegralTwist S ℓ E)) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor
        (Modules (Profinite.padicIntegersRingObj ℓ E.val) X) 0).obj
          (spIntegralTwist X ℓ E)) ⟦(2 : ℤ)⟧ :=
  ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val) f).commShiftIso
      (2 : ℤ)).app _ ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso
      (((CondensedRing.upperStar (Profinite.padicIntegersRingObj ℓ E.val)
        f).singleFunctorCompLeftDerivedFunctorIso.app _) ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso (integralLinePullIso ℓ E f))

/-- The degree-zero form of `integralShiftedLinePullIso`. -/
theorem integralShiftedLinePullIso_cast {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (ℓ : X.residueField x)]
    [∀ x : S, Invertible (ℓ : S.residueField x)] :
    (by simpa only [traceTate] using integralShiftedLinePullIso ℓ E f :
      (moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val) f).obj
        (((DerivedCategory.singleFunctor
          (Modules (Profinite.padicIntegersRingObj ℓ E.val) S) 0).obj
            (spIntegralTwist S ℓ E)) ⟦(2 : ℤ)⟧) ≅
        ((DerivedCategory.singleFunctor
          (Modules (Profinite.padicIntegersRingObj ℓ E.val) X) 0).obj
            (spIntegralTwist X ℓ E)) ⟦(2 : ℤ)⟧) =
      integralShiftedTwistPullIso ℓ E f := by
  unfold integralShiftedLinePullIso integralShiftedTwistPullIso
  with_unfolding_all rfl

private def integralDerivedLine {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (ℓ : X.residueField x)]
    [∀ x : S, Invertible (ℓ : S.residueField x)] :
    (moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val) f).obj
        ((DerivedCategory.singleFunctor
          (Modules (Profinite.padicIntegersRingObj ℓ E.val) S) 0).obj
            (spIntegralTwist S ℓ E)) ≅
      (DerivedCategory.singleFunctor
        (Modules (Profinite.padicIntegersRingObj ℓ E.val) X) 0).obj (spIntegralTwist X ℓ E) :=
  (nativeSingle (Profinite.padicIntegersRingObj ℓ E.val) f).app (spIntegralTwist S ℓ E) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (integralLinePullIso ℓ E f)

private theorem integralDerivedLine_comp {X S R : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ R)
    [∀ x : X, Invertible (ℓ : X.residueField x)]
    [∀ x : S, Invertible (ℓ : S.residueField x)]
    [∀ x : R, Invertible (ℓ : R.residueField x)] :
    (modulePullbackDerivedCompositor (Profinite.padicIntegersRingObj ℓ E.val) f g).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj (spIntegralTwist R ℓ E)) ≫
      (moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val) f).map
        (integralDerivedLine ℓ E g).hom ≫ (integralDerivedLine ℓ E f).hom =
      (integralDerivedLine ℓ E (f ≫ g)).hom := by
  exact nativeComparison_comp (Profinite.padicIntegersRingObj ℓ E.val) f g
    (spIntegralTwist R ℓ E) (spIntegralTwist S ℓ E) (spIntegralTwist X ℓ E)
    (integralLinePullIso ℓ E g) (integralLinePullIso ℓ E f) (integralLinePullIso ℓ E (f ≫ g))
    (integralLinePullIso_comp ℓ E f g)

private theorem integralShiftedTwistPullIso_eq {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (ℓ : X.residueField x)]
    [∀ x : S, Invertible (ℓ : S.residueField x)] :
    integralShiftedTwistPullIso ℓ E f =
      ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val) f).commShiftIso
          (2 : ℤ)).app _ ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso (integralDerivedLine ℓ E f) := by
  rfl

attribute [local irreducible] integralDerivedLine

private theorem integralShiftedTwistPullIso_comp {X S R : Scheme.{u}}
    (f : X ⟶ S) (g : S ⟶ R)
    [∀ x : X, Invertible (ℓ : X.residueField x)]
    [∀ x : S, Invertible (ℓ : S.residueField x)]
    [∀ x : R, Invertible (ℓ : R.residueField x)] :
    (modulePullbackDerivedCompositor (Profinite.padicIntegersRingObj ℓ E.val) f g).hom.app
        ((shiftFunctor (DerivedCategory (Modules (Profinite.padicIntegersRingObj ℓ E.val) R))
          (2 : ℤ)).obj
          ((DerivedCategory.singleFunctor
            (Modules (Profinite.padicIntegersRingObj ℓ E.val) R) 0).obj
              (spIntegralTwist R ℓ E))) ≫
      (moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val) f).map
        (integralShiftedTwistPullIso ℓ E g).hom ≫ (integralShiftedTwistPullIso ℓ E f).hom =
      (integralShiftedTwistPullIso ℓ E (f ≫ g)).hom := by
  let hc : NatTrans.CommShift (modulePullbackDerivedCompositor
      (Profinite.padicIntegersRingObj ℓ E.val) f g).hom ℤ :=
    nativeCompositor_sourceShift (Profinite.padicIntegersRingObj ℓ E.val) f g
  have h := shifted_comparison_comp _ _ _
    (modulePullbackDerivedCompositor (Profinite.padicIntegersRingObj ℓ E.val) f g) _ _ _
    (integralDerivedLine ℓ E g) (integralDerivedLine ℓ E f) (integralDerivedLine ℓ E (f ≫ g))
    (integralDerivedLine_comp ℓ E f g) (2 : ℤ)
  simpa only [integralShiftedTwistPullIso_eq ℓ E g, integralShiftedTwistPullIso_eq ℓ E f,
    integralShiftedTwistPullIso_eq ℓ E (f ≫ g), Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc] using h

private theorem integralShiftedTwistPullIso_congr {X S : Scheme.{u}} (f g : X ⟶ S) (h : f = g)
    [∀ x : X, Invertible (ℓ : X.residueField x)]
    [∀ x : S, Invertible (ℓ : S.residueField x)] :
    (integralShiftedTwistPullIso ℓ E f).hom =
      eqToHom (congrArg (fun k ↦
        (moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val) k).obj
          (((DerivedCategory.singleFunctor _ 0).obj (spIntegralTwist S ℓ E)) ⟦(2 : ℤ)⟧)) h) ≫
        (integralShiftedTwistPullIso ℓ E g).hom := by
  subst g
  simp only [eqToHom_refl, Category.id_comp]

attribute [local irreducible] integralShiftedTwistPullIso

/-- The section calculation for an arbitrary coefficient ring and an arbitrary compatible
family of comparisons, before specializing to the integral Tate line. -/
private theorem section_of_comp
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (Y : Scheme.{u}) (f : diagonalSurface Y ⟶ ProjectiveLine Y)
    (h : diagonalImmersion Y ≫ f = 𝟙 (ProjectiveLine Y))
    (B : DerivedCategory (Modules Λ (ProjectiveLine Y)))
    (B' : DerivedCategory (Modules Λ (diagonalSurface Y)))
    (e : ∀ g : ProjectiveLine Y ⟶ ProjectiveLine Y, (moduleObjectDerivedPullback Λ g).obj B ≅ B)
    (eF : (moduleObjectDerivedPullback Λ f).obj B ≅ B')
    (eD : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).obj B' ≅ B)
    (h₁₁ : (modulePullbackDerivedCompositor Λ (𝟙 (ProjectiveLine Y)) (𝟙 _)).hom.app B ≫
      (moduleObjectDerivedPullback Λ (𝟙 (ProjectiveLine Y))).map (e (𝟙 _)).hom ≫
        (e (𝟙 _)).hom = (e (𝟙 _ ≫ 𝟙 _)).hom)
    (hDF : (modulePullbackDerivedCompositor Λ (diagonalImmersion Y) f).hom.app B ≫
      (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).map eF.hom ≫ eD.hom =
        (e (diagonalImmersion Y ≫ f)).hom) :
    (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).map eF.hom ≫ eD.hom =
      (pullSectionIso Λ Y f h).hom.app B := by
  let P := ProjectiveLine Y
  have hcongr : ∀ (g g' : P ⟶ P) (hg : g = g'), (e g).hom =
      eqToHom (congrArg (fun k ↦ (moduleObjectDerivedPullback Λ k).obj B) hg) ≫ (e g').hom := by
    intro g g' hg
    subst hg
    simp only [eqToHom_refl, Category.id_comp]
  have hi : (e (𝟙 P)).hom = (nativeIdentity Λ P).hom.app B := by
    let F := moduleObjectDerivedPullback Λ (𝟙 P)
    have hf : F.Faithful := Functor.Faithful.of_iso (nativeIdentity Λ P).symm
    apply F.map_injective
    apply (cancel_epi ((modulePullbackDerivedCompositor Λ (𝟙 P) (𝟙 P)).hom.app B)).mp
    have hc := h₁₁
    have hu := leftDerivedUpperStarComp_id_right_app Λ (𝟙 P) B
    rw [hcongr ((𝟙 P) ≫ 𝟙 P) (𝟙 P) (Category.id_comp _)] at hc
    have hh :
        (modulePullbackDerivedCompositor Λ (𝟙 P) (𝟙 P)).hom.app B ≫ F.map (e (𝟙 P)).hom =
        eqToHom (by rw [Category.id_comp]) := by
      apply (cancel_mono (e (𝟙 P)).hom).mp
      simpa only [Category.assoc] using hc
    exact hh.trans hu.symm
  have hc := hDF
  rw [hcongr (diagonalImmersion Y ≫ f) (𝟙 P) h, hi] at hc
  apply (cancel_epi
    ((modulePullbackDerivedCompositor Λ (diagonalImmersion Y) f).hom.app B)).mp
  rw [hc]
  simp only [pullSectionIso_eq, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    nativeIdentity, modulePullbackDerivedCompositor]
  erw [Iso.hom_inv_id_app_assoc]
  conv_rhs => erw [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  rfl

/-- Pulling the shifted integral Tate comparison along a retraction of the diagonal back to
the diagonal gives the canonical section. -/
theorem integralShiftedTwistPullIso_section
    (Y : Scheme.{u})
    [∀ x : ProjectiveLine Y, Invertible (ℓ : (ProjectiveLine Y).residueField x)]
    [∀ x : diagonalSurface Y, Invertible (ℓ : (diagonalSurface Y).residueField x)]
    (f : diagonalSurface Y ⟶ ProjectiveLine Y)
    (h : diagonalImmersion Y ≫ f = 𝟙 (ProjectiveLine Y)) :
    (moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
        (diagonalImmersion Y)).map (integralShiftedTwistPullIso ℓ E f).hom ≫
      (integralShiftedTwistPullIso ℓ E (diagonalImmersion Y)).hom =
      (pullSectionIso (Profinite.padicIntegersRingObj ℓ E.val) Y f h).hom.app
        (((DerivedCategory.singleFunctor (Modules (Profinite.padicIntegersRingObj ℓ E.val)
          (ProjectiveLine Y)) 0).obj (spIntegralTwist (ProjectiveLine Y) ℓ E)) ⟦(2 : ℤ)⟧) :=
  section_of_comp _ Y f h _ _ (fun g ↦ integralShiftedTwistPullIso ℓ E g)
    (integralShiftedTwistPullIso ℓ E f) (integralShiftedTwistPullIso ℓ E (diagonalImmersion Y))
    (integralShiftedTwistPullIso_comp ℓ E _ _)
    (integralShiftedTwistPullIso_comp ℓ E (diagonalImmersion Y) f)

end AlgebraicGeometry.ProEtale.CondensedRing.IntegralRestriction
