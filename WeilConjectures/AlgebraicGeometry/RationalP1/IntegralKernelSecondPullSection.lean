/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Homology.Localization
import all Mathlib.Algebra.Homology.Localization
public import WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondPullComparison
public import WeilConjectures.AlgebraicGeometry.RationalP1.Projective.ProjectivePullSectionCompatibility
public import WeilConjectures.AlgebraicGeometry.RationalP1.Projective.ProjectiveDiagonalPullback
public import WeilConjectures.AlgebraicGeometry.RationalP1.PullSectionTransport
import all WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondPullSectionTransportData
import all WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondPullSectionCoreConjugate
import all WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondDiagonalInsertionFactor

/-! # The second pullback comparison of the projective-line kernel for arbitrary coefficients

For condensed coefficients `Λ`, a family of modules `L` and comparisons `e₁`, `e₂` of the two
pulled-back shifted lines on `ℙ¹_Y ×_Y ℙ¹_Y`, we define the comparison between the two
pullbacks of `q^*K ⊗ L[2]` and the forward second projection. If both comparisons restrict
along the diagonal to the canonical section, the pullback comparison is compatible with the
diagonal, and the second diagonal insertion factors through the forward projection.

## Implementation details

The proofs instantiate the generic calculations used for the rational coefficients
(`second_pull_section`, `second_diagonal_insertion_factor`) with arbitrary line comparisons.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.RationalP1
open DiagonalCoefficients CondensedRing

attribute [local irreducible] twist firstProjection secondProjection square
attribute [local irreducible] moduleObjectDerivedPullback moduleObjectDerivedPushforward

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u}) (L : ∀ X : Scheme.{u}, Modules Λ X)

/-- The comparison `p₁^*(q^*K ⊗ L[2]) ≅ p₂^*(q^*K ⊗ L[2])` built from the two given
comparisons of the pulled-back shifted lines and the canonical square comparison. -/
@[irreducible]
def integralKernelSecondPullComparison
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (e₂ : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (K : DerivedCategory (Modules Λ Y)) :
    (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) ≅
    (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) :=
  pullTwistIso Λ (firstProjection Y) _ _ e₁
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K) ≪≫
    (twist Λ (diagonalSurface Y) (L (diagonalSurface Y))).mapIso
      ((ambientPullbackComparison Λ (square Y)).symm.app K) ≪≫
    (pullTwistIso Λ (secondProjection Y) _ _ e₂
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)).symm

/-- The defining formula of `integralKernelSecondPullComparison`. -/
theorem integralKernelSecondPullComparison_eq
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (e₂ : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (K : DerivedCategory (Modules Λ Y)) :
    integralKernelSecondPullComparison Λ Y L e₁ e₂ K =
      pullTwistIso Λ (firstProjection Y) _ _ e₁
          ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K) ≪≫
        (twist Λ (diagonalSurface Y) (L (diagonalSurface Y))).mapIso
          ((ambientPullbackComparison Λ (square Y)).symm.app K) ≪≫
        (pullTwistIso Λ (secondProjection Y) _ _ e₂
          ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)).symm := by
  unfold integralKernelSecondPullComparison
  rfl

/-- The forward second projection of `q^*K ⊗ L[2]`, followed by the change from its
second to its first pullback. -/
@[irreducible]
def integralKernelSecondForwardProjection
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (e₂ : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (K : DerivedCategory (Modules Λ Y)) :
    ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) ⊗
      (moduleObjectDerivedPushforward Λ (secondProjection Y)).obj
        (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
          (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) ⟶
    (moduleObjectDerivedPushforward Λ (secondProjection Y)).obj
      ((twist Λ (diagonalSurface Y) (L (diagonalSurface Y))).obj
        ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj
          ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
            ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)))) :=
  projectionMap Λ (secondProjection Y) _ _ ≫
    (moduleObjectDerivedPushforward Λ (secondProjection Y)).map
      (tensorHom (integralKernelSecondPullComparison Λ Y L e₁ e₂ K).inv (𝟙 _) ≫
        (tensorShiftIso Λ (diagonalSurface Y) (L (diagonalSurface Y)) _).hom)

end AlgebraicGeometry.ProEtale.RationalP1

section NativeTensor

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

attribute [-instance] AlgebraicGeometry.ProEtale.RationalP1.internalMonoidal
  AlgebraicGeometry.ProEtale.RationalP1.internalTensorCommShift

namespace AlgebraicGeometry.ProEtale.RationalP1
open DiagonalCoefficients CondensedRing

attribute [local irreducible] twist firstProjection secondProjection square
attribute [local irreducible] moduleObjectDerivedPullback moduleObjectDerivedPushforward

-- The calculation below is elaborated with the native tensor instances of this section.
private theorem integralKernel_second_pull_section_transport_data
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u}) (L : ∀ X : Scheme.{u}, Modules Λ X)
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (e₂ : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (eD : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)
    (h₁ : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).map e₁.hom ≫ eD.hom =
      (pullSectionIso Λ Y (firstProjection Y)
        (by unfold firstProjection; exact pullback.diagonal_fst _)).hom.app
        (((DerivedCategory.singleFunctor _ 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))
    (h₂ : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).map e₂.hom ≫ eD.hom =
      (pullSectionIso Λ Y (secondProjection Y)
        (by unfold secondProjection; exact pullback.diagonal_snd _)).hom.app
        (((DerivedCategory.singleFunctor _ 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))
    (K : DerivedCategory (Modules Λ Y)) :
    ∃ _data : PullSectionTransportData
      (F₁ := moduleObjectDerivedPullback Λ (firstProjection Y))
      (F₂ := moduleObjectDerivedPullback Λ (secondProjection Y))
      (G := moduleObjectDerivedPullback Λ (diagonalImmersion Y))
      (s₁ := pullSectionIso Λ Y (firstProjection Y)
        (by unfold firstProjection; exact pullback.diagonal_fst _))
      (s₂ := pullSectionIso Λ Y (secondProjection Y)
        (by unfold secondProjection; exact pullback.diagonal_snd _))
      (T := twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y)))
      (U := twist Λ (diagonalSurface Y) (L (diagonalSurface Y)))
      (M := ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))
      (e₁ := pullTwistIso Λ (firstProjection Y) _ _ e₁
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))
      (e₂ := pullTwistIso Λ (secondProjection Y) _ _ e₂
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))
      (b := (ambientPullbackComparison Λ (square Y)).symm.app K), True := by
  let T := twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))
  let U := twist Λ (diagonalSurface Y) (L (diagonalSurface Y))
  let M := (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K
  let d (N : DerivedCategory (Modules Λ (diagonalSurface Y))) :=
    pullTwistIso Λ (diagonalImmersion Y) (L (diagonalSurface Y))
      (L (ProjectiveLine Y)) eD N
  exact pullSectionTransportData_of_hom T U M
    (pullTwistIso Λ (firstProjection Y) _ _ e₁ M)
    (pullTwistIso Λ (secondProjection Y) _ _ e₂ M)
    ((ambientPullbackComparison Λ (square Y)).symm.app K) d
    (pullTwist_section Λ Y (firstProjection Y) _ _ _ _ eD h₁ M)
    (pullTwist_section Λ Y (secondProjection Y) _ _ _ _ eD h₂ M)
    (pullTwist_naturality Λ (diagonalImmersion Y)
      (L (diagonalSurface Y)) (L (ProjectiveLine Y)) eD
      ((ambientPullbackComparison Λ (square Y)).symm.app K).inv)

end AlgebraicGeometry.ProEtale.RationalP1

end NativeTensor

namespace AlgebraicGeometry.ProEtale.RationalP1
open DiagonalCoefficients CondensedRing

attribute [local irreducible] twist firstProjection secondProjection square
attribute [local irreducible] moduleObjectDerivedPullback moduleObjectDerivedPushforward
attribute [local irreducible] projectionMap singleUnitIso

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u}) (L : ∀ X : Scheme.{u}, Modules Λ X)

/-- If both line comparisons restrict along the diagonal to the canonical section, the
pullback comparison of `q^*K ⊗ L[2]` restricts along the diagonal to the canonical section. -/
theorem integralKernelSecondPullComparison_section
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (e₂ : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (eD : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)
    (h₁ : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).map e₁.hom ≫ eD.hom =
      (pullSectionIso Λ Y (firstProjection Y)
        (by unfold firstProjection; exact pullback.diagonal_fst _)).hom.app
        (((DerivedCategory.singleFunctor _ 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))
    (h₂ : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).map e₂.hom ≫ eD.hom =
      (pullSectionIso Λ Y (secondProjection Y)
        (by unfold secondProjection; exact pullback.diagonal_snd _)).hom.app
        (((DerivedCategory.singleFunctor _ 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))
    (K : DerivedCategory (Modules Λ Y)) :
    PullSectionCompatibility
      (moduleObjectDerivedPullback Λ (firstProjection Y))
      (moduleObjectDerivedPullback Λ (secondProjection Y))
      (moduleObjectDerivedPullback Λ (diagonalImmersion Y))
      (pullSectionIso Λ Y (firstProjection Y)
        (by unfold firstProjection; exact pullback.diagonal_fst _))
      (pullSectionIso Λ Y (secondProjection Y)
        (by unfold secondProjection; exact pullback.diagonal_snd _))
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))
      (integralKernelSecondPullComparison Λ Y L e₁ e₂ K).inv := by
  obtain ⟨data, _⟩ :=
    integralKernel_second_pull_section_transport_data Λ Y L e₁ e₂ eD h₁ h₂ K
  have hcore : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).map
        ((ambientPullbackComparison Λ (square Y)).symm.app K).inv ≫
      (pullSectionIso Λ Y (firstProjection Y)
        (by unfold firstProjection; exact pullback.diagonal_fst _)).hom.app
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K) =
      (pullSectionIso Λ Y (secondProjection Y)
        (by unfold secondProjection; exact pullback.diagonal_snd _)).hom.app
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K) := by
    rw [projective_square Λ Y K]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  refine ⟨?_⟩
  rw [integralKernelSecondPullComparison_eq]
  exact pull_section_transport _ _ _ _ _ _ data hcore

attribute [local irreducible] supportedUnitIso pushSectionIso
attribute [local irreducible] tensorShiftIso diagonalClassMap

/-- The diagonal insertion of the second kernel factors through the forward second
projection of `q^*K ⊗ L[2]`, before any trace is applied. -/
theorem integralKernel_second_diagonal_insertion
    (d : Diagram Λ Y L)
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (e₂ : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (eD : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)
    (h₁ : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).map e₁.hom ≫ eD.hom =
      (pullSectionIso Λ Y (firstProjection Y)
        (by unfold firstProjection; exact pullback.diagonal_fst _)).hom.app
        (((DerivedCategory.singleFunctor _ 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))
    (h₂ : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).map e₂.hom ≫ eD.hom =
      (pullSectionIso Λ Y (secondProjection Y)
        (by unfold secondProjection; exact pullback.diagonal_snd _)).hom.app
        (((DerivedCategory.singleFunctor _ 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))
    (K : DerivedCategory (Modules Λ Y)) :
    (pushSectionIso Λ Y).hom.app
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) ≫
      (moduleObjectDerivedPushforward Λ (secondProjection Y)).map
        (diagonalClassMap Λ Y L d
          ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
            ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))) =
    (ρ_ ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))).inv ≫
      (((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) ◁
        ((singleUnitIso Λ (ProjectiveLine Y)).inv ≫
          d.support₂.hom ≫ d.R₂.R.map d.delta ≫
          (secondDiagramPushIso Λ Y L d).hom.app
            (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
              (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧))) ≫
      integralKernelSecondForwardProjection Λ Y L e₁ e₂ K := by
  unfold integralKernelSecondForwardProjection
  exact diagonal_insertion_from_section Λ Y L d
    ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))
    (integralKernelSecondPullComparison Λ Y L e₁ e₂ K).inv
    (integralKernelSecondPullComparison_section Λ Y L e₁ e₂ eD h₁ h₂ K)

end AlgebraicGeometry.ProEtale.RationalP1
