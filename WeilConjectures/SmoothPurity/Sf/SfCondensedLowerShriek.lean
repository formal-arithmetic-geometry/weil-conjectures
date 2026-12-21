/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SmoothPurity.Sf.SfCondensedComparison
public import WeilConjectures.SmoothPurity.Sf.SfCondensedRingCompatibility
public import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerShriek
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.BaseChange
public import WeilConjectures.CategoryTheory.InverseMateEquivalence
public import WeilConjectures.AlgebraicGeometry.ProEtaleOperationsCanonicalAdjunction
public import WeilConjectures.AlgebraicGeometry.Projection.ProjectionCompactification
import all WeilConjectures.AlgebraicGeometry.UnboundedAbelianExchangeComparison

/-!
# The condensed and the completed lower shriek agree

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ`. The identification
`condensedIntegralModuleEquivalence` of condensed `𝒪_E`-modules on `X_proét` with modules over
the completed ring `lim_n 𝒪_E/ϖ^{n+1}` commutes with the operations used to build the lower
shriek: direct image, inverse image and extension by zero along an open immersion, and the
derived direct image. Hence, for a compactification `c` of `f : X ⟶ Y`, the condensed lower
shriek `Rf_!(c)⟦𝒪_E⟧` and the lower shriek `PurCompactSupport.image` of the completed model agree
under `condensedIntegralDerivedEquivalence` (`condensedIntegralDerivedLowerShriekIso`).

## Main definitions

* `AlgebraicGeometry.ProEtale.condensedIntegralModuleEquivalenceLowerStarIso`: the direct images.
* `AlgebraicGeometry.ProEtale.condensedIntegralModuleEquivalenceOpenExtensionIso`: extension by
  zero.
* `AlgebraicGeometry.ProEtale.condensedIntegralDerivedLowerStarIso`: the derived direct images.
* `AlgebraicGeometry.ProEtale.condensedIntegralDerivedLowerShriekIso`: the lower shrieks.

## Implementation details

On direct images, the comparison is the identity on sections: the section-ring maps agree by
`integralSectionRingIso_inv_comp_coefficientMap`. The comparisons for inverse images and for
extension by zero are the conjugates of the previous ones along the adjunctions
`f^* ⊣ f_*` and `j_! ⊣ j^*`. The derived direct images are compared by the base change morphism
`Functor.rightDerivedFunctorBaseChange`, which is invertible since an equivalence preserves
K-injective complexes.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open WeilConjectures

section IntegralSection

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra ℚ_[l] E]
  [FiniteDimensional ℚ_[l] E] {U V : Scheme.{u}} (g : U ⟶ V)

/-- The integral section functor commutes with direct images. -/
noncomputable def integralSectionFunctorLowerStarIso :
    CondensedRing.lowerStar (DerivedNakayama.integerRing l E) g ⋙ integralSectionFunctor l E V ≅
      integralSectionFunctor l E U ⋙
        Scheme.proEtaleRingModuleDirectImage g (completedIntegralCommRingSheafUnrestricted l E V)
          (completedIntegralCommRingSheafUnrestricted l E U)
            ((PurCompactSupport.completed l E).pull g) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (InternalModuleOperations.lowerComparison _ g) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (SheafOfModules.pushforwardRestrictScalarsNatIso _ _ _ _
      (integralSectionRingIso_inv_comp_coefficientMap l E g)) ≪≫
    (Functor.associator _ _ _).symm

end IntegralSection

section Condensed

variable (ℓ : ℕ) [Fact ℓ.Prime] (E' : PadicAlgCl.FiniteIntermediateField ℓ)
  [FiniteDimensional ℚ_[ℓ] (ULift.{u} E'.val)] {U V : Scheme.{u}} (g : U ⟶ V)

/-- The identification of the condensed and the completed models of `𝒪_E`-modules commutes with
direct images. -/
noncomputable def condensedIntegralModuleEquivalenceLowerStarIso :
    CondensedRing.lowerStar (Profinite.padicIntegersRingObj.{u} ℓ E'.val) g ⋙
        (condensedIntegralModuleEquivalence ℓ E' V).functor ≅
      (condensedIntegralModuleEquivalence ℓ E' U).functor ⋙
        Scheme.proEtaleRingModuleDirectImage g
          (completedIntegralCommRingSheafUnrestricted ℓ (ULift.{u} E'.val) V)
          (completedIntegralCommRingSheafUnrestricted ℓ (ULift.{u} E'.val) U)
            ((PurCompactSupport.completed ℓ (ULift.{u} E'.val)).pull g) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (CondensedRing.comapLowerStarIso
      (padicIntegersRingObjMonIso.{u} ℓ E').inv.hom g) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (CondensedRing.comapLowerStarIso
        (IntegralConstantModel.pointComparison ℓ (ULift.{u} E'.val)).hom.hom g) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (integralSectionFunctorLowerStarIso ℓ (ULift.{u} E'.val) g) ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm

/-- The identification of the condensed and the completed models of `𝒪_E`-modules commutes with
inverse images. -/
noncomputable def condensedIntegralModuleEquivalenceUpperStarIso :
    (condensedIntegralModuleEquivalence ℓ E' V).functor ⋙
        Scheme.proEtaleRingModulePullback g
          (completedIntegralCommRingSheafUnrestricted ℓ (ULift.{u} E'.val) V)
          (completedIntegralCommRingSheafUnrestricted ℓ (ULift.{u} E'.val) U)
            ((PurCompactSupport.completed ℓ (ULift.{u} E'.val)).pull g) ≅
      CondensedRing.upperStar (Profinite.padicIntegersRingObj.{u} ℓ E'.val) g ⋙
        (condensedIntegralModuleEquivalence ℓ E' U).functor :=
  let adj₁ := CondensedRing.upperStarLowerStarAdjunction
    (Profinite.padicIntegersRingObj.{u} ℓ E'.val) g
  let adj₂ := Scheme.proEtaleRingModuleAdjunction g
    (completedIntegralCommRingSheafUnrestricted ℓ (ULift.{u} E'.val) V)
    (completedIntegralCommRingSheafUnrestricted ℓ (ULift.{u} E'.val) U)
      ((PurCompactSupport.completed ℓ (ULift.{u} E'.val)).pull g)
  let β := condensedIntegralModuleEquivalenceLowerStarIso ℓ E' g
  have := isIso_inverseMate_of_equivalences adj₁ adj₂ β
  asIso ((mateEquiv adj₁ adj₂).symm β.hom)

/-- The identification of the condensed and the completed models of `𝒪_E`-modules commutes with
extension by zero along an open immersion. -/
noncomputable def condensedIntegralModuleEquivalenceOpenExtensionIso (j : U ⟶ V)
    [IsOpenImmersion j] :
    (condensedIntegralModuleEquivalence ℓ E' U).functor ⋙
        PurCompactSupport.openExtension (PurCompactSupport.completed ℓ (ULift.{u} E'.val)) j ≅
      CondensedRing.openImmersionLowerShriek (Profinite.padicIntegersRingObj.{u} ℓ E'.val) j ⋙
        (condensedIntegralModuleEquivalence ℓ E' V).functor :=
  let adj₁ := CondensedRing.openImmersionLowerShriekUpperStarAdjunction
    (Profinite.padicIntegersRingObj.{u} ℓ E'.val) j
  let adj₂ := Adjunction.ofIsRightAdjoint (Scheme.proEtaleRingModulePullback j
      (completedIntegralCommRingSheafUnrestricted ℓ (ULift.{u} E'.val) V)
      (completedIntegralCommRingSheafUnrestricted ℓ (ULift.{u} E'.val) U)
        ((PurCompactSupport.completed ℓ (ULift.{u} E'.val)).pull j))
  let β := (condensedIntegralModuleEquivalenceUpperStarIso ℓ E' j).symm
  have := isIso_inverseMate_of_equivalences adj₁ adj₂ β
  asIso ((mateEquiv adj₁ adj₂).symm β.hom)

/-- The base change morphism between the derived direct images of the condensed and the
completed models is invertible: the identification of the two models preserves K-injective
complexes. -/
theorem isIso_rightDerivedFunctorBaseChange_condensedIntegralModuleEquivalenceLowerStarIso :
    IsIso (Functor.rightDerivedFunctorBaseChange
      (condensedIntegralModuleEquivalenceLowerStarIso ℓ E' g).hom) := by
  apply Etale.derivedSquare_isIso
  intro K _
  change IsIso (Functor.rightDerivedFunctorUnit _ |>.app ((HomotopyCategory.quotient _ _).obj
    (((condensedIntegralModuleEquivalence ℓ E' U).functor.mapHomologicalComplex _).obj K)))
  infer_instance

/-- The derived direct image commutes with the identification of the condensed and completed
models. -/
noncomputable def condensedIntegralDerivedLowerStarIso :
    (CondensedRing.lowerStar (Profinite.padicIntegersRingObj.{u} ℓ E'.val) g).rightDerivedFunctor ⋙
        (condensedIntegralDerivedEquivalence ℓ E' V).functor ≅
      (condensedIntegralDerivedEquivalence ℓ E' U).functor ⋙
        Scheme.proEtaleRingDerivedDirectImage g
          (completedIntegralCommRingSheafUnrestricted ℓ (ULift.{u} E'.val) V)
          (completedIntegralCommRingSheafUnrestricted ℓ (ULift.{u} E'.val) U)
            ((PurCompactSupport.completed ℓ (ULift.{u} E'.val)).pull g) :=
  have := isIso_rightDerivedFunctorBaseChange_condensedIntegralModuleEquivalenceLowerStarIso ℓ E' g
  asIso (Functor.rightDerivedFunctorBaseChange
    (condensedIntegralModuleEquivalenceLowerStarIso ℓ E' g).hom)

/-- Extension by zero on derived categories commutes with the identification of the condensed
and completed models. -/
noncomputable def condensedIntegralDerivedOpenExtensionIso (j : U ⟶ V) [IsOpenImmersion j] :
    (CondensedRing.openImmersionLowerShriek (Profinite.padicIntegersRingObj.{u} ℓ E'.val)
        j).mapDerivedCategory ⋙ (condensedIntegralDerivedEquivalence ℓ E' V).functor ≅
      (condensedIntegralDerivedEquivalence ℓ E' U).functor ⋙
        (PurCompactSupport.openExtension (PurCompactSupport.completed ℓ (ULift.{u} E'.val))
          j).mapDerivedCategory :=
  Functor.mapDerivedCategorySquareIso
    (condensedIntegralModuleEquivalenceOpenExtensionIso ℓ E' j).symm

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

/-- The condensed lower shriek `Rf_!(c)⟦𝒪_E⟧` and the lower shriek of the completed model agree
under the identification `condensedIntegralDerivedEquivalence`. -/
noncomputable def condensedIntegralDerivedLowerShriekIso :
    CondensedRing.rightDerivedLowerShriekOfCompactification
        (Profinite.padicIntegersRingObj.{u} ℓ E'.val) c ⋙
        (condensedIntegralDerivedEquivalence ℓ E' Y).functor ≅
      (condensedIntegralDerivedEquivalence ℓ E' X).functor ⋙
        PurCompactSupport.image (PurCompactSupport.completed ℓ (ULift.{u} E'.val)) c :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (condensedIntegralDerivedLowerStarIso ℓ E' c.g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (condensedIntegralDerivedOpenExtensionIso ℓ E' c.i) _ ≪≫
    Functor.associator _ _ _

end Condensed

end AlgebraicGeometry.ProEtale
