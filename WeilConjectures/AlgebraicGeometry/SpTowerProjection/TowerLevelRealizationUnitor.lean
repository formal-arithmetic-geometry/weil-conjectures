/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationDerivedTensor
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitChainComp
public import WeilConjectures.CategoryTheory.Monoidal.UnitorTransport
public import WeilConjectures.Tactic.TransportExact
public import WeilConjectures.Algebra.Homology.Ringed.RingedDerivedTensorNativeSupplement
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTensorUnitLevelIso

/-!
# Normalized realization tensor identifications and the realized unit

Inputs for the comparison of the realization of the pro-étale left unitor with the level unit
constraint:

* `AlgebraicGeometry.ProEtale.RealizationTensorNormalized`: an identification of the realized
  pro-étale derived tensor product with a closed tensor structure is normalized by K-flat total
  tensor models if it is the localization of the total tensor comparison on realization
  representatives; such identifications exist (`exists_realizationTensorNormalized`).
* `AlgebraicGeometry.ProEtale.SpTowerProjection.realizationRepresentatives_of_iso`,
  `realizationRepresentatives_tensorUnit`: realization representatives from K-flat complexes of
  strict systems, and the unit complex.
* `AlgebraicGeometry.ProEtale.SpTowerProjection.realizationUnitIso`: the realization of the
  pro-étale unit is the level `n` evaluation of the coefficient unit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- An identification `a` of the realization of the pro-étale derived tensor product with a
closed tensor structure `CS` is *normalized* by K-flat total tensor models `TB` of `CS` if, on
pairs of realization representatives, it is the localization of the total tensor comparison of
the ordinary realization (as in `AlgebraicGeometry.ProEtale.exists_realizationDerivedTensorIso`). -/
def RealizationTensorNormalized
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS)
    (a : Functor.uncurry.obj
          (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) ⋙
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory) ⋙ CS.tensor) : Prop :=
  ∀ (X Y : CochainComplex
      (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hX : realizationRepresentatives T A X) (hY : realizationRepresentatives T A Y),
    (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
        ((realizationRepresentativesTensorIso T A).hom.app (⟨X, hX⟩, ⟨Y, hY⟩)) ≫
      a.hom.app (_root_.DerivedCategory.Q.obj X, _root_.DerivedCategory.Q.obj Y) ≫
      CS.tensor.map (Prod.mkHom
        ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app X)
        ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app Y)) ≫
      TB.comparison.inv.app (⟨_, hX.1⟩, ⟨_, hY.1⟩) ≫
      _root_.DerivedCategory.Q.map ((realizationTotalTensorIso T A).hom.app (X, Y)) =
    (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app
      ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
        (Sheaf (ProEt.topology T)
          (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
          (.up ℤ) (.up ℤ) (.up ℤ))).obj (X, Y))

/-- The identifications of `AlgebraicGeometry.ProEtale.exists_realizationDerivedTensorIso` are
normalized. -/
theorem exists_realizationTensorNormalized
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS) :
    ∃ a, RealizationTensorNormalized T A CS TB a :=
  exists_realizationDerivedTensorIso T A CS TB

namespace SpTowerProjection

open SpTowerShriek SpTowerClasses
open SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]

/-- A complex whose realization is isomorphic to the level `n` evaluation of a K-flat complex of
strict systems with flat terms is a realization representative. -/
theorem realizationRepresentatives_of_iso (b : Base l E) (T : Scheme.{u}) (n : ℕ)
    [Finite (R l E n)]
    (P : CochainComplex (Sheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))) ℤ)
    (P' : CochainComplex (S l E T) ℤ)
    (hP' : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := WeilConjectures.coefficientSequenceTopology (Scheme.ProEt.topology T))
      (R := systemRing l E T) P')
    (hP'f : WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (WeilConjectures.coefficientSequenceTopology (Scheme.ProEt.topology T)) (systemRing l E T) P')
    (g : ((finiteCoefficientIntrinsicRealization T (R l E n)).mapHomologicalComplex (.up ℤ)).obj P ≅
      ((ev l E T n).mapHomologicalComplex (.up ℤ)).obj P') :
    realizationRepresentatives T (R l E n) P :=
  ⟨isKFlatIndependentCoefficients_of_iso g.symm
      (((b.calculus T).tensorEvaluationModel n).kflat P' hP' hP'f),
    flatTerms_of_iso g.symm fun p ↦
      WeilConjectures.SemilinearSections.evaluation_preserves_flat.{u + 1, u, u + 1} _ _ _ n _
        (hP'f p)⟩

/-- The unit complex of pro-étale sheaves is a realization representative. -/
theorem realizationRepresentatives_tensorUnit (b : Base l E) (T : Scheme.{u}) (n : ℕ)
    [Finite (R l E n)] :
    realizationRepresentatives T (R l E n) (𝟙_ _) :=
  ⟨isKFlatIndependentCoefficients_of_iso (realizationTensorUnitChainIso l E T n).symm
      (((b.calculus T).tensorEvaluationModel n).kflat _ (unitComplex_isKFlat l E b T)
        (unitComplex_flatTerms l E T)),
    flatTerms_of_iso (realizationTensorUnitChainIso l E T n).symm fun p ↦
      WeilConjectures.SemilinearSections.evaluation_preserves_flat.{u + 1, u, u + 1} _ _ _ n _
        (unitComplex_flatTerms l E T p)⟩

/-- The realization of the pro-étale unit is the level `n` evaluation of the coefficient unit:
the unit comparison of the localization, the comparison of the realization with the
localization, `realizationTensorUnitChainIso` and `levelUnitIso`. -/
def realizationUnitIso (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)] :
    (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.obj (𝟙_ _) ≅
      (Ev l E T n).obj (unit T (Arings l E T)) :=
  haveI := RingedDerivedNative.localization_isIso_ε
    (A := Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))))
  (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.mapIso
      (asIso (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q)) ≪≫
    (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.app (𝟙_ _) ≪≫
    _root_.DerivedCategory.Q.mapIso (realizationTensorUnitChainIso l E T n) ≪≫
    (levelUnitIso l E T n).symm



theorem realizationUnitIso_hom (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)] :
    (realizationUnitIso l E T n).hom =
      (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
          (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q) ≫
        (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.hom.app
          (𝟙_ _) ≫
        _root_.DerivedCategory.Q.map (realizationTensorUnitChainIso l E T n).hom ≫
        (levelUnitIso l E T n).inv :=
  rfl


end SpTowerProjection

end AlgebraicGeometry.ProEtale
