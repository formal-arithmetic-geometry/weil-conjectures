/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelDerivedPullback
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationResolving
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersPullback
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelSquareDiagramChase

/-!
# Pullbacks of realization representatives

The pullback of a realization representative is a realization representative
(`realizationRepresentatives_upperStar`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme WeilConjectures.SemilinearSections

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The pullback of a realization representative is a realization representative, as soon as the
constant-ring pullback preserves K-flat complexes with flat terms. -/
theorem realizationRepresentatives_upperStar
    (hk : ∀ P : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology Y)
        (proEtaleConstantRing Y A)) ℤ,
      CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
        (J := ProEt.topology Y) (R := proEtaleConstantRing Y A) P →
      flatTerms.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A) P →
      CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
        (J := ProEt.topology X) (R := proEtaleConstantRing X A)
        (((proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ)).obj P))
    {P : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} A))) ℤ}
    (hP : realizationRepresentatives Y A P) :
    realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj P) := by
  have e : ((proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ)).obj
      (((finiteCoefficientIntrinsicRealization Y A).mapHomologicalComplex (.up ℤ)).obj P) ≅
      ((finiteCoefficientIntrinsicRealization X A).mapHomologicalComplex (.up ℤ)).obj
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
          (.up ℤ)).obj P) :=
    (NatIso.mapHomologicalComplex (pullbackRealizationIso A f) (.up ℤ)).app P
  have h1 := hk _ hP.1 hP.2
  have h2 : flatTerms.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A)
      (((proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ)).obj
        (((finiteCoefficientIntrinsicRealization Y A).mapHomologicalComplex (.up ℤ)).obj P)) :=
    fun n ↦ isFlatOnSite_constantRingPullback A f _ (hP.2 n)
  exact ⟨isKFlatIndependentCoefficients_of_iso e h1, flatTerms_of_iso e h2⟩

end AlgebraicGeometry.ProEtale.SpTowerProjection
