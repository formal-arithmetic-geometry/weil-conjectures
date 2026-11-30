/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientReduction
public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonFinite
import all WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison

/-!
# Inverse image of derived reduction computed by a K-flat resolution

Source: Stacks Project, Tags 07A4 and 0B56.

Let `f : V → U` be a morphism of sites and `N` a K-flat resolution of `A/I^(n+1)` on `V`.
Then `f^* N` is a resolution of `A/I^(n+1)` on `U`, and inverse image commutes with
tensoring with `N`. Under the identifications of `Site.coefficientReductionIso` this
commutation is the canonical comparison between inverse image and derived reduction.

## Main definitions

- `Morphism.finiteTensorPullComparison`: the canonical comparison
  `f^*(K ⊗^L A/I^(n+1)) ≅ (f^* K) ⊗^L A/I^(n+1)`.
- `Morphism.quotientModulePullIso`: `f^* (A/I^(n+1)) ≅ A/I^(n+1)`.
- `Morphism.pullAugmentation`: the inverse image of an augmentation `N → A/I^(n+1)`.
- `Morphism.complexTensorPullIsoLeft`: `f^*(X ⊗ N) ≅ f^*X ⊗ f^*N`, natural in `X`.
- `Morphism.coefficientReductionPullIso`: inverse image commutes with tensoring with `N`.

## Main statements

- `Morphism.coefficientReductionIso_pull`: the two commutations agree.
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits TwoSquare

namespace CategoryTheory.AdicSites

variable {V U : Site.{u}} (f : Morphism V U) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)

/-- The canonical comparison `f^*(K ⊗^L A/I^(n+1)) ⟶ (f^* K) ⊗^L A/I^(n+1)` of derived
reductions, pasted from the finite inverse-image comparisons. -/
def Morphism.finiteTensorPullComparison :
    (V.finiteReduction A I n ⋙ V.finiteRestriction A I n) ⋙ f.pull A ⟶
      f.pull A ⋙ (U.finiteReduction A I n ⋙ U.finiteRestriction A I n) :=
  TwoSquare.mk _ _ _ _ (f.finitePullIso A I n).inv ≫ₕ
    TwoSquare.mk _ _ _ _ (f.finiteRestrictionPullIso A I n).hom

/-- The inverse image of the quotient `A/I^(n+1)` is the quotient `A/I^(n+1)`. -/
def Morphism.quotientModulePullIso :
    (f.modulePull A).obj (V.quotientModule A I n) ≅ U.quotientModule A I n :=
  sorry

/-- The inverse image `f^* N → A/I^(n+1)` of an augmentation `N → A/I^(n+1)`. -/
def Morphism.pullAugmentation (N : CochainComplex (V.modules A) ℤ)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (V.quotientModule A I n)) :
    ((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N ⟶
      (HomologicalComplex.single _ (.up ℤ) 0).obj (U.quotientModule A I n) :=
  sorry

instance Morphism.pullAugmentation_quasiIso (N : CochainComplex (V.modules A) ℤ)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (V.quotientModule A I n))
    [QuasiIso a] : QuasiIso (f.pullAugmentation A I n N a) := by
  sorry

/-- The total-complex comparison `f^*(X ⊗ N) ≅ f^*X ⊗ f^*N`, natural in the complex `X`. -/
def Morphism.complexTensorPullIsoLeft (N : CochainComplex (V.modules A) ℤ) :
    (V.tensor A).map₂CochainComplex.flip.obj N ⋙ (f.modulePull A).mapHomologicalComplex (.up ℤ) ≅
      (f.modulePull A).mapHomologicalComplex (.up ℤ) ⋙
        (U.tensor A).map₂CochainComplex.flip.obj
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) :=
  sorry

/-- On each summand `X^p ⊗ N^q` the total-complex comparison is the module comparison. -/
theorem Morphism.ι_complexTensorPullIsoLeft_hom (X N : CochainComplex (V.modules A) ℤ)
    (p q k : ℤ) (h : p + q = k) :
    (f.modulePull A).map (CochainComplex.ιMapBifunctor X N (V.tensor A) p q k h) ≫
        ((f.complexTensorPullIsoLeft A N).hom.app X).f k =
      (f.tensorPullIso A (X.X p) (N.X q)).hom ≫
        CochainComplex.ιMapBifunctor (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) (U.tensor A) p q k h := by
  sorry

/-- Inverse image commutes with the derived functor of tensoring with `N`. -/
def Morphism.coefficientReductionPullIso (N : CochainComplex (V.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (hN' : CochainComplex.IsKFlatIndependentCoefficients
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)) :
    V.coefficientReduction A N hN ⋙ f.pull A ≅
      f.pull A ⋙ U.coefficientReduction A (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)
        hN' :=
  sorry

/-- On complexes, the commutation of inverse image with tensoring with `N` is the
total-complex comparison. -/
theorem Morphism.coefficientReductionPullIso_hom_app (N : CochainComplex (V.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (hN' : CochainComplex.IsKFlatIndependentCoefficients
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N))
    (X : CochainComplex (V.modules A) ℤ) :
    (f.coefficientReductionPullIso A N hN hN').hom.app (DerivedCategory.Q.obj X) =
      (f.pull A).map ((V.coefficientReductionFactors A N hN).hom.app X) ≫
        (f.modulePull A).mapDerivedCategoryFactors.hom.app
          (((V.tensor A).map₂CochainComplex.flip.obj N).obj X) ≫
        DerivedCategory.Q.map ((f.complexTensorPullIsoLeft A N).hom.app X) ≫
        (U.coefficientReductionFactors A _ hN').inv.app
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X) ≫
        (U.coefficientReduction A _ hN').map
          ((f.modulePull A).mapDerivedCategoryFactors.inv.app X) := by
  sorry

/-- Under the identifications of `Site.coefficientReductionIso`, the commutation of inverse
image with tensoring with `N` is the canonical comparison of derived reductions. -/
theorem Morphism.coefficientReductionIso_pull (N : CochainComplex (V.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (hN' : CochainComplex.IsKFlatIndependentCoefficients
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N))
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (V.quotientModule A I n))
    [QuasiIso a] :
    Functor.whiskerRight (V.coefficientReductionIso A I n N hN a).hom (f.pull A) ≫
        f.finiteTensorPullComparison A I n =
      (f.coefficientReductionPullIso A N hN hN').hom ≫
        Functor.whiskerLeft (f.pull A)
          (U.coefficientReductionIso A I n _ hN' (f.pullAugmentation A I n N a)).hom := by
  sorry

end CategoryTheory.AdicSites
