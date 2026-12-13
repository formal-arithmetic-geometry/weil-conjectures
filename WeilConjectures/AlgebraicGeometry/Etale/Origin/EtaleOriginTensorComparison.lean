/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleFiniteModuleIntrinsicComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerCompactSupportProjectionFormulaCore
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationDerivedTensor
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonMonoidal

/-!
# The étale to pro-étale comparison and derived tensor products

Let `A` be a finite commutative ring and `C = finiteCoefficientIntrinsicDerivedComparison X A`
the comparison from the étale derived category with coefficients `ULift A` to the derived
category of modules over the pro-étale constant ring sheaf. By definition `C` is the derived
functor of `ν^*` followed by the intrinsic realization. The first carries the étale derived
tensor product to the pro-étale one since `ν^*` is strong monoidal; the second carries the
pro-étale derived tensor product to any tensor structure with K-flat total tensor models
(`AlgebraicGeometry.ProEtale.exists_realizationDerivedTensorIso`).

## Main statements

* `AlgebraicGeometry.ProEtale.derivedTensorCompMapDerivedCategoryComparisonUpperStarIso`: the
  isomorphism `D(ν^*)(K ⊗ᴸ M) ≅ D(ν^*) K ⊗ᴸ D(ν^*) M` of bifunctors.
* `AlgebraicGeometry.ProEtale.nonempty_finiteCoefficientIntrinsicDerivedComparisonTensorIso`:
  `C(K ⊗ᴸ M) ≅ C K ⊗ C M` naturally in both variables, for a closed tensor structure with
  K-flat total tensor models.
* `SpTowerProjection.nonempty_finiteCoefficientIntrinsicDerivedComparisonLevelTensorIso`:
  the special case of the level tensor product of the tower calculus.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u) [CommRing A] (X : Scheme.{u})

/-- The derived comparison pullback `D(ν^*)` carries the étale derived tensor product to the
pro-étale derived tensor product, as an isomorphism of bifunctors: this is the derived tensor
comparison `CategoryTheory.Functor.leftDerivedTensorComparison` of the strong monoidal functor
`ν^*`, transported along `LF ≅ D(F)`. -/
def derivedTensorCompMapDerivedCategoryComparisonUpperStarIso :
    (Functor.postcompose₂.obj D(ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)])).obj
        (Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} A)) X) ≅
      (((Functor.whiskeringLeft₂ _).obj D(ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)])).obj
        D(ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)])).obj
          (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} A)) X) :=
  (Functor.postcompose₂.mapIso
      (ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)]).leftDerivedFunctorIsoMapDerivedCategory.symm
      ).app _ ≪≫
    asIso (ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)]).leftDerivedTensorComparison ≪≫
    (((Functor.whiskeringLeft₂ _).mapIso
      (ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)]).leftDerivedFunctorIsoMapDerivedCategory).app
        _).app _ ≪≫
    (((Functor.whiskeringLeft₂ _).obj D(ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)])).mapIso
      (ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)]).leftDerivedFunctorIsoMapDerivedCategory).app _

/-- The uncurried form of `derivedTensorCompMapDerivedCategoryComparisonUpperStarIso`:
`D(ν^*)(K ⊗ᴸ M) ≅ D(ν^*) K ⊗ᴸ D(ν^*) M` as functors on pairs `(K, M)`. -/
def uncurryDerivedTensorCompMapDerivedCategoryComparisonUpperStarIso :
    Functor.uncurry.obj (Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} A)) X) ⋙
        D(ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)]) ≅
      (D(ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)]).prod
        D(ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)])) ⋙
          Functor.uncurry.obj (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} A)) X) :=
  NatIso.ofComponents (G := Functor.uncurry.obj ((Functor.postcompose₂.obj _).obj _))
      (fun _ ↦ Iso.refl _) (fun _ ↦ by simp [Functor.uncurry]) ≪≫
    Functor.uncurry.mapIso (derivedTensorCompMapDerivedCategoryComparisonUpperStarIso A X) ≪≫
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp [Functor.uncurry])

/-- **The comparison carries the étale derived tensor product to a tensor product.** For a
closed tensor structure `CS` with K-flat total tensor models `TB` on modules over the pro-étale
constant ring sheaf, the comparison `C` from the étale derived category with coefficients
`ULift A` to the pro-étale derived category satisfies `C(K ⊗ᴸ M) ≅ C K ⊗ C M`, naturally in both
variables. -/
theorem nonempty_finiteCoefficientIntrinsicDerivedComparisonTensorIso [Finite A]
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology X)
      (proEtaleConstantRing X A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology X)
      (proEtaleConstantRing X A) CS) :
    Nonempty
      (Functor.uncurry.obj (Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} A)) X) ⋙
          finiteCoefficientIntrinsicDerivedComparison X A ≅
        (finiteCoefficientIntrinsicDerivedComparison X A).prod
          (finiteCoefficientIntrinsicDerivedComparison X A) ⋙ CS.tensor) := by
  obtain ⟨a, -⟩ := exists_realizationDerivedTensorIso X A CS TB
  let e := (Functor.mapDerivedCategoryCompIso (ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} A)])
    (sfIntrinsicModuleEquivalence X A).functor).symm
  exact ⟨Functor.isoWhiskerLeft _ e ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (uncurryDerivedTensorCompMapDerivedCategoryComparisonUpperStarIso A X)
      _ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ a ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (NatIso.prod e.symm e.symm) _⟩

namespace SpTowerProjection

open SpTowerShriek

/-- **The comparison carries the étale derived tensor product to the level tensor product.**
At level `n` of the tower calculus, `C(K ⊗ᴸ M) ≅ C K ⊗ₙ C M` naturally in both variables, where
`C` is the comparison with coefficients `R l E n` and `⊗ₙ` is `levelTensor l E b T n`. -/
theorem nonempty_finiteCoefficientIntrinsicDerivedComparisonLevelTensorIso
    (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
    [FiniteDimensional (Padic l) E] (b : Base l E) (T : Scheme.{u}) (n : ℕ) :
    Nonempty
      (Functor.uncurry.obj
          (Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) T) ⋙
          finiteCoefficientIntrinsicDerivedComparison T (R l E n) ≅
        (finiteCoefficientIntrinsicDerivedComparison T (R l E n)).prod
          (finiteCoefficientIntrinsicDerivedComparison T (R l E n)) ⋙
            levelTensor l E b T n) :=
  nonempty_finiteCoefficientIntrinsicDerivedComparisonTensorIso _ T _
    ((b.calculus T).levelTensorModels n)

end SpTowerProjection

end AlgebraicGeometry.ProEtale
