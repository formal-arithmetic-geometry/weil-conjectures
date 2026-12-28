/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTensorTwistComparisonPieces
public import WeilConjectures.CategoryTheory.Functor.TwistComparisonAssembly

/-!
# The parts of the level twist comparison as parts of the generic twist comparison

Let `C` be the comparison from étale complexes with coefficients `Λ = O_E/ℓ^{n+1}` on a scheme `T`
to the level `n` derived category, `L` a flat étale sheaf and `eK : K ≅ L[2]`. We write the
parts of the level twist comparison `levelTensorTwistComparison` and of `comparisonShiftSingleIso`
through the pieces of the generic twist comparison at the coefficients `O_E/ℓ^{n+1}`.

## Main statements

* `SpTowerCalculus.comparison_map_tensorLeftIsoShift_hom_app`: `C` applied to
  `tensorLeftIsoShift` is the étale part of the generic twist comparison.
* `SpTowerCalculus.levelTensorShiftComparison_hom_app_comp_levelTwistShiftIsoTensor_hom_app`:
  `levelTensorShiftComparison` followed by the level twist-shift constraint is the commutation of
  `C` with the shift followed by the pro-étale part `comparisonTwistShiftHom₂`.
* `SpTowerCalculus.comparisonShiftSingleIso_hom_eq`: `comparisonShiftSingleIso` through the
  generic pieces.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [local instance] _root_.DerivedCategory.braidedCategory'

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} 𝚲

set_option hygiene false in
/-- The comparison `C` at the level `n` coefficients. -/
local notation "𝐂ₙ" => finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)

set_option hygiene false in
/-- The realization `Φ` at the level `n` coefficients. -/
local notation "𝚽ₙ" => finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n)

variable (n : ℕ) {T : Scheme.{u}}
  (K N : FiniteCoefficientEtaleDerivedCategory T 𝚲) (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
  (eK : K ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)

/-- The components of `tensorLeftIsoShift`. -/
theorem tensorLeftIsoShift_hom_app :
    (tensorLeftIsoShift l E n K Lsh eK).hom.app N =
      ((Etale.derivedTensor 𝐌ₙ T).map eK.hom).app N ≫
        (Etale.derivedTensorRightIsoObj 𝚲 T
          (((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)).inv.app N ≫
        (Etale.derivedTensorRightShiftIso 𝐌ₙ ((DerivedCategory.singleFunctor _ 0).obj Lsh)
          2).hom.app N :=
  rfl

/-- `C` applied to `tensorLeftIsoShift : K ⊗ᴸ N ≅ (N ⊗ᴸ L[0])⟦2⟧` is the étale part of the generic
twist comparison, before the commutation of `C` with the shift. -/
theorem comparison_map_tensorLeftIsoShift_hom_app :
    𝐂ₙ.map ((tensorLeftIsoShift l E n K Lsh eK).hom.app N) =
      comparisonTwistTensorHom T (SpTowerShriek.R l E n) Lsh K eK N ≫
        comparisonTwistBraidingHom T (SpTowerShriek.R l E n) Lsh N ≫
        comparisonTwistShiftRightHom T (SpTowerShriek.R l E n) Lsh N := by
  rw [tensorLeftIsoShift_hom_app, Functor.map_comp, Functor.map_comp,
    comparison_map_derivedTensor_map_app_eq, comparison_map_derivedTensorRightIsoObj_inv_app_eq,
    comparison_map_derivedTensorRightShiftIso_hom_app_eq]

/-- `comparisonShiftSingleIso : C K ≅ M[0]⟦2⟧` through the pieces of the generic twist
comparison. -/
theorem comparisonShiftSingleIso_hom_eq
    {M : proEtaleRingModules T (proEtaleConstantRing T (SpTowerShriek.R l E n))}
    (j : 𝚽ₙ.obj Lsh ≅ M) :
    (comparisonShiftSingleIso l E n K Lsh eK j).hom =
      𝐂ₙ.map eK.hom ≫
        comparisonCommShiftHom T (SpTowerShriek.R l E n)
          ((DerivedCategory.singleFunctor _ 0).obj Lsh) ≫
        comparisonSingleShiftHom T (SpTowerShriek.R l E n) Lsh M j := by
  rw [comparisonShiftSingleIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Functor.mapIso_hom, comparison_commShiftIso_hom_app_singleFunctor_eq,
    comparison_singleFunctor_shift_eq]

/-- `levelTensorShiftComparison` followed by the level twist-shift constraint is the commutation
of `C` with the shift followed by the pro-étale part `comparisonTwistShiftHom₂` of the generic
twist comparison. -/
theorem levelTensorShiftComparison_hom_app_comp_levelTwistShiftIsoTensor_hom_app
    [Finite (SpTowerShriek.R l E n)] (b : SpTowerShriek.Base l E) (hT : IsUnit (l : Γ(T, ⊤)))
    (cT : Chern l E T) (hL : ObjectProperty.flat Lsh)
    (j : 𝚽ₙ.obj Lsh ≅ (SpTowerShriek.ev l E T n).obj (lineModule l E cT)) :
    letI := (levelTwist_exact l E hT cT n).1
    letI := (levelTwist_exact l E hT cT n).2.1
    letI := (levelTwist_exact l E hT cT n).2.2
    letI : PreservesFiniteLimits (tensorRight Lsh) := hL.2.1
    letI : PreservesFiniteColimits (tensorRight Lsh) := hL.2.2
    (levelTensorShiftComparison l E n hT cT Lsh hL
        (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso T (SpTowerShriek.R l E n)
          Lsh _ j)).hom.app N ≫
      (levelTwistShiftIsoTensor l E b hT cT n).hom.app (𝐂ₙ.obj N) =
    comparisonCommShiftHom T (SpTowerShriek.R l E n)
        ((Etale.derivedTensorRight 𝐌ₙ T ((DerivedCategory.singleFunctor _ 0).obj Lsh)).obj N) ≫
      comparisonTwistShiftHom₂ T (SpTowerShriek.R l E n) ((b.calculus T).levelClosed n)
        ((b.calculus T).levelTensorModels n) Lsh hL
        ((SpTowerShriek.ev l E T n).obj (lineModule l E cT)) j N := by
  have := (levelTwist_exact l E hT cT n).1
  have := (levelTwist_exact l E hT cT n).2.1
  have := (levelTwist_exact l E hT cT n).2.2
  have : PreservesFiniteLimits (tensorRight Lsh) := hL.2.1
  have : PreservesFiniteColimits (tensorRight Lsh) := hL.2.2
  have h : (levelTensorShiftComparison l E n hT cT Lsh hL
      (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso T (SpTowerShriek.R l E n) Lsh
        ((SpTowerShriek.ev l E T n).obj (lineModule l E cT)) j)).hom.app N = _ :=
    Functor.associator_trans_isoWhiskerLeft_trans_isoWhiskerRight_hom_app _ _ _ _ _ _ _ N
  rw [h, comparison_commShiftIso_hom_app_derivedTensorRight_eq, Category.assoc,
    map_tensorIsoOfIso_hom_app_comp_levelTwistShiftIsoTensor_hom_app]

end AlgebraicGeometry.ProEtale.SpTowerCalculus
