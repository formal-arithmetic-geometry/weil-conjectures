/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTensorTwistComparisonCurried
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTwistComparisonCurried

/-!
# The pieces of the level twist comparison as pieces of the generic twist comparison

Let `C` be the comparison from étale complexes with coefficients `Λ = O_E/ℓ^{n+1}` on a scheme `T`
to the level `n` derived category. We identify the pieces of the level twist comparison
`levelTensorTwistComparison` (the comparison `C` applied to the pieces of `tensorLeftIsoShift`,
the commutation of `C` with the shift and with `single`, and the termwise descent of the canonical
comparison followed by the level twist-shift constraint) with the pieces
`comparisonTwistTensorHom`, `comparisonTwistBraidingHom`, `comparisonTwistShiftRightHom`,
`comparisonCommShiftHom`, `comparisonSingleShiftHom` and `comparisonTwistShiftHom₂` of the
generic twist comparison at the coefficients `O_E/ℓ^{n+1}`.

## Implementation notes

The level and the generic pieces are built from different instance paths for the coefficient
ring, so each identification is checked separately to keep the kernel checks small.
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

/-- The inverse of `Etale.derivedTensorRightIsoObj` is the inverse of the derived braiding. -/
theorem _root_.AlgebraicGeometry.Etale.derivedTensorRightIsoObj_inv_app (Λ : Type (u + 1))
    [CommRing Λ] (X : Scheme.{u})
    (N M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (Etale.derivedTensorRightIsoObj Λ X N).inv.app M =
      (((Etale.derivedTensorBraiding (ModuleCat.{u + 1} Λ) X).app M).app N).inv :=
  rfl

variable (n : ℕ) {T : Scheme.{u}}
  (K N : FiniteCoefficientEtaleDerivedCategory T 𝚲) (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
  (eK : K ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)

/-- `C` applied to `eK ⊗ᴸ N` is the tensor piece of the generic twist comparison. -/
theorem comparison_map_derivedTensor_map_app_eq :
    𝐂ₙ.map (((Etale.derivedTensor 𝐌ₙ T).map eK.hom).app N) =
      comparisonTwistTensorHom T (SpTowerShriek.R l E n) Lsh K eK N :=
  rfl

/-- `C` applied to the braiding `L[0]⟦2⟧ ⊗ᴸ N ≅ N ⊗ᴸ L[0]⟦2⟧` is the braiding piece of the generic
twist comparison. -/
theorem comparison_map_derivedTensorRightIsoObj_inv_app_eq :
    𝐂ₙ.map ((Etale.derivedTensorRightIsoObj 𝚲 T
        (((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)).inv.app N) =
      comparisonTwistBraidingHom T (SpTowerShriek.R l E n) Lsh N := by
  rw [Etale.derivedTensorRightIsoObj_inv_app]
  rfl

/-- `C` applied to the commutation of `N ⊗ᴸ -` with the shift is the shift piece of the generic
twist comparison. -/
theorem comparison_map_derivedTensorRightShiftIso_hom_app_eq :
    𝐂ₙ.map ((Etale.derivedTensorRightShiftIso 𝐌ₙ ((DerivedCategory.singleFunctor _ 0).obj Lsh)
        2).hom.app N) =
      comparisonTwistShiftRightHom T (SpTowerShriek.R l E n) Lsh N :=
  rfl

/-- The commutation of `C` with the shift at `N ⊗ᴸ L[0]` is the generic one. -/
theorem comparison_commShiftIso_hom_app_derivedTensorRight_eq :
    (𝚽ₙ.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
        ((Etale.derivedTensorRight 𝐌ₙ T ((DerivedCategory.singleFunctor _ 0).obj Lsh)).obj N) =
      comparisonCommShiftHom T (SpTowerShriek.R l E n)
        ((Etale.derivedTensorRight 𝐌ₙ T ((DerivedCategory.singleFunctor _ 0).obj Lsh)).obj N) :=
  rfl

/-- The commutation of `C` with the shift at `L[0]` is the generic one. -/
theorem comparison_commShiftIso_hom_app_singleFunctor_eq :
    (𝚽ₙ.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj Lsh) =
      comparisonCommShiftHom T (SpTowerShriek.R l E n)
        ((DerivedCategory.singleFunctor _ 0).obj Lsh) :=
  rfl

/-- The shifted commutation `C(L[0])⟦2⟧ ≅ M[0]⟦2⟧` of `C` with `single`, followed by `j`, is the
generic one. -/
theorem comparison_singleFunctor_shift_eq
    {M : proEtaleRingModules T (proEtaleConstantRing T (SpTowerShriek.R l E n))}
    (j : 𝚽ₙ.obj Lsh ≅ M) :
    (((𝚽ₙ.mapDerivedCategorySingleFunctor 0).app Lsh ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso j).hom)⟦(2 : ℤ)⟧' =
      comparisonSingleShiftHom T (SpTowerShriek.R l E n) Lsh M j :=
  rfl

/-- The shifted termwise descent of the canonical comparison of `j`, followed by the level
twist-shift constraint, is the pro-étale piece `comparisonTwistShiftHom₂` of the generic twist
comparison. -/
theorem map_tensorIsoOfIso_hom_app_comp_levelTwistShiftIsoTensor_hom_app
    [Finite (SpTowerShriek.R l E n)] (b : SpTowerShriek.Base l E) (hT : IsUnit (l : Γ(T, ⊤)))
    (cT : Chern l E T) (hL : ObjectProperty.flat Lsh)
    (j : 𝚽ₙ.obj Lsh ≅ (SpTowerShriek.ev l E T n).obj (lineModule l E cT)) :
    letI := (levelTwist_exact l E hT cT n).1
    letI := (levelTwist_exact l E hT cT n).2.1
    letI := (levelTwist_exact l E hT cT n).2.2
    letI : PreservesFiniteLimits (tensorRight Lsh) := hL.2.1
    letI : PreservesFiniteColimits (tensorRight Lsh) := hL.2.2
    ((finiteCoefficientIntrinsicDerivedComparisonTensorIsoOfIso T (SpTowerShriek.R l E n) Lsh hL _
        (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso T (SpTowerShriek.R l E n)
          Lsh _ j)).hom.app N)⟦(2 : ℤ)⟧' ≫
      (levelTwistShiftIsoTensor l E b hT cT n).hom.app (𝐂ₙ.obj N) =
    comparisonTwistShiftHom₂ T (SpTowerShriek.R l E n) ((b.calculus T).levelClosed n)
      ((b.calculus T).levelTensorModels n) Lsh hL
      ((SpTowerShriek.ev l E T n).obj (lineModule l E cT)) j N :=
  rfl

end AlgebraicGeometry.ProEtale.SpTowerCalculus
