/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackComparison

/-!
# The termwise comparison `levelTensorShiftComparison` unfolded

The termwise comparison `levelTensorShiftComparison i : C((M ⊗ᴸ L)[2]) ≅ C(M)(1)[2]` given by an
underived comparison `i` is the commutation of `C` with the shift followed by the shift of the
identification of the derived tensor product with `L` with the termwise one and the derived square
of `i` (`levelTensorShiftComparison_eq`). This is kept apart from its consequences at objects, so
that the kernel unfolds `levelTensorShiftComparison` only once.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.derivedTensorRightSingleIso`: the identification
  `- ⊗ᴸ L[0] ≅ D(- ⊗ L)` for a flat sheaf `L`, spelled with `Etale.derivedTensorRight`.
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

-- As in `SmoothPurityProjectiveLineDiagonalUnitEtale`.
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

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] {T : Scheme.{u}}

/-- For a flat sheaf `L`, the derived tensor product `- ⊗ᴸ L[0]` is the functor induced by the
exact functor `- ⊗ L` (`DerivedCategory.tensorRightSingleFunctorIso`), spelled with
`Etale.derivedTensorRight`. -/
def derivedTensorRightSingleIso (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
    (hL : ObjectProperty.flat Lsh) :
    letI : PreservesFiniteLimits (tensorRight Lsh) := hL.2.1
    letI : PreservesFiniteColimits (tensorRight Lsh) := hL.2.2
    Etale.derivedTensorRight 𝐌ₙ T ((DerivedCategory.singleFunctor _ 0).obj Lsh) ≅
      (tensorRight Lsh).mapDerivedCategory :=
  have : PreservesFiniteLimits (tensorRight Lsh) := hL.2.1
  have : PreservesFiniteColimits (tensorRight Lsh) := hL.2.2
  DerivedCategory.tensorRightSingleFunctorIso Lsh hL

/-- `levelTensorShiftComparison` as the commutation of `C` with the shift followed by the shift of
the identification of the derived tensor product with the termwise one and the derived square
of `i`. -/
theorem levelTensorShiftComparison_eq (hT : IsUnit (l : Γ(T, ⊤))) (cT : Chern l E T)
    (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ) (hL : ObjectProperty.flat Lsh)
    (i : tensorRight Lsh ⋙ finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n) ⋙ levelTwist l E cT n) :
    letI := (levelTwist_exact l E hT cT n).1
    letI := (levelTwist_exact l E hT cT n).2.1
    letI := (levelTwist_exact l E hT cT n).2.2
    letI : PreservesFiniteLimits (tensorRight Lsh) := hL.2.1
    letI : PreservesFiniteColimits (tensorRight Lsh) := hL.2.2
    levelTensorShiftComparison l E n hT cT Lsh hL i =
      Functor.associator _ (shiftFunctor _ (2 : ℤ)) _ ≪≫
        Functor.isoWhiskerLeft _ ((finiteCoefficientIntrinsicComparison T
          (SpTowerShriek.R l E n)).mapDerivedCategory.commShiftIso (2 : ℤ)) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Functor.isoWhiskerRight (derivedTensorRightSingleIso l E n Lsh hL)
              (finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n)).mapDerivedCategory ≪≫
            Functor.mapDerivedCategoryCompIso _ _ ≪≫ Functor.mapDerivedCategoryNatIso i ≪≫
            (Functor.mapDerivedCategoryCompIso _ _).symm) (shiftFunctor _ (2 : ℤ)) ≪≫
        Functor.associator _ _ _ :=
  rfl

end AlgebraicGeometry.ProEtale.SpTowerCalculus
