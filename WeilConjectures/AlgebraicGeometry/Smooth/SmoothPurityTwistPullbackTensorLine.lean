/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackComparison
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.PullbackTensorLineShift

/-!
# The tensor comparison of the derived pullback and `tensorLeftIsoShift`

Let `g : T' ⟶ T` be a morphism of schemes, `L` an étale sheaf on `T` and `eN : N ≅ L[2]`, with
pullback `Lg^*N ≅ (g^*L)[2]`. Through the comparisons `tensorLeftIsoShift` of `eN` and
of its pullback, the tensor comparison `δ : Lg^*(N ⊗ᴸ M) ⟶ Lg^*N ⊗ᴸ Lg^*M` is the map
`Lg^*((M ⊗ᴸ L)[2]) ≅ (Lg^*(M ⊗ᴸ L))[2] ⟶ (Lg^*M ⊗ᴸ g^*L)[2]` given by the tensor comparison
`δ_{M, L}`. This is the hypothesis `hδ` of `map_δ_eq_of_levelTensorTwistComparison`, for
`L_W = a^* L_P`, `eW = Etale.leftDerivedUpperStarMapShiftSingleIso a eP` and
`Ψ = Etale.leftDerivedUpperStarTensorShiftMap a L_P 2`; it is deduced from the general statement
`AlgebraicGeometry.Etale.leftDerivedUpperStarTensorComparison_comp_derivedTensorLeftIsoShift`.

## Main statements

* `ProEtale.SpTowerCalculus.leftDerivedUpperStar_δ_comp_tensorLeftIsoShift_hom_app`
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

attribute [local instance] AlgebraicGeometry.Etale.leftDerivedUpperStarMonoidal
  _root_.DerivedCategory.braidedCategory'

-- As in `SmoothPurityProjectiveLineDiagonalUnitEtale`.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} 𝚲

variable (n : ℕ) {T T' : Scheme.{u}} (g : T' ⟶ T)

/-- **The hypothesis `hδ` of `map_δ_eq_of_levelTensorTwistComparison`.** Through the comparisons
`tensorLeftIsoShift` of `eN : N ≅ L[2]` and of its pullback
`Etale.leftDerivedUpperStarMapShiftSingleIso g eN : Lg^*N ≅ (g^*L)[2]`, the tensor comparison
`δ_{N, M}` of `Lg^*` is the map `Etale.leftDerivedUpperStarTensorShiftMap g L 2 M` given by the
tensor comparison `δ_{M, L}`. -/
theorem leftDerivedUpperStar_δ_comp_tensorLeftIsoShift_hom_app
    (N : FiniteCoefficientEtaleDerivedCategory T 𝚲) (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
    (eN : N ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)
    (X : FiniteCoefficientEtaleDerivedCategory T 𝚲) :
    letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 g
    Functor.OplaxMonoidal.δ (L(Etale.upperStar 𝐌ₙ g)) N X ≫
        (tensorLeftIsoShift l E n ((L(Etale.upperStar 𝐌ₙ g)).obj N)
          ((Etale.upperStar 𝐌ₙ g).obj Lsh)
          (Etale.leftDerivedUpperStarMapShiftSingleIso 𝐌ₙ g eN)).hom.app
          ((L(Etale.upperStar 𝐌ₙ g)).obj X) =
      (L(Etale.upperStar 𝐌ₙ g)).map ((tensorLeftIsoShift l E n N Lsh eN).hom.app X) ≫
        Etale.leftDerivedUpperStarTensorShiftMap 𝐌ₙ g Lsh 2 X :=
  Etale.leftDerivedUpperStarTensorComparison_comp_derivedTensorLeftIsoShift 𝐌ₙ g N Lsh 2 eN X

end AlgebraicGeometry.ProEtale.SpTowerCalculus
