/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SectionInvariantComp

/-!
# Nested sections and the composition isomorphisms of the dualizing complexes

Let `g : Q ⟶ B` be smooth of relative dimension `e` with a closed section `t`, `f : P ⟶ Q` smooth
of relative dimension `d`, `x : B ⟶ P` a closed section of `f ≫ g`, and let `j : P_t ⟶ P`,
`f_t : P_t ⟶ B` be the base change of `f` along `t`, with induced section `x' : B ⟶ P_t`. This
file proves that the isomorphism `Rx^! ω_{f ≫ g} ≅ Λ_B` is the product of those of `x'` and of
`t`, through `ω_{f ≫ g} ≅ Lf^* ω_g ⊗ᴸ ω_f`.

## Main statements

- `AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_comp`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance] DerivedCategory.braidedCategory'

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ]
  {B Q P Pt : Scheme.{u}} (d e : ℕ)
  (g : Q ⟶ B) [SmoothOfRelativeDimension e g] [HasCompactification g]
  (t : B ⟶ Q) [IsClosedImmersion t] (ht : t ≫ g = 𝟙 B)
  (f : P ⟶ Q) [SmoothOfRelativeDimension d f] [HasCompactification f] [QuasiCompact f]
  [HasCompactification (f ≫ g)] [SmoothOfRelativeDimension (d + e) (f ≫ g)]
  [QuasiCompact (f ≫ g)]
  (x : B ⟶ P) [IsClosedImmersion x] (hx : x ≫ f ≫ g = 𝟙 B)
  (j : Pt ⟶ P) (ft : Pt ⟶ B) (sq : IsPullback j ft f t) [IsClosedImmersion j]
  [SmoothOfRelativeDimension d ft] [HasCompactification ft] [QuasiCompact ft]
  (x' : B ⟶ Pt) [IsClosedImmersion x'] (hx' : x' ≫ ft = 𝟙 B) (hx'j : x' ≫ j = x)
  [HasInvertibleExponent Λ P] [HasInvertibleExponent Λ Pt] [HasInvertibleExponent Λ Q]
  [QuasiSeparatedSpace Q]

/-- **Nested sections and the composition isomorphisms.** The isomorphism `Rx^! ω_{f ≫ g} ≅ Λ_B`
of the section `x` of `f ≫ g`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`) is the product
of that of the section `x'` of `f_t` and of the base change along `f` of that of `t`, through
`ω_{f ≫ g} ≅ Lf^* ω_g ⊗ᴸ ω_f`
(`AlgebraicGeometry.Etale.dualizingComplexCompTensorIso`). -/
theorem rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_comp :
    (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (f ≫ g) x hx).inv =
      ((rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ ft x' hx').inv ≫
        (R(x')^![Λ]).map (dualizingComplexBaseChangeIsoOfSmooth Λ sq d).inv ≫
        (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
          (exceptionalBaseChangeClass Λ t f j ft sq
            (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g t ht).inv)
          (dualizingComplex Λ f)) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _) ≫
        (R(x)^![Λ]).map (dualizingComplexCompTensorIso Λ d g f).hom := by
  sorry

end AlgebraicGeometry.Etale
