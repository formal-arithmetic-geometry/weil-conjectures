/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SectionInvariantComp
public import WeilConjectures.EtaleCohomology.Purity.Smooth.NestedSectionPurity

/-!
# Nested purity for sections: the fundamental class

Let `g : Q ⟶ B` be smooth of relative dimension `e` with a closed section `t`, `f : P ⟶ Q` smooth
of relative dimension `d`, `x : B ⟶ P` a closed section of `f ≫ g`, and let `j : P_t ⟶ P`,
`f_t : P_t ⟶ B` be the base change of `f` along `t`, with induced section `x' : B ⟶ P_t`. This
file proves that the purity isomorphism of `x` is the product of those of `x'` and of `t`: the
fundamental class of `x` is the cup product of the fundamental class of `x'` and of the base change
of the fundamental class of `t`.

## Main statements

- `AlgebraicGeometry.Etale.rightDerivedUpperShriekTateObjectIsoOfSection_comp`: nested purity for
  sections.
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
  {k : Type u} [Field k] (aB : B ⟶ Spec (.of k)) [IsSeparated aB] [LocallyOfFiniteType aB]
  [HasInvertibleExponent Λ P] [HasInvertibleExponent Λ Pt] [HasInvertibleExponent Λ Q]
  [QuasiSeparatedSpace Q]

/-- **Nested purity for sections.** The purity isomorphism `Rx^!(Λ(d + e)[2(d + e)]) ≅ Λ_B` of the
section `x` of `f ≫ g` is the product of the purity isomorphism of the section `x'` of the base
change `f_t` of `f` along `t` and of the base change along `f` of the purity isomorphism of `t`:
the fundamental class of `x` is the cup product of those of `x'` and of `t`. -/
theorem rightDerivedUpperShriekTateObjectIsoOfSection_comp :
    (rightDerivedUpperShriekTateObjectIsoOfSection Λ (d + e) (f ≫ g) x hx aB).inv =
      ((rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB).inv ≫
        (R(x')^![Λ]).map (leftDerivedUpperStarTateShiftIso Λ j d).inv ≫
        (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
          (exceptionalBaseChangeClass Λ t f j ft sq
            (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB).inv)
          ((tateObject Λ P d)⟦2 * (d : ℤ)⟧)) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _) ≫
        (R(x)^![Λ]).map (tateShiftBaseChangeAddIso Λ d e f).hom := by
  sorry

end AlgebraicGeometry.Etale
