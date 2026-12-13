/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.AffineLineTraceIso
public import WeilConjectures.EtaleCohomology.Purity.Smooth.AffineLineTraceZeroSection
public import WeilConjectures.EtaleCohomology.Purity.Smooth.Normalization
public import WeilConjectures.EtaleCohomology.Purity.Smooth.StandardPurityIso

/-!
# Normalization of the standard purity isomorphism on the affine line

For the affine line `p : 𝔸¹_Y ⟶ Y` the smooth trace of the standard purity isomorphism
`γ^std_p` (`AlgebraicGeometry.Etale.standardSmoothPurityIso`) should be the trace map
`Tr_p : Rp_! Λ(1)[2] ⟶ Λ_Y` (`AlgebraicGeometry.Etale.affineLineTrace`):

`ε_p ∘ Rp_!(γ^std_p) = Tr_p`.

Both sides are compared on the fundamental class `cl` of the zero section
(`AlgebraicGeometry.Etale.affineLineFundamentalClass`), the image of the Kummer boundary
`∂κ(t)` of the coordinate. Its trace for the canonical purity isomorphism is `1`, and its trace
`Tr_p(cl)` is `-1`: `∂κ(t)` forgets supports to `-c₁(𝒪(V(t)))`, the class of the zero section
of `ℙ¹` is the class of the section at infinity, and the standard trace of `ℙ¹` sends the
hyperplane class `c₁(𝒪(1))` to `1` (`AlgebraicGeometry.Etale.projectiveLineTrace_eq_neg`). The
sign `(-1)^1` of `γ^std_p` exactly compensates.

This file proves the formal part of the argument: the normalization follows as soon as, on the
fundamental class, the canonical smooth trace is the negative of `Tr_p`. The fundamental class
is an isomorphism, because its canonical trace is one
(`AlgebraicGeometry.Etale.isIso_affineLineFundamentalClass_comp_smoothPurityTrace`) and `Tr_p`
is one (`AlgebraicGeometry.Etale.isIso_affineLineTrace`), so it can be cancelled.

## Main statements

- `AlgebraicGeometry.Etale.smoothPurityTrace_standardSmoothPurityIso_affineLine_of_fundamentalClass`
  : `ε_p ∘ Rp_!(γ^std_p) = Tr_p`, given that the canonical trace is `-Tr_p` on the fundamental
  class.
- `AlgebraicGeometry.Etale.smoothPurityTrace_standardSmoothPurityIso_affineLine_of_traces`: the
  same, given the two traces `1` and `-1` of the fundamental class.
- `AlgebraicGeometry.Etale.smoothPurityTrace_standardSmoothPurityIso_affineLine_of_gysin`: the
  same, from the Gysin map of the zero section; no composition isomorphism enters.
- `AlgebraicGeometry.Etale.smoothPurityTrace_standardSmoothPurityIso_affineLine_of_canonicalTrace`:
  the same, given only that the canonical smooth trace sends the Gysin map of the zero section to
  `1`; the value `-1` of `Tr_p` is `AlgebraicGeometry.Etale.affineLineTrace_zeroSection`.

## Implementation details

In `..._of_fundamentalClass`, the identification `ψ : Λ_Y ≅ R(s ≫ p)_! Λ` only serves to show
that `cl` is an epimorphism. In `..._of_gysin` no composition isomorphism
`R(s ≫ p)_! ≅ Rs_! ⋙ Rp_!` enters: the fundamental class is `Rp_!(g)` preceded by such an
isomorphism, which cancels from both sides.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale


variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ] (Y : Scheme.{u}) [HasInvertibleExponent Λ Y]
  [HasCompactification (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
    {AffineSpace.coord Y (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))]
  [SmoothOfRelativeDimension 1 (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)]
  [HasInvertibleExponent Λ 𝔸(ULift.{u} (Fin 1); Y)]
  {k : Type u} [Field k] (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]

/-- **Normalization of the standard purity isomorphism on the affine line, from the fundamental
class.** Let `cl` be the fundamental class of the zero section of `p : 𝔸¹_Y ⟶ Y`
(`AlgebraicGeometry.Etale.affineLineFundamentalClass`), read through a composition isomorphism
`α`, and assume that on `cl` the smooth trace of the canonical purity isomorphism
(`AlgebraicGeometry.Etale.canonicalSmoothPurityIso`) is the negative of the trace map `Tr_p`
(`AlgebraicGeometry.Etale.affineLineTrace`). Then the smooth trace of the standard purity
isomorphism (`AlgebraicGeometry.Etale.standardSmoothPurityIso`) is the trace map:
`ε_p ∘ Rp_!(γ^std_p) = Tr_p`. -/
theorem smoothPurityTrace_standardSmoothPurityIso_affineLine_of_fundamentalClass
    (α : R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
        {AffineSpace.coord Y (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))_![ModuleCat.{u + 1} Λ] ≅
      R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
        {AffineSpace.coord Y (ULift.up 0)})_![ModuleCat.{u + 1} Λ] ⋙
        R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ])
    (ψ : constantComplex Λ Y ≅
      (R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
        {AffineSpace.coord Y (ULift.up 0)} ≫
          (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))_![ModuleCat.{u + 1} Λ]).obj
        (constantComplex Λ _))
    (h : affineLineFundamentalClass Λ Y α ≫
      (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        (affineLineTwistShiftIso Λ Y).inv ≫
      smoothPurityTrace Λ ((1 : ℕ) : ℤ) _
        ((canonicalSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).app
          (constantComplex Λ Y)) = -(affineLineFundamentalClass Λ Y α ≫ affineLineTrace Λ Y)) :
    (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        (affineLineTwistShiftIso Λ Y).inv ≫
      smoothPurityTrace Λ ((1 : ℕ) : ℤ) _
        ((standardSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).app
          (constantComplex Λ Y)) = affineLineTrace Λ Y := by
  -- `ψ ≫ cl` is an isomorphism: its composite with `Tr_p` is, up to sign, its canonical trace
  have hcan := isIso_affineLineFundamentalClass_comp_smoothPurityTrace Λ Y aY α ψ
    ((canonicalSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).app (constantComplex Λ Y))
  rw [h, Preadditive.comp_neg] at hcan
  have : IsIso (ψ.hom ≫ affineLineFundamentalClass Λ Y α ≫ affineLineTrace Λ Y) :=
    ⟨-inv (-(ψ.hom ≫ affineLineFundamentalClass Λ Y α ≫ affineLineTrace Λ Y)), by
      rw [Preadditive.comp_neg, ← Preadditive.neg_comp, IsIso.hom_inv_id], by
      rw [Preadditive.neg_comp, ← Preadditive.comp_neg, IsIso.inv_hom_id]⟩
  have : IsIso (ψ.hom ≫ affineLineFundamentalClass Λ Y α) := by
    rw [← Category.assoc] at this
    exact IsIso.of_isIso_comp_right _ (affineLineTrace Λ Y)
  rw [← cancel_epi (ψ.hom ≫ affineLineFundamentalClass Λ Y α), Category.assoc, Category.assoc,
    smoothPurityTrace_standardSmoothPurityIso, pow_one, Units.smul_def, Units.val_neg,
    Units.val_one, neg_one_zsmul]
  simp only [Preadditive.comp_neg]
  rw [h, Preadditive.comp_neg, neg_neg]

/-- **Normalization of the standard purity isomorphism on the affine line, from the traces of
the fundamental class.** With `cl` and `ψ` as in
`AlgebraicGeometry.Etale.smoothPurityTrace_standardSmoothPurityIso_affineLine_of_fundamentalClass`,
assume that the smooth trace of the canonical purity isomorphism sends `ψ ≫ cl` to `1` and that
the trace map `Tr_p` sends it to `-1`. Then `ε_p ∘ Rp_!(γ^std_p) = Tr_p`. -/
theorem smoothPurityTrace_standardSmoothPurityIso_affineLine_of_traces
    (α : R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
        {AffineSpace.coord Y (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))_![ModuleCat.{u + 1} Λ] ≅
      R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
        {AffineSpace.coord Y (ULift.up 0)})_![ModuleCat.{u + 1} Λ] ⋙
        R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ])
    (ψ : constantComplex Λ Y ≅
      (R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
        {AffineSpace.coord Y (ULift.up 0)} ≫
          (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))_![ModuleCat.{u + 1} Λ]).obj
        (constantComplex Λ _))
    (hcan : ψ.hom ≫ affineLineFundamentalClass Λ Y α ≫
      (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        (affineLineTwistShiftIso Λ Y).inv ≫
      smoothPurityTrace Λ ((1 : ℕ) : ℤ) _
        ((canonicalSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).app
          (constantComplex Λ Y)) = 𝟙 _)
    (htr : ψ.hom ≫ affineLineFundamentalClass Λ Y α ≫ affineLineTrace Λ Y = -𝟙 _) :
    (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        (affineLineTwistShiftIso Λ Y).inv ≫
      smoothPurityTrace Λ ((1 : ℕ) : ℤ) _
        ((standardSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).app
          (constantComplex Λ Y)) = affineLineTrace Λ Y := by
  refine smoothPurityTrace_standardSmoothPurityIso_affineLine_of_fundamentalClass Λ Y aY α ψ ?_
  rw [← cancel_epi ψ.hom, Preadditive.comp_neg, hcan, htr, neg_neg]

/-- **Normalization of the standard purity isomorphism on the affine line, from the Gysin map.**
Let `g : Rs_! Λ_{V(t)} ⟶ Λ_{𝔸¹}(1)[2]` be the Gysin map of the zero section `s`, the orientation
`pur_s` (`AlgebraicGeometry.Etale.affineLineOrientation`) followed by the counit of
`Rs_! ⊣ Rs^!`. If on `Rp_!(g)` the smooth trace of the canonical purity isomorphism is the
negative of the trace map `Tr_p` (`AlgebraicGeometry.Etale.affineLineTrace`), then
`ε_p ∘ Rp_!(γ^std_p) = Tr_p`. -/
theorem smoothPurityTrace_standardSmoothPurityIso_affineLine_of_gysin
    (h : (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        ((R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
            {AffineSpace.coord Y (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
            (affineLineOrientation Λ Y) ≫
          (rightDerivedUpperShriekAdjunction Λ
            (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
              {AffineSpace.coord Y (ULift.up 0)})).counit.app
            ((tateObject Λ 𝔸(ULift.{u} (Fin 1); Y) 1)⟦(2 : ℤ)⟧)) ≫
      (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        (affineLineTwistShiftIso Λ Y).inv ≫
      smoothPurityTrace Λ ((1 : ℕ) : ℤ) _
        ((canonicalSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).app
          (constantComplex Λ Y)) =
      -((R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        ((R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
            {AffineSpace.coord Y (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
            (affineLineOrientation Λ Y) ≫
          (rightDerivedUpperShriekAdjunction Λ
            (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
              {AffineSpace.coord Y (ULift.up 0)})).counit.app
            ((tateObject Λ 𝔸(ULift.{u} (Fin 1); Y) 1)⟦(2 : ℤ)⟧)) ≫
        affineLineTrace Λ Y)) :
    (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        (affineLineTwistShiftIso Λ Y).inv ≫
      smoothPurityTrace Λ ((1 : ℕ) : ℤ) _
        ((standardSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).app
          (constantComplex Λ Y)) = affineLineTrace Λ Y := by
  have : IsIso (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
      {AffineSpace.coord Y (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)) :=
    inferInstanceAs (IsIso (AffineSpace.zeroSectionIsoZeroLocusSubscheme (ULift.{u} (Fin 1)) Y
      (s := {AffineSpace.coord Y (ULift.up 0)}) Set.range_unique).inv)
  let α := (nonempty_iso_rightDerivedLowerShriek_comp Λ
    (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)})
    (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)).some
  have : (L((𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
      (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))^*[ModuleCat.{u + 1} Λ])).IsEquivalence := inferInstance
  let ψ : constantComplex Λ Y ≅
      (R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
        {AffineSpace.coord Y (ULift.up 0)} ≫
          (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))_![ModuleCat.{u + 1} Λ]).obj
        (constantComplex Λ _) :=
    asIso ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) _).unit.app _) ≪≫
      (R((_)_*[ModuleCat.{u + 1} Λ])).mapIso (leftDerivedUpperStarConstantComplexIso Λ _) ≪≫
      ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) _).app _).symm
  refine smoothPurityTrace_standardSmoothPurityIso_affineLine_of_fundamentalClass Λ Y aY α ψ ?_
  simp only [affineLineFundamentalClass, Category.assoc, h, Preadditive.comp_neg]

omit [CommRing Λ] [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] in
private lemma eq_neg_of_comp_eq_one {C : Type*} [Category* C] [Preadditive C] {A B D E F : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) [IsIso a] [IsIso b] [IsIso c] [IsIso d]
    {X Y : F ⟶ A} (hX : a ≫ b ≫ c ≫ d ≫ X = 𝟙 _) (hY : a ≫ b ≫ c ≫ d ≫ Y = -𝟙 _) :
    X = -Y := by
  rw [← cancel_epi (a ≫ b ≫ c ≫ d)]
  simp only [Category.assoc, Preadditive.comp_neg, hX, hY, neg_neg]

/-- **Normalization of the standard purity isomorphism on the affine line, from the canonical
trace of the zero section.** Read through the canonical identification
`Λ_Y ≅ Re_* Λ ≅ Re_! Λ ≅ Rp_! Rs_! Λ` (`e = s ≫ p`), suppose that the smooth trace of the
canonical purity isomorphism (`AlgebraicGeometry.Etale.canonicalSmoothPurityIso`) sends the
Gysin map `g = ε_s ∘ Rs_!(pur_s)` of the zero section to `1`. Then `ε_p ∘ Rp_!(γ^std_p) = Tr_p`:
the trace map `Tr_p` sends `g` to `-1` (`AlgebraicGeometry.Etale.affineLineTrace_zeroSection`). -/
theorem smoothPurityTrace_standardSmoothPurityIso_affineLine_of_canonicalTrace
    (h : (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))).unit.app (constantComplex Λ Y) ≫
      (R((𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
          (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))_*[ModuleCat.{u + 1} Λ])).map
        (leftDerivedUpperStarConstantComplexIso Λ _).hom ≫
      inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
        (HasCompactification.compactification
          (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)))).app (constantComplex Λ _)) ≫
      (rightDerivedLowerShriekCompIso Λ
        (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)})
        (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)).hom.app _ ≫
      (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        ((R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
            {AffineSpace.coord Y (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
            (affineLineOrientation Λ Y) ≫
          (rightDerivedUpperShriekAdjunction Λ
            (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
              {AffineSpace.coord Y (ULift.up 0)})).counit.app
            ((tateObject Λ 𝔸(ULift.{u} (Fin 1); Y) 1)⟦(2 : ℤ)⟧)) ≫
      (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        (affineLineTwistShiftIso Λ Y).inv ≫
      smoothPurityTrace Λ ((1 : ℕ) : ℤ) _
        ((canonicalSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).app
          (constantComplex Λ Y)) = 𝟙 _) :
    (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        (affineLineTwistShiftIso Λ Y).inv ≫
      smoothPurityTrace Λ ((1 : ℕ) : ℤ) _
        ((standardSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).app
          (constantComplex Λ Y)) = affineLineTrace Λ Y := by
  have : (L((𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
      (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))^*[ModuleCat.{u + 1} Λ])).IsEquivalence := inferInstance
  refine smoothPurityTrace_standardSmoothPurityIso_affineLine_of_gysin Λ Y aY
    (eq_neg_of_comp_eq_one _ _ _ _ ?_ (affineLineTrace_zeroSection Λ Y))
  exact h

end Etale

end AlgebraicGeometry
