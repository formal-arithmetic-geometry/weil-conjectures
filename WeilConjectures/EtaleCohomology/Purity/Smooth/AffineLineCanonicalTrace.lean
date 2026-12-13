/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationSection
public import WeilConjectures.EtaleCohomology.Purity.Smooth.SectionCompIsoCoherence
public import WeilConjectures.EtaleCohomology.Purity.Smooth.StandardPurityNormalization
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ThomClassKummerBoundary
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineAdjunctionBaseChange

/-!
# The canonical trace of the zero section of the affine line

Let `p : 𝔸¹_Y ⟶ Y` be the affine line, `s : V(t) ⟶ 𝔸¹_Y` its zero section, `e = s ≫ p` (an
isomorphism) and `g : 𝔸¹_Y ⟶ V(t)` a retraction of `s` over `Y`. This file computes the canonical
smooth trace of the Gysin map `ε_s ∘ Rs_!(pur_s)` of the zero section: through the canonical
orientation along a section (`AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso_section`)
and the identification of the purity map of `s` with its orientation
(`AlgebraicGeometry.Etale.thomFundamentalClassMap_affineLine`), the composite
`pur_s ∘ Rs^!(γ_p)` is the composite of the composition isomorphism `Rs^! ω_g ≅ Λ_{V(t)}` and of
the base change identification `ω_p ≅ ω_g`
(`AlgebraicGeometry.Etale.affineLineOrientation_comp_canonicalSmoothPurityIso`).

## Main statements

- `AlgebraicGeometry.Etale.smoothPurityTrace_standardSmoothPurityIso_affineLine`: the normalization
  `ε_p ∘ Rp_!(γ^std_p) = Tr_p` of the standard purity isomorphism on the affine line.
- `AlgebraicGeometry.Etale.smoothPurityTrace_standardSmoothPurityIso_affineLine_of_sectionComp`:
  the same, for any retraction `g` of the zero section, given the coherence of the composition
  isomorphisms proved in
  `AlgebraicGeometry.Etale.unit_comp_counit_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_inv`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale


section AffineLine

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ] (Y : Scheme.{u}) [HasInvertibleExponent Λ Y]
  [SmoothOfRelativeDimension 1 (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)]
  [HasInvertibleExponent Λ 𝔸(ULift.{u} (Fin 1); Y)]
  {k : Type u} [Field k] (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]

omit [HasInvertibleExponent Λ Y] in
/-- At `Λ_Y`, the canonical purity isomorphism of the affine line, read from `Λ(1)[2]`, is the
inverse of the canonical orientation `θ_p : ω_p ≅ Λ(1)[2]`. -/
lemma affineLineTwistShiftIso_inv_comp_canonicalSmoothPurityIso :
    (affineLineTwistShiftIso Λ Y).inv ≫
        (canonicalSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).hom.app
          (constantComplex Λ Y) =
      eqToHom (by norm_num) ≫
        (twistShiftConstantComplexIso Λ 𝔸(ULift.{u} (Fin 1); Y) ((1 : ℕ) : ℤ)).inv ≫
        (dualizingComplexTwistShiftIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).inv := by
  rw [canonicalSmoothPurityIso_hom_app]
  erw [canonicalSmoothPurityMap_unit]
  simp only [affineLineTwistShiftIso, Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv,
    Category.assoc]
  rw [← Functor.map_comp_assoc, ← leftDerivedUpperStarConstantComplexIso_hom, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]


variable (g : 𝔸(ULift.{u} (Fin 1); Y) ⟶
    𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubscheme {AffineSpace.coord Y (ULift.up 0)})
  [SmoothOfRelativeDimension 1 g] [HasCompactification g] [QuasiCompact g]
  (hs : 𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫ g = 𝟙 _)
  (hg : g ≫ 𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
    (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) = 𝔸(ULift.{u} (Fin 1); Y) ↘ Y)

omit [CommRing Λ] [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ]
  [HasInvertibleExponent Λ Y] in
/-- The formal step of
`AlgebraicGeometry.Etale.affineLineOrientation_comp_canonicalSmoothPurityIso`:
inverting `F P ∘ cl⁻¹ = ε ∘ F ν`. -/
private lemma comp_map_comp_map_inv_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {T T₁ ω ω' : C} {A : D} (cl : A ⟶ F.obj T) [IsIso cl] (e₁ : T ⟶ T₁) (e₂ : T₁ ⟶ T)
    (he : e₁ ≫ e₂ = 𝟙 _) (P : ω ≅ T) (ν : ω ⟶ ω') [IsIso ν] (ε : F.obj ω' ≅ A)
    (h : F.map P.hom ≫ inv cl = F.map ν ≫ ε.hom) :
    (cl ≫ F.map e₁) ≫ F.map (e₂ ≫ P.inv) = ε.inv ≫ F.map (inv ν) := by
  have hP : F.map P.inv = inv cl ≫ ε.inv ≫ F.map (inv ν) := by
    rw [← cancel_epi (F.map P.hom), ← F.map_comp, P.hom_inv_id, F.map_id, reassoc_of% h,
      Iso.hom_inv_id_assoc, ← F.map_comp, IsIso.hom_inv_id, F.map_id]
  rw [F.map_comp, hP, Category.assoc, ← F.map_comp_assoc, he, F.map_id, Category.id_comp,
    IsIso.hom_inv_id_assoc]

/-- **The canonical purity isomorphism on the zero section of the affine line.** For a
retraction `g` of the zero section `s` over `Y`, the orientation `pur_s` followed by
`Rs^!(γ_p)` (read from `Λ(1)[2]`) is the inverse of the composition isomorphism
`Rs^! ω_g ≅ Λ` (`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`)
followed by `Rs^!` of the base change identification `ω_g ≅ ω_p`
(`AlgebraicGeometry.Etale.dualizingComplexSectionCompMap`). -/
theorem affineLineOrientation_comp_canonicalSmoothPurityIso
    [IsIso (dualizingComplexSectionCompMap Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) hg)] :
    affineLineOrientation Λ Y ≫
      (R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)})^![Λ]).map
        ((affineLineTwistShiftIso Λ Y).inv ≫
          (canonicalSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).hom.app
            (constantComplex Λ Y)) =
    (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g
        (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)}) hs).inv ≫
      (R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)})^![Λ]).map
        (inv (dualizingComplexSectionCompMap Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) hg)) := by
  have : HasInvertibleExponent Λ
      (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubscheme {AffineSpace.coord Y (ULift.up 0)}) :=
    .of_hom (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)})
  have hS2 := rightDerivedUpperShriek_map_dualizingComplexTwistShiftIso_section Λ
    (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 hs hg aY
  have hS3 := thomFundamentalClassMap_affineLine Λ Y
    (hasThomFrames_of_section Λ 1 g _ hs
      (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
        (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) ≫ aY))
    (hasRegularZariskiFrames_of_section 1 g _ hs)
    (g ≫ 𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
        (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) ≫ aY)
  have := isIso_thomFundamentalClassMap Λ
    (hasThomFrames_of_section Λ 1 g _ hs
      (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
        (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) ≫ aY))
    (hasRegularZariskiFrames_of_section 1 g _ hs)
    (g ≫ 𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
        (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) ≫ aY)
  simp only [rightDerivedUpperShriekTateObjectIsoOfSection, Iso.symm_hom, asIso_inv] at hS2
  rw [affineLineTwistShiftIso_inv_comp_canonicalSmoothPurityIso, ← hS3]
  exact comp_map_comp_map_inv_eq _ _ _ _ (eqToHom_trans _ _)
    (dualizingComplexTwistShiftIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY ≪≫
      twistShiftConstantComplexIso Λ 𝔸(ULift.{u} (Fin 1); Y) ((1 : ℕ) : ℤ)) _ _ hS2


/-- **Normalization of the standard purity isomorphism on the affine line, from the composition
isomorphisms.** Let `g` be a retraction of the zero section `s : V(t) ⟶ 𝔸¹_Y` over `Y` and
`e = s ≫ p`. Suppose that, through `Λ_Y ≅ Re_* Λ ≅ Re_! Λ`, the counit of `Re_! ⊣ Re^!` sends
the composite
`Λ_{V(t)} ≅ Rs^! ω_g ≅ Rs^! ω_p ≅ Re^! Λ_Y`
of the composition isomorphism `Rs^! ω_g ≅ Λ`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`), the base change
identification `ω_g ≅ ω_p` (`AlgebraicGeometry.Etale.dualizingComplexSectionCompMap`) and the
composition isomorphism `Rs^! Rp^! ≅ Re^!` to `1`. Then `ε_p ∘ Rp_!(γ^std_p) = Tr_p`. -/
theorem smoothPurityTrace_standardSmoothPurityIso_affineLine_of_sectionComp
    [HasCompactification (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
      {AffineSpace.coord Y (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))]
    [IsIso (dualizingComplexSectionCompMap Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) hg)]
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
      (R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
          (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g
            (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)})
            hs).inv ≫
          (R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
              {AffineSpace.coord Y (ULift.up 0)})^![Λ]).map
            (inv (dualizingComplexSectionCompMap Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) hg)) ≫
          (rightDerivedUpperShriekCompIsoOfLowerShriek Λ
            (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)})
            (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)
            (rightDerivedLowerShriekCompIso Λ
              (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)})
              (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))).hom.app (constantComplex Λ Y)) ≫
      (rightDerivedUpperShriekAdjunction Λ
        (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
          (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))).counit.app (constantComplex Λ Y) = 𝟙 _) :
    (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        (affineLineTwistShiftIso Λ Y).inv ≫
      smoothPurityTrace Λ ((1 : ℕ) : ℤ) _
        ((standardSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).app
          (constantComplex Λ Y)) = affineLineTrace Λ Y := by
  refine smoothPurityTrace_standardSmoothPurityIso_affineLine_of_canonicalTrace Λ Y aY ?_
  have key := rightDerivedLowerShriekCompIso_hom_app_comp_counit_comp_counit Λ
    (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)})
    (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) (rightDerivedLowerShriekCompIso Λ _ _) (affineLineOrientation Λ Y)
    ((affineLineTwistShiftIso Λ Y).inv ≫
      (canonicalSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).hom.app
        (constantComplex Λ Y))
  rw [← Category.assoc (affineLineOrientation Λ Y),
    affineLineOrientation_comp_canonicalSmoothPurityIso Λ Y aY g hs hg,
    Category.assoc ((rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g _ hs).inv)] at key
  rw [← key] at h
  simp only [smoothPurityTrace, Iso.app_hom, Functor.map_comp, Category.assoc] at h ⊢
  exact h


/-- **Normalization of the standard purity isomorphism on the affine line.** For the affine line
`p : 𝔸¹_Y ⟶ Y`, the smooth trace of the standard purity isomorphism
(`AlgebraicGeometry.Etale.standardSmoothPurityIso`) is the trace map
(`AlgebraicGeometry.Etale.affineLineTrace`): `ε_p ∘ Rp_!(γ^std_p) = Tr_p`. -/
theorem smoothPurityTrace_standardSmoothPurityIso_affineLine
    [HasCompactification (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
      {AffineSpace.coord Y (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))] :
    (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        (affineLineTwistShiftIso Λ Y).inv ≫
      smoothPurityTrace Λ ((1 : ℕ) : ℤ) _
        ((standardSmoothPurityIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).app
          (constantComplex Λ Y)) = affineLineTrace Λ Y := by
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated aY
  have : QuasiCompact (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) :=
    HasCompactification.quasiCompact_of_locallyOfFiniteType _ aY
  have hs : 𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
      (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) ≫ inv (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
        {AffineSpace.coord Y (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)) = 𝟙 _ := by
    rw [← Category.assoc, IsIso.hom_inv_id]
  have hg : ((𝔸(ULift.{u} (Fin 1); Y) ↘ Y) ≫ inv (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
        {AffineSpace.coord Y (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))) ≫
      𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
        (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) = 𝔸(ULift.{u} (Fin 1); Y) ↘ Y := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have : SmoothOfRelativeDimension 1 ((𝔸(ULift.{u} (Fin 1); Y) ↘ Y) ≫
      inv (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
        (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))) :=
    inferInstanceAs (SmoothOfRelativeDimension (1 + 0) _)
  have : HasCompactification ((𝔸(ULift.{u} (Fin 1); Y) ↘ Y) ≫
      inv (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι {AffineSpace.coord Y (ULift.up 0)} ≫
        (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))) :=
    HasCompactification.of_isPullback (isPullback_id_sectionComp _ hg)
  have := isIso_dualizingComplexSectionCompMap Λ _ hg 1
  have hA3 :=
    unit_comp_counit_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_inv Λ _ _ _ hs hg
  refine smoothPurityTrace_standardSmoothPurityIso_affineLine_of_sectionComp Λ Y aY _ hs hg ?_
  convert hA3 using 2
end AffineLine

end Etale

end AlgebraicGeometry
