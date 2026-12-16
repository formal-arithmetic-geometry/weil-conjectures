/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSwap
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ProjectiveLineDiagonalPurity
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ProjectiveLineTraceBaseChange

/-!
# The trace of the projective line on the class of the zero section

Let `σ : ℙ¹_S ⟶ ℙ¹_S` be the involution exchanging `0` and `∞`
(`AlgebraicGeometry.ProjectiveSpace.lineSwap`). The pullback `σ^* h` of the hyperplane class
`h = c₁(𝒪(1))` (the class of the section at infinity,
`AlgebraicGeometry.Etale.projectiveLineHyperplaneClass`) is the class of the zero section. We show
that the trace `t_q` of the projective line takes the same value `1` on it as on `h`:

`t_q(σ^* h) = 1`.

## Proof

The trace of the projective line commutes with base change
(`AlgebraicGeometry.Etale.projectiveLineTraceAux_baseChange`), so the value of the trace on a
class on `ℙ¹_S` is compatible with base change in `S`
(`AlgebraicGeometry.Etale.leftDerivedUpperStar_map_homEquiv_comp_projectiveLineTraceAux`). The
first integral of the cycle class `δ` of the diagonal of `P = ℙ¹_S` is the identity of `Λ_P`
(`AlgebraicGeometry.Etale.projectiveLineTraceAux_diagonal`); we restrict it along the point
`x₀ = σ ∘ ι : S ⟶ P` of `0`, `ι : S ⟶ P` the section at infinity. The base change of `σ`
along `ℙ¹_P ⟶ P` is the fibrewise swap followed by `σ × σ`
(`AlgebraicGeometry.ProjectiveSpace.map_lineSwap`), and `σ × σ` fixes the diagonal, hence
fixes `δ` (`AlgebraicGeometry.Etale.cartierKummerCycleClassAux_diagonalLineSwap`). Since `δ`
restricts along `ι` to the hyperplane class of `ℙ¹_S`
(`AlgebraicGeometry.Etale.cartierKummerCycleClass_diagonal_baseChange` and
`AlgebraicGeometry.Etale.projectiveLineHyperplaneClassAux_baseChange`), it restricts along `x₀`
to `σ^* h`, whose trace is therefore `1`.

## Main statements

- `homEquiv_projectiveLineHyperplaneClass_lineSwap_comp_projectiveLineTrace`: `t_q(σ^* h) = 1`.
- `cartierKummerCycleClassAux_diagonal_lineSwap_baseChange`: the diagonal class restricts at
  the point `0` to `σ^*(-h)`.
- `comp_counit_eq_lineSwap_projectiveLineHyperplaneClassAux`: a class with supports on the zero
  section of the standard chart `j : 𝔸¹_S ⟶ ℙ¹_S` which restricts along `j` to the Kummer boundary
  `∂κ(t)` of the coordinate forgets supports to `σ^*(-h)`.

## Implementation details

For `comp_counit_eq_lineSwap_projectiveLineHyperplaneClassAux`: `j` is the chart at infinity
followed by `σ` (`AlgebraicGeometry.ProjectiveSpace.toRelativeProjectiveSpace_eq`), and classes
supported on the zero section are determined by their restriction to `j`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]

section Pullback

omit [Finite Λ] in
/-- Pulling back a class `Λ_T ⟶ Λ_T(1)[2]` along a composite `f ≫ g` is pulling it back along
`g`, then along `f`, through the identifications `Lf^* Λ ≅ Λ` and `Lf^*(Λ(1)[2]) ≅ Λ(1)[2]`. -/
lemma leftDerivedUpperStar_map_class_comp {X Y T : Scheme.{u}} [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ Y] [HasInvertibleExponent Λ T] (f : X ⟶ Y) (g : Y ⟶ T)
    (c : constantComplex Λ T ⟶ (tateObject Λ T 1)⟦(2 : ℤ)⟧) :
    (leftDerivedUpperStarConstantComplexIso Λ (f ≫ g)).inv ≫
        (L((f ≫ g)^*[ModuleCat.{u + 1} Λ])).map c ≫
          (leftDerivedUpperStarTateTwoIso Λ (f ≫ g)).hom =
      (leftDerivedUpperStarConstantComplexIso Λ f).inv ≫
        (L((f)^*[ModuleCat.{u + 1} Λ])).map ((leftDerivedUpperStarConstantComplexIso Λ g).inv ≫
          (L((g)^*[ModuleCat.{u + 1} Λ])).map c ≫ (leftDerivedUpperStarTateTwoIso Λ g).hom) ≫
          (leftDerivedUpperStarTateTwoIso Λ f).hom := by
  rw [← leftDerivedUpperStarConstantComplexIso_inv_comp Λ f g (f ≫ g) rfl,
    ← leftDerivedUpperStarTateTwoIso_comp f g (f ≫ g) rfl]
  have hn := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f g (f ≫ g) rfl).hom.naturality c
  simp only [Functor.comp_map] at hn
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, Iso.inv_hom_id_app_assoc]

end Pullback

variable [HasKummerClass.IsNormalized Λ]

section BaseChange

variable {S S' : Scheme.{u}} [HasInvertibleExponent Λ S] [HasInvertibleExponent Λ S']

/-- **Base change of the trace of a class.** For `g : S' ⟶ S` and classes `c` on `ℙ¹_S` and `c'`
on `ℙ¹_{S'}` with `(map g)^* c = c'`, the pullback along `g` of the endomorphism
`Λ_S ⟶ Rq_* Λ_{ℙ¹_S} ⟶ Rq_*(Λ_{ℙ¹_S}(1)[2]) ⟶ Λ_S` (the adjoint of `c` followed by the
auxiliary trace) is the corresponding endomorphism of `Λ_{S'}` for `c'`. -/
lemma leftDerivedUpperStar_map_homEquiv_comp_projectiveLineTraceAux (g : S' ⟶ S)
    (c : constantComplex Λ ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
      (tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)
    (c' : constantComplex Λ ℙ(Option (ULift.{u} (Fin 1)); S') ⟶
      (tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S') 1)⟦(2 : ℤ)⟧)
    (hc : (leftDerivedUpperStarConstantComplexIso Λ
        (ProjectiveSpace.map (Option (ULift.{u} (Fin 1))) g)).inv ≫
      (L((ProjectiveSpace.map (Option (ULift.{u} (Fin 1))) g)^*[ModuleCat.{u + 1} Λ])).map c ≫
      (leftDerivedUpperStarTateTwoIso Λ
        (ProjectiveSpace.map (Option (ULift.{u} (Fin 1))) g)).hom = c') :
    (L((g)^*[ModuleCat.{u + 1} Λ])).map
      ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _
          ((leftDerivedUpperStarConstantComplexIso Λ
            (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫ c) ≫
        projectiveLineTraceAux Λ S) =
      (leftDerivedUpperStarConstantComplexIso Λ g).hom ≫
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S') ↘ S')).homEquiv _ _
          ((leftDerivedUpperStarConstantComplexIso Λ
            (ℙ(Option (ULift.{u} (Fin 1)); S') ↘ S')).hom ≫ c') ≫
        projectiveLineTraceAux Λ S') ≫ (leftDerivedUpperStarConstantComplexIso Λ g).inv := by
  have sq := ProjectiveSpace.isPullback_map (Option (ULift.{u} (Fin 1))) g
  have hC := leftDerivedUpperStar_map_unit_comp_map_comp_derivedBaseChangeMap_comp sq.toCommSq
    ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫ c)
    ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S') ↘ S')).hom ≫ c')
    (leftDerivedUpperStarConstantComplexIso Λ g).hom
    (leftDerivedUpperStarTateTwoIso Λ (ProjectiveSpace.map (Option (ULift.{u} (Fin 1))) g)).hom
    (by
      rw [← hc, Functor.map_comp, Category.assoc,
        ← reassoc_of% (derivedSquareUpperStarIso_hom_app_constantComplex Λ sq.toCommSq),
        Iso.hom_inv_id_assoc])
  rw [Functor.map_comp, projectiveLineTraceAux_baseChange Λ g, Adjunction.homEquiv_unit,
    reassoc_of% hC, Adjunction.homEquiv_unit]
  simp only [Category.assoc]

end BaseChange

section Swap

variable (S : Scheme.{u}) [HasInvertibleExponent Λ S]

/-- The automorphism `σ × σ` of `ℙ¹_P ≅ P ×_S P`
(`AlgebraicGeometry.ProjectiveSpace.diagonalLineSwap`) fixes the cycle class of the diagonal. -/
theorem cartierKummerCycleClassAux_diagonalLineSwap
    [IsRegularImmersion 1 (ProjectiveSpace.diagonal (Option (ULift.{u} (Fin 1))) S)]
    (hP : SupportedTatePure Λ 1 (ProjectiveSpace.diagonal (Option (ULift.{u} (Fin 1))) S)) :
    (leftDerivedUpperStarConstantComplexIso Λ (ProjectiveSpace.diagonalLineSwap S)).inv ≫
      (L((ProjectiveSpace.diagonalLineSwap S)^*[ModuleCat.{u + 1} Λ])).map
        (cartierKummerCycleClassAux Λ _ hP) ≫
      (leftDerivedUpperStarTateTwoIso Λ (ProjectiveSpace.diagonalLineSwap S)).hom =
    cartierKummerCycleClassAux Λ _ hP := by
  have hsq := ProjectiveSpace.isPullback_diagonal_diagonalLineSwap S
  have h₁ := restrictSupportedClass_comp_counit (ProjectiveSpace.diagonalLineSwap S) _ _ _ hsq
    (leftDerivedUpperStarConstantComplexIso Λ _).inv
    (leftDerivedUpperStarTateShiftIso Λ _ 1) (cartierKummerClass Λ _ hP)
  rw [restrictSupportedClass_cartierKummerClass Λ _ hP _ _ _ hsq hP] at h₁
  exact h₁.symm

/-- **The diagonal class restricted to the point `0`.** For the point `x₀ = σ ∘ ι ∘ ι_S : S ⟶ P`,
`ι : Z ⟶ P` the section at infinity of `P = ℙ¹_S`, `ι_S : S ≅ Z` and `σ` the swap of `P`, the
pullback along `map x₀ : ℙ¹_S ⟶ ℙ¹_P` of the cycle class of the diagonal is the pullback along
`σ` of the auxiliary hyperplane class of `ℙ¹_S`. -/
theorem cartierKummerCycleClassAux_diagonal_lineSwap_baseChange
    [IsRegularImmersion 1 (ProjectiveSpace.diagonal (Option (ULift.{u} (Fin 1))) S)]
    (hP : SupportedTatePure Λ 1 (ProjectiveSpace.diagonal (Option (ULift.{u} (Fin 1))) S)) :
    (leftDerivedUpperStarConstantComplexIso Λ (ProjectiveSpace.map (Option (ULift.{u} (Fin 1)))
        (ProjectiveSpace.lineInfinitySection S ≫ ProjectiveSpace.lineInfinityι S ≫
          ProjectiveSpace.lineSwap S))).inv ≫
      (L((ProjectiveSpace.map (Option (ULift.{u} (Fin 1)))
        (ProjectiveSpace.lineInfinitySection S ≫ ProjectiveSpace.lineInfinityι S ≫
          ProjectiveSpace.lineSwap S))^*[ModuleCat.{u + 1} Λ])).map
        (cartierKummerCycleClassAux Λ _ hP) ≫
      (leftDerivedUpperStarTateTwoIso Λ (ProjectiveSpace.map (Option (ULift.{u} (Fin 1)))
        (ProjectiveSpace.lineInfinitySection S ≫ ProjectiveSpace.lineInfinityι S ≫
          ProjectiveSpace.lineSwap S))).hom =
    (leftDerivedUpperStarConstantComplexIso Λ (ProjectiveSpace.lineSwap S)).inv ≫
      (L((ProjectiveSpace.lineSwap S)^*[ModuleCat.{u + 1} Λ])).map
        (projectiveLineHyperplaneClassAux Λ S) ≫
      (leftDerivedUpperStarTateTwoIso Λ (ProjectiveSpace.lineSwap S)).hom := by
  have hx : ProjectiveSpace.map (Option (ULift.{u} (Fin 1)))
      (ProjectiveSpace.lineInfinitySection S ≫ ProjectiveSpace.lineInfinityι S ≫
        ProjectiveSpace.lineSwap S) =
      ProjectiveSpace.lineSwap S ≫ ProjectiveSpace.map _ (ProjectiveSpace.lineInfinitySection S) ≫
        ProjectiveSpace.map _ (ProjectiveSpace.lineInfinityι S) ≫
          ProjectiveSpace.diagonalLineSwap S := by
    rw [ProjectiveSpace.map_comp, ProjectiveSpace.map_comp, ProjectiveSpace.map_lineSwap,
      ProjectiveSpace.map_comp_lineSwap_assoc, ProjectiveSpace.map_comp_lineSwap_assoc]
  rw [hx, leftDerivedUpperStar_map_class_comp, leftDerivedUpperStar_map_class_comp,
    leftDerivedUpperStar_map_class_comp, cartierKummerCycleClassAux_diagonalLineSwap,
    cartierKummerCycleClass_diagonal_baseChange, projectiveLineHyperplaneClassAux_baseChange]

/-- **The trace of the class of the zero section, auxiliary form.** The auxiliary trace of
`ℙ¹_S` (`AlgebraicGeometry.Etale.projectiveLineTraceAux`) takes the value `1` on the pullback
`σ^*(-h)` along the swap `σ` (`AlgebraicGeometry.ProjectiveSpace.lineSwap`) of the auxiliary
hyperplane class `-h` (`AlgebraicGeometry.Etale.projectiveLineHyperplaneClassAux`), as it does on
`-h`. -/
theorem homEquiv_projectiveLineHyperplaneClassAux_lineSwap_comp_projectiveLineTraceAux :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _
        ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫
          (leftDerivedUpperStarConstantComplexIso Λ (ProjectiveSpace.lineSwap S)).inv ≫
          (L((ProjectiveSpace.lineSwap S)^*[ModuleCat.{u + 1} Λ])).map
            (projectiveLineHyperplaneClassAux Λ S) ≫
          (leftDerivedUpperStarTateTwoIso Λ (ProjectiveSpace.lineSwap S)).hom) ≫
      projectiveLineTraceAux Λ S = 𝟙 _ := by
  have h := congrArg (L((ProjectiveSpace.lineInfinitySection S ≫ ProjectiveSpace.lineInfinityι S ≫
      ProjectiveSpace.lineSwap S)^*[ModuleCat.{u + 1} Λ])).map
    (projectiveLineTraceAux_diagonal Λ S (supportedTatePure_projectiveSpaceDiagonal_line Λ S))
  rw [leftDerivedUpperStar_map_homEquiv_comp_projectiveLineTraceAux Λ _ _ _
    (cartierKummerCycleClassAux_diagonal_lineSwap_baseChange Λ S _),
    CategoryTheory.Functor.map_id] at h
  set c := leftDerivedUpperStarConstantComplexIso Λ (ProjectiveSpace.lineInfinitySection S ≫
    ProjectiveSpace.lineInfinityι S ≫ ProjectiveSpace.lineSwap S)
  rw [← cancel_epi c.hom, ← cancel_mono c.inv, Category.comp_id, Iso.hom_inv_id]
  exact (Category.assoc _ _ _).trans h

/-- **The trace of the class of the zero section.** The trace `t_q` of `ℙ¹_S`
(`AlgebraicGeometry.Etale.projectiveLineTrace`) takes the value `1` on the pullback `σ^* h`
along the swap `σ` exchanging `0` and `∞` (`AlgebraicGeometry.ProjectiveSpace.lineSwap`) of the
hyperplane class `h = c₁(𝒪(1))` (`AlgebraicGeometry.Etale.projectiveLineHyperplaneClass`), the
class of the zero section: `t_q(σ^* h) = t_q(h) = 1`. -/
theorem homEquiv_projectiveLineHyperplaneClass_lineSwap_comp_projectiveLineTrace :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _
        ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫
          (leftDerivedUpperStarConstantComplexIso Λ (ProjectiveSpace.lineSwap S)).inv ≫
          (L((ProjectiveSpace.lineSwap S)^*[ModuleCat.{u + 1} Λ])).map
            (projectiveLineHyperplaneClass Λ S) ≫
          (leftDerivedUpperStarTateTwoIso Λ (ProjectiveSpace.lineSwap S)).hom) ≫
      projectiveLineTrace Λ S = 𝟙 _ := by
  have := homEquiv_projectiveLineHyperplaneClassAux_lineSwap_comp_projectiveLineTraceAux Λ S
  simp only [projectiveLineHyperplaneClass, projectiveLineTrace_eq_neg, Preadditive.comp_neg,
    Adjunction.homEquiv_unit, Functor.map_neg, Preadditive.neg_comp, neg_neg] at this ⊢
  exact this

end Swap

section ZeroSection

attribute [local instance] HasInvertibleExponent.opens

variable (S : Scheme.{u}) [HasInvertibleExponent Λ S]

omit [HasKummerClass.IsNormalized Λ] in
/-- **The class at infinity, read on the chart at infinity.** Along the chart at infinity
`𝔸¹_S ⟶ ℙ¹_S`, the class with supports of the section at infinity
(`AlgebraicGeometry.Etale.chartBoundarySupportedClass`) restricts to the Kummer boundary
`∂κ(t)` of the coordinate, supported on the zero section. -/
theorem restrictSupportedClass_lineInfinityChart_chartBoundarySupportedClass
    (gW : 𝔸(ULift.{u} (Fin 1); S).zeroLocusSubscheme {AffineSpace.coord S (ULift.up 0)} ⟶
      ProjectiveSpace.lineInfinity S)
    (hgW : IsPullback gW (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
      {AffineSpace.coord S (ULift.up 0)}) (ProjectiveSpace.lineInfinityι S)
      (ProjectiveSpace.lineInfinityChart S)) :
    restrictSupportedClass Λ (ProjectiveSpace.lineInfinityChart S)
        (ProjectiveSpace.lineInfinityι S) _ gW hgW
        (leftDerivedUpperStarConstantComplexIso Λ _).inv
        (leftDerivedUpperStarTateShiftIso Λ _ ((1 : ℕ) : ℤ))
        (chartBoundarySupportedClass Λ (ProjectiveSpace.lineInfinityOpen S)
          (ProjectiveSpace.coordRatio (Option (ULift.{u} (Fin 1))) S (some ⟨0⟩) none)) =
      shiftSupportedClass Λ _ 2 (kummerBoundary Λ (AffineSpace.coord S (ULift.up 0))) := by
  set V := ProjectiveSpace.lineInfinityOpen S
  set m := ProjectiveSpace.lineInfinityChartToOpen S
  have hs : m.appTop '' {ProjectiveSpace.lineInfinityCoord S} =
      {AffineSpace.coord S (ULift.up 0)} := by
    rw [Set.image_singleton, ProjectiveSpace.lineInfinityChartToOpen_appTop]
  have hm := Scheme.isPullback_zeroLocusSubschemeι m _ _ hs
  have hid := isPullback_id_comp_of_mono
    (V.toScheme.zeroLocusSubschemeι {ProjectiveSpace.lineInfinityCoord S}) V.ι
  rw [restrictSupportedClass_comp_tateShift Λ (c := 1) m V.ι
    (ProjectiveSpace.lineInfinityChart S) (ProjectiveSpace.lineInfinityChartToOpen_ι S).symm
    _ _ _ (𝟙 _) hid _ hm gW hgW]
  rw [show leftDerivedUpperStarTateShiftIso Λ V.ι ((1 : ℕ) : ℤ) =
      leftDerivedUpperStarTateTwoIso Λ V.ι from rfl,
    restrictSupportedClass_chartBoundarySupportedClass,
    show leftDerivedUpperStarTateShiftIso Λ m ((1 : ℕ) : ℤ) =
      leftDerivedUpperStarTateTwoIso Λ m from rfl, leftDerivedUpperStarTateTwoIso,
    restrictSupportedClass_shiftSupportedClass,
    kummerBoundary_baseChange_of_eq Λ m _ _ (ProjectiveSpace.lineInfinityChartToOpen_appTop S)]


omit [HasKummerClass Λ] in
/-- The zero section of the standard chart `𝔸¹_S ⟶ ℙ¹_S` is a closed immersion into `ℙ¹_S`: it is
the section at infinity moved by the swap `σ`. -/
instance isClosedImmersion_zeroLocusSubschemeι_toRelativeProjectiveSpace :
    IsClosedImmersion (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
      {AffineSpace.coord S (ULift.up 0)} ≫
        AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S) := by
  obtain ⟨gW, _, hgW⟩ := ProjectiveSpace.exists_isIso_isPullback_lineInfinityChart S
  have h : 𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
      AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S =
      gW ≫ ProjectiveSpace.lineInfinityι S ≫ ProjectiveSpace.lineSwap S := by
    rw [ProjectiveSpace.toRelativeProjectiveSpace_eq, ← Category.assoc, ← hgW.w,
      Category.assoc]
  rw [h]
  infer_instance

omit [HasKummerClass.IsNormalized Λ] in
/-- **The class of the zero section of the standard chart.** Let `s` be the zero section of
`𝔸¹_S`, embedded in `ℙ¹_S` by the standard chart `j : 𝔸¹_S ⟶ ℙ¹_S`. A class `γ` with supports on
`j ∘ s` which restricts along `j` to the Kummer boundary `∂κ(t)` of the coordinate forgets
supports to `σ^*(-h)`, the pullback along the swap `σ` of the auxiliary hyperplane class
(`AlgebraicGeometry.Etale.projectiveLineHyperplaneClassAux`). -/
theorem comp_counit_eq_lineSwap_projectiveLineHyperplaneClassAux
    (γ : constantComplex Λ ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
      (R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
          AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)_![ModuleCat.{u + 1} Λ]).obj
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
          AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)^![Λ]).obj
            ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)))
    (hγ : restrictSupportedClass Λ (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
        _ _ (𝟙 _) (isPullback_id_comp_of_mono _ _)
        (leftDerivedUpperStarConstantComplexIso Λ _).inv
        (leftDerivedUpperStarTateTwoIso Λ _) γ =
      shiftSupportedClass Λ _ 2 (kummerBoundary Λ (AffineSpace.coord S (ULift.up 0)))) :
    γ ≫ (rightDerivedUpperShriekAdjunction Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
          AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).counit.app
        ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧) =
      (leftDerivedUpperStarConstantComplexIso Λ (ProjectiveSpace.lineSwap S)).inv ≫
        (L((ProjectiveSpace.lineSwap S)^*[ModuleCat.{u + 1} Λ])).map
          (projectiveLineHyperplaneClassAux Λ S) ≫
        (leftDerivedUpperStarTateTwoIso Λ (ProjectiveSpace.lineSwap S)).hom := by
  obtain ⟨gW, _, hgW⟩ := ProjectiveSpace.exists_isIso_isPullback_lineInfinityChart S
  have hσ : IsPullback gW (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
      {AffineSpace.coord S (ULift.up 0)} ≫
        AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
      (ProjectiveSpace.lineInfinityι S) (ProjectiveSpace.lineSwap S) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Category.assoc, ← ProjectiveSpace.lineInfinityChart_eq]
      exact hgW.w⟩
  have key : γ = restrictSupportedClass Λ (ProjectiveSpace.lineSwap S)
      (ProjectiveSpace.lineInfinityι S) _ gW hσ
      (leftDerivedUpperStarConstantComplexIso Λ _).inv
      (leftDerivedUpperStarTateTwoIso Λ _)
      (chartBoundarySupportedClass Λ (ProjectiveSpace.lineInfinityOpen S)
        (ProjectiveSpace.coordRatio (Option (ULift.{u} (Fin 1))) S (some ⟨0⟩) none)) := by
    refine restrictSupportedClass_injective_of_isOpenImmersion Λ _
      (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
      (leftDerivedUpperStarTateTwoIso Λ _) ?_
    rw [hγ]
    exact ((restrictSupportedClass_comp_tateShift Λ (c := 1)
      (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S) (ProjectiveSpace.lineSwap S)
      (ProjectiveSpace.lineInfinityChart S) (ProjectiveSpace.lineInfinityChart_eq S) _ _ _ gW hσ
      (𝟙 _) (isPullback_id_comp_of_mono _ _) gW hgW _).symm.trans
      (restrictSupportedClass_lineInfinityChart_chartBoundarySupportedClass Λ S gW hgW)).symm
  rw [key, restrictSupportedClass_comp_counit, ← chartBoundaryClass_eq,
    projectiveLineHyperplaneClassAux]

end ZeroSection

end Etale

end AlgebraicGeometry
