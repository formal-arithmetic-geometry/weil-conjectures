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
`x₀ = σ ∘ ι : Z ⟶ P`, `ι : Z ⟶ P` the section at infinity. The base change of `σ` along
`ℙ¹_P ⟶ P` is the fibrewise swap followed by `σ × σ`
(`AlgebraicGeometry.ProjectiveSpace.map_lineSwap`), and `σ × σ` fixes the diagonal, hence
fixes `δ` (`AlgebraicGeometry.Etale.cartierKummerCycleClassAux_diagonalLineSwap`). Since `δ`
restricts along `ι` to the hyperplane class of `ℙ¹_Z`
(`AlgebraicGeometry.Etale.cartierKummerCycleClass_diagonal_baseChange`), it restricts along
`x₀` to `σ^* h` on `ℙ¹_Z`, whose trace is therefore `1`. This transfers to `S ≅ Z`.

## Main statements
- `homEquiv_projectiveLineHyperplaneClass_lineSwap_comp_projectiveLineTrace`:
- `AlgebraicGeometry.Etale.homEquiv_projectiveLineHyperplaneClass_lineSwap_comp_projectiveLineTrace`:
- `cartierKummerCycleClassAux_diagonal_lineSwap_baseChange`: the
- `AlgebraicGeometry.Etale.cartierKummerCycleClassAux_diagonal_lineSwap_baseChange`: the
  diagonal class restricts at the point `0` to `σ^*(-h)`.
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

end Etale

end AlgebraicGeometry
