/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapTraceTransport
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineAdjunction

/-!
# The trace of the projective line is nondegenerate on the direct image

Let `q : P = ℙ¹_S ⟶ S` be the projective line over a scheme `S` on which the exponent of the
finite coefficient ring `Λ` is invertible and `T = Λ(1)[2]`. There is a trace `t : Rq_* T ⟶ I`
such that for all complexes `N` on `P` and `K` on `S`, the map `γ ↦ Rq_* γ ≫ π⁻¹ ≫ (t ⊗ᴸ K)`
from `N ⟶ T ⊗ᴸ Lq^* K` to `Rq_* N ⟶ I ⊗ᴸ K` is a bijection, where `π` is the projection map of
`Rq_*` (`AlgebraicGeometry.Etale.exists_bijective_rightDerivedLowerStar_map_comp_trace`).

## Implementation details

The trace is `AlgebraicGeometry.Etale.projectiveLineTrace`, and the statement is the
projective-line adjunction `Rq_! ⊣ Lq^*(1)[2]`
(`AlgebraicGeometry.Etale.exists_projectiveLineAdjunction`) read through `Rq_! ≅ Rq_*`. As in
`WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineAdjunction`, the proof is
elaborated with the instances of that file, so that the kernel compares syntactically equal
terms. The trace and its target are kept existential, so that the statement does not depend on
the monoidal structure chosen there.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

-- The instances of `WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineAdjunction`,
-- so that the counit of the projective-line adjunction elaborates as there.
attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [local instance] leftDerivedUpperStarMonoidal _root_.DerivedCategory.braidedCategory'

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ] (S : Scheme.{u}) [HasInvertibleExponent Λ S]

/-- **Nondegeneracy of the trace of the projective line.** There is a trace
`t : Rq_* Λ(1)[2] ⟶ I` such that for all complexes `N` on `P = ℙ¹_S` and `K` on `S`, the map
`γ ↦ Rq_* γ ≫ π⁻¹ ≫ (t ⊗ᴸ K)` is a bijection from `N ⟶ Λ(1)[2] ⊗ᴸ Lq^* K` to
`Rq_* N ⟶ I ⊗ᴸ K`, where `π` is the projection map of `Rq_*`. -/
theorem exists_bijective_rightDerivedLowerStar_map_comp_trace :
    haveI := isIso_rightDerivedLowerStarProjectionMap_of_finite Λ
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
    ∃ (I : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
      (t : (R(((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))_*[ModuleCat.{u + 1} Λ])).obj
        ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧) ⟶ I),
      ∀ (N : _root_.DerivedCategory
          (Sheaf ℙ(Option (ULift.{u} (Fin 1)); S).smallEtaleTopology (ModuleCat.{u + 1} Λ)))
        (K : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))),
        Function.Bijective fun γ : N ⟶
            ((-⊗ᴸ-(ℙ(Option (ULift.{u} (Fin 1)); S))[ModuleCat.{u + 1} Λ]).obj
              ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)).obj
              ((L(((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))^*[ModuleCat.{u + 1} Λ])).obj K) ↦
          (R(((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))_*[ModuleCat.{u + 1} Λ])).map γ ≫
            (inv (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ)
              (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).app
                ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)).app K) :) ≫
            ((-⊗ᴸ-(S)[ModuleCat.{u + 1} Λ]).map t).app K := by
  obtain ⟨adj, hadj⟩ := exists_projectiveLineAdjunction Λ S
  have := isIso_rightDerivedLowerStarProjectionMap_of_finite Λ
    (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
  have := isIso_projectionMap_of_finite Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
  have ht := rightDerivedLowerShriekIsoRightDerivedLowerStar_inv_app_projectiveLineLowerShriekTrace
    Λ S
  refine ⟨_, (projectiveLineTrace Λ S : _ ⟶ 𝟙_ _), fun N K ↦ ?_⟩
  have ht' : projectiveLineLowerShriekTrace Λ S =
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
        (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom.app
          ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧) ≫
        (projectiveLineTrace Λ S : _ ⟶ 𝟙_ _) := by
    rw [← ht]
    exact (Iso.hom_inv_id_app_assoc _ _ _).symm
  have h₁ : projectiveLineCounit Λ S K = lowerShriekTraceCounit Λ
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
      ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)
      (projectiveLineLowerShriekTrace Λ S)
      (G := L(((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))^*[ModuleCat.{u + 1} Λ]) ⋙
        twistShift Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1) (projectiveLineTwistShiftIso Λ S) K :=
    rfl
  have h₂ : lowerShriekTraceCounit Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
      ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)
      (projectiveLineLowerShriekTrace Λ S)
      (G := L(((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))^*[ModuleCat.{u + 1} Λ]) ⋙
        twistShift Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1) (projectiveLineTwistShiftIso Λ S) K =
      (R((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))_![ModuleCat.{u + 1} Λ]).map
          (projectiveLineTwistShiftIso Λ S K).hom ≫
        (inv (((projectionMap (ModuleCat.{u + 1} Λ) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).app
          ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)).app K) :) ≫
        projectiveLineLowerShriekTrace Λ S ▷ K ≫ (λ_ K).hom :=
    rfl
  exact Adjunction.bijective_map_comp_inv_comp_whiskerRight_of_counit_eq adj
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) (projectiveLineTwistShiftIso Λ S K) _ _
    (projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar
      (ModuleCat.{u + 1} Λ) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
      ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧) K) _ ht'
    ((hadj K).trans (h₁.trans h₂)) N (hπ₀ := NatIso.isIso_app_of_isIso _ _)
    (hπ'₀ := NatIso.isIso_app_of_isIso _ _)

end Etale

end AlgebraicGeometry
