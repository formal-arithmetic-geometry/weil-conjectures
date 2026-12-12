/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineKernelAssembly

/-!
# Diagonal classes of the projective line

Let `q : P = ℙ¹_S ⟶ S`, let `W` with projections `a, b : W ⟶ P` be a fibre product `P ×_S P` and
let `Δ : P ⟶ W` be a section of `a` and `b`. A class
`c : RΔ_* Λ_P ⟶ La^* Lq^* τ` (`τ = Λ_S(1)[2]`) is a *diagonal class* if the braiding of
`La^* Lq^* τ` with itself is trivial and its two integrals, along `a` and along `b` against the
traces obtained from the trace of `q` by base change, are `1`. These are the hypotheses of
`AlgebraicGeometry.Etale.exists_projectiveLineAdjunction_of_class_unit_of_isPullback`, which then
gives an adjunction `Rq_! ⊣ Lq^*(1)[2]` whose unit is the kernel unit of `c`
(`AlgebraicGeometry.Etale.exists_projectiveLineAdjunction_of_isDiagonalClass_unit`).

## Main definitions

* `AlgebraicGeometry.Etale.IsProjectiveLineDiagonalClass`
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

-- As in `WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineKernelAssembly`.
attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [local instance] leftDerivedUpperStarMonoidal _root_.DerivedCategory.braidedCategory'

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ] (S : Scheme.{u}) [HasInvertibleExponent Λ S]

set_option hygiene false in
/-- The projective line `P = ℙ¹_S`. -/
local notation "𝐏" => ℙ(Option (ULift.{u} (Fin 1)); S)

set_option hygiene false in
/-- The object `τ = Λ_S(1)[2]`. -/
local notation "𝛕" => (tateObject Λ S 1)⟦(2 : ℤ)⟧

set_option hygiene false in
/-- The trace `Rq_* Lq^* τ ≅ Rq_* Λ_P(1)[2] ⟶ Λ_S` of the projective line. -/
local notation "𝐭" =>
  ((R(((𝐏 ↘ S))_*[ModuleCat.{u + 1} Λ])).map (leftDerivedUpperStarTateTwoIso Λ (𝐏 ↘ S)).hom ≫
    projectiveLineTrace Λ S :
      (R(((𝐏 ↘ S))_*[ModuleCat.{u + 1} Λ])).obj
        ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕) ⟶ 𝟙_ _)

/-- A class `c : RΔ_* Λ_P ⟶ La^* Lq^* τ` on a fibre square `W = P ×_S P` of the projective line
`q : P ⟶ S`, along an arbitrary map `Δ : P ⟶ W` (in practice the diagonal), is a *diagonal
class* if the braiding of `La^* Lq^* τ` with itself is trivial and its integrals along `a` and
along `b`, against the traces obtained from the trace of `q` by base change, are `1`. -/
def IsProjectiveLineDiagonalClass {W : Scheme.{u}} {a b : W ⟶ 𝐏}
    (sq : IsPullback b a (𝐏 ↘ S) (𝐏 ↘ S)) (Δ : 𝐏 ⟶ W)
    [∀ M, IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a)
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
        sq.w rfl) M)]
    [∀ M, IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) b)
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
        sq.w rfl).symm M)]
    (c : (R((Δ)_*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ⟶
      (L((a)^*[ModuleCat.{u + 1} Λ])).obj ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕)) :
    Prop :=
  letI := leftDerivedUpperStarBraidedModuleCat Λ a
  (β_ ((L((a)^*[ModuleCat.{u + 1} Λ])).obj ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕))
      ((L((a)^*[ModuleCat.{u + 1} Λ])).obj
        ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕))).hom = 𝟙 _ ∧
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).unit.app (𝟙_ _) ≫
      (R((a)_*[ModuleCat.{u + 1} Λ])).map (η (L((a)^*[ModuleCat.{u + 1} Λ])) ≫
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ).unit.app (𝟙_ _) ≫
          (R((Δ)_*[ModuleCat.{u + 1} Λ])).map (η (L((Δ)^*[ModuleCat.{u + 1} Λ]))) ≫ c) ≫
        (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
          sq.w rfl).hom.app 𝛕) ≫
      Adjunction.kernelTraceA (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a)
        (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
          sq.w rfl) _ 𝐭 = 𝟙 _ ∧
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) b).unit.app (𝟙_ _) ≫
      (R((b)_*[ModuleCat.{u + 1} Λ])).map (η (L((b)^*[ModuleCat.{u + 1} Λ])) ≫
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ).unit.app (𝟙_ _) ≫
          (R((Δ)_*[ModuleCat.{u + 1} Λ])).map (η (L((Δ)^*[ModuleCat.{u + 1} Λ]))) ≫ c)) ≫
      Adjunction.kernelTraceA (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) b)
        (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
          sq.w rfl).symm _ 𝐭 = 𝟙 _

/-- **The projective-line adjunction from a diagonal class, with its unit.** For a diagonal class
`c` on a fibre square `W = P ×_S P`, the adjunction `Rq_! ⊣ Lq^*(1)[2]` of
`AlgebraicGeometry.Etale.exists_projectiveLineAdjunction_of_class_unit_of_isPullback` exists, with
unit the kernel unit of `c` followed by `Rq_* ≅ Rq_!`, `Lq^* τ ≅ Λ_P(1)[2]` and `γ⁻¹`. -/
theorem exists_projectiveLineAdjunction_of_isDiagonalClass_unit {W : Scheme.{u}}
    {a b : W ⟶ 𝐏} (sq : IsPullback b a (𝐏 ↘ S) (𝐏 ↘ S)) [IsProper a] (Δ : 𝐏 ⟶ W)
    [IsClosedImmersion Δ] (hΔ : Δ ≫ a = Δ ≫ b)
    [hA : ∀ M, IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a)
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
        sq.w rfl) M)]
    [hB : ∀ M, IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) b)
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
        sq.w rfl).symm M)]
    (c : (R((Δ)_*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ⟶
      (L((a)^*[ModuleCat.{u + 1} Λ])).obj ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕))
    (hc : IsProjectiveLineDiagonalClass Λ S sq Δ c)
    (t : (R((𝐏 ↘ S))_![ModuleCat.{u + 1} Λ]).obj ((tateObject Λ 𝐏 1)⟦(2 : ℤ)⟧) ⟶ 𝟙_ _)
    (ht : (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (𝐏 ↘ S)).inv.app
        ((tateObject Λ 𝐏 1)⟦(2 : ℤ)⟧) ≫ t =
      (projectiveLineTrace Λ S :
        (R(((𝐏 ↘ S))_*[ModuleCat.{u + 1} Λ])).obj ((tateObject Λ 𝐏 1)⟦(2 : ℤ)⟧) ⟶ 𝟙_ _))
    (γ : L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ]) ⋙ twistShift Λ 𝐏 1 ≅
      L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ]) ⋙
        (-⊗ᴸ-(𝐏)[ModuleCat.{u + 1} Λ]).obj ((tateObject Λ 𝐏 1)⟦(2 : ℤ)⟧)) :
    letI := leftDerivedUpperStarBraidedModuleCat Λ a
    ∃ adj : R((𝐏 ↘ S))_![ModuleCat.{u + 1} Λ] ⊣
        L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ]) ⋙ twistShift Λ 𝐏 1, ∀ K, adj.unit.app K =
      (Adjunction.kernelAdjunctionUnit
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a)
          (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
            sq.w rfl)
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ)
          (leftDerivedUpperStarSectionSquareIso (ModuleCat.{u + 1} Λ) a b Δ hΔ)
          ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕)
          (Adjunction.kernelOfClass (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ)
            c)).app K ≫
        (L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ]) ⋙
            tensorLeft ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕)).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
            (𝐏 ↘ S)).inv.app K) ≫
        ((-⊗ᴸ-(𝐏)[ModuleCat.{u + 1} Λ]).map (leftDerivedUpperStarTateTwoIso Λ (𝐏 ↘ S)).hom).app
          ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj
            ((R((𝐏 ↘ S))_![ModuleCat.{u + 1} Λ]).obj K)) ≫
        γ.inv.app ((R((𝐏 ↘ S))_![ModuleCat.{u + 1} Λ]).obj K) :=
  (exists_projectiveLineAdjunction_of_class_unit_of_isPullback Λ S sq Δ hΔ c hc.1 hc.2.1 hc.2.2 t
    ht γ).imp fun _ h ↦ h.2

end Etale

end AlgebraicGeometry
