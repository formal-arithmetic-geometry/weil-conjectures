/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SupportedRestriction
public import WeilConjectures.Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import WeilConjectures.TraceFormula.CurveLocal.ExchangeRestriction
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalTerm

/-!
# The trace class through the supported restriction, finite coefficients

Let `c = (C, c₁, c₂, u)` be a cohomological correspondence on `K ∈ Dctf(X, Λ)`, with support
`c = (c₁, c₂) : C ⟶ X ×_s X`, fixed scheme `ι : Fix(c) ⟶ C` and `d : Fix(c) ⟶ X`, so that the
square `ι ≫ c = d ≫ Δ` is cartesian, and put `P = K ⊠ 𝔻_X K`. This file shows that the trace
class factors through the étale exchange restriction `ρ_P : Lι^* Rc^! P ⟶ Rd^! LΔ^* P`
(`AlgebraicGeometry.Etale.exchangeRestriction`), the supported restriction of the local terms:
```
Tr_c(u) : Λ_Fix(c) ≅ Lι^* Λ_C --Lι^* [u]--> Lι^* Rc^! P --ρ_P--> Rd^! LΔ^* P --ev--> ω_Fix(c),
```
where `[u]` is the mate of `u` read through external duality and `ev` is the evaluation
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_eq_exchangeRestriction`).
Hence the local term along an open and closed subscheme `j : B ⟶ Fix(c)` vanishes as soon as
`Lj^* ρ_P` does
(`Etale.CohomologicalCorrespondence.localTerm_traceClass_eq_zero_of_exchangeRestriction`).

## Implementation details

The exchange restriction is defined as the `Rd_! ⊣ Rd^!` adjoint of compact-support base change
followed by the counit of `Rc_! ⊣ Rc^!`. The trace class uses instead the `Lι^* ⊣ Rι_*` adjoint
of the unit of `LΔ^* ⊣ RΔ_*` followed by dual base change; the two agree because dual base change
is the conjugate of compact-support base change
(`AlgebraicGeometry.Etale.exchangeRestriction_eq_homEquiv_symm`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

section ExchangeRestriction

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
  {S C X F : Scheme.{u}} {c : C ⟶ S} {Δ : X ⟶ S} {ι : F ⟶ C} {d : F ⟶ X}
  [HasCompactification c] [HasCompactification d] [QuasiCompact d]

/-- Dual base change is the conjugate of compact-support base change. -/
lemma rightDerivedUpperShriekLowerStarBaseChangeIso_eq_conjugateIsoEquiv
    (sq : IsPullback ι d c Δ) :
    rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq =
      conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ c).comp
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ))
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) ι).comp
          (rightDerivedUpperShriekAdjunction Λ d))
        (lowerShriekBaseChangeIso Λ sq).symm := by
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  have := isIso_rightDerivedUpperShriekLowerStarBaseChangeMap Λ sq
  ext1
  refine IsIso.inv_eq_of_hom_inv_id (f := rightDerivedUpperShriekLowerStarBaseChangeMap Λ sq) ?_
  change conjugateEquiv _ _ _ ≫ conjugateEquiv _ _ (inv _) = _
  rw [conjugateEquiv_comp, IsIso.inv_hom_id, conjugateEquiv_id]

/-- The étale exchange restriction is the `Lι^* ⊣ Rι_*` adjoint of `Rc^!` of the unit of
`LΔ^* ⊣ RΔ_*` followed by dual base change `Rc^! RΔ_* ≅ Rι_* Rd^!`. -/
lemma exchangeRestriction_eq_homEquiv_symm (sq : IsPullback ι d c Δ)
    (P : DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    exchangeRestriction Λ sq P =
      ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) ι).homEquiv _ _).symm
        ((R(c)^![Λ]).map
            ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ).unit.app P) ≫
          ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).app _).hom) := by
  rw [exchangeRestriction_eq_homEquiv,
    rightDerivedUpperShriekLowerStarBaseChangeIso_eq_conjugateIsoEquiv,
    ← Adjunction.homEquiv_symm_homEquiv_symm_map_unit_comp_conjugateIsoEquiv
      (rightDerivedUpperShriekAdjunction Λ c)
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ)
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) ι)
      (rightDerivedUpperShriekAdjunction Λ d) (lowerShriekBaseChangeIso Λ sq) P]
  exact Equiv.apply_symm_apply _ _

end ExchangeRestriction

namespace CohomologicalCorrespondence

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K) [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- **The trace class through the supported restriction**: the trace class `Tr_c(u)` is the
composite
```
Λ_Fix(c) ≅ Lι^* Λ_C --Lι^* [u]--> Lι^* Rc^! P --ρ_P--> Rd^! LΔ^* P --ev--> ω_Fix(c)
```
of the mate `[u]` of `u` read through external duality, the exchange restriction `ρ_P` of the
fixed square and the evaluation, `P = K ⊠ 𝔻_X K`. -/
theorem traceClass_eq_exchangeRestriction
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.traceClass hK =
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (fixedSchemeι a c.c₁ c.c₂ c.w)).inv ≫
        (L((fixedSchemeι a c.c₁ c.c₂ c.w)^*[ModuleCat.{u + 1} Λ])).map
          (c.mate ≫ (c.verdierDualityIso hK).hom) ≫
        exchangeRestriction Λ (isPullback_fixedScheme a c.c₁ c.c₂ c.w) _ ≫
        (R(fixedSchemeProj a c.c₁ c.c₂ c.w)^![Λ]).map
          ((diagonalUpperStarExternalProductIso a K _).hom ≫ verdierDualEvaluation Λ a K) ≫
        (rightDerivedUpperShriekDualizingComplexIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a
          (rightDerivedLowerShriekCompIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a)).hom := by
  rw [exchangeRestriction_eq_homEquiv_symm]
  unfold traceClass traceMap evaluationKernel
  refine congrArg (_ ≫ ·) ?_
  exact Adjunction.homEquiv_symm_comp_map_homEquiv _ _
    (rightDerivedUpperShriekLowerStarBaseChangeIso Λ (isPullback_fixedScheme a c.c₁ c.c₂ c.w))
    _ _ _ _

/-- **Vanishing of the local term through the supported restriction**: if the exchange
restriction `ρ_P : Lι^* Rc^! P ⟶ Rd^! LΔ^* P`, `P = K ⊠ 𝔻_X K`, vanishes on the open and closed
subscheme `j : B ⟶ Fix(c)` proper over `s`, then the local term `LT_B(Tr_c(u))` is zero. -/
theorem localTerm_traceClass_eq_zero_of_exchangeRestriction [IsSepClosed Ω]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) {B : Scheme.{u}}
    (j : B ⟶ c.fixedScheme) [IsOpenImmersion j] [IsClosedImmersion j]
    [IsProper (j ≫ c.fixedSchemeHom)]
    (h : (L((j)^*[ModuleCat.{u + 1} Λ])).map (exchangeRestriction Λ
      (isPullback_fixedScheme a c.c₁ c.c₂ c.w)
        (externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K)))) = 0) :
    (c.traceClass hK).localTerm j = 0 := by
  have h' := NatIso.map_eq_zero_of_map_eq_zero
    (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) j ≪≫
      (rightDerivedUpperShriekOpenImmersionIso Λ j).symm) h
  have h₀ : (c.traceClass hK).restrict j = 0 := by
    rw [BorelMooreSection.restrict, Adjunction.sectionRestrict, traceClass_eq_exchangeRestriction]
    simp only [Functor.map_comp, h', zero_comp, comp_zero]
  rw [BorelMooreSection.localTerm, h₀]
  exact (BorelMooreSection.integralAddMonoidHom Λ (j ≫ c.fixedSchemeHom)).map_zero

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
