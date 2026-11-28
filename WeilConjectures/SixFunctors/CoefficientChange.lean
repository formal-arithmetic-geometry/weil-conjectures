/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.CoefficientReduction
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.LowerShriekBaseChangeMap
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.LowerStar
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.ComparisonUpperShriek
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LocalizationFiniteTor
import WeilConjectures.Mathlib.CategoryTheory.Comma.Arrow

/-!
# Change of coefficients and the basic operations

This file assembles the compatibilities of the coefficient changes with the basic operations of
`WeilConjectures.SixFunctors.CoefficientReduction` into the main statement
`AlgebraicGeometry.coefficientChangeCompatibility`, and proves the remaining one, the pro-étale
reduction `Λ ⧸ (ϖ)ⁿ → Λ ⧸ (ϖ)ᵐ` between finite quotients
(`AlgebraicGeometry.ProEtale.finiteReductionCompatibility`).

## Main statements

- `AlgebraicGeometry.ProEtale.finiteReductionCompatibility`: the pro-étale reduction between
  finite quotients commutes with the basic operations on `Dctf`.
- `AlgebraicGeometry.coefficientChangeCompatibility`: the reduction of coefficients commutes with
  the basic operations.

## Implementation details

The pro-étale reduction between finite quotients is proved here rather than with the other
coefficient changes: it uses the pro-étale projection formula for bounded complexes
(`AlgebraicGeometry.ProEtale.isIso_rightDerivedLowerStarExtendScalarsMap_app`), which is
downstream of `WeilConjectures.SixFunctors.CoefficientReduction`.
-/

@[expose] public section

-- Elaborate the derived-category proofs sequentially to bound memory use.
set_option Elab.async false

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

attribute [local instance 2000] CommRing.toRing

namespace ProEtale

variable {Λ : Type (u + 1)} [CommRing Λ]

/-- The reduction `K ↦ K ⊗ᴸ (Λ ⧸ J)_X` of pro-étale complexes is the derived extension of scalars
along `Λ → Λ ⧸ J` followed by restriction of scalars. -/
noncomputable def reductionModIdealIsoExtendScalarsRestrictScalars (J : Ideal Λ) (X : Scheme.{u}) :
    DerivedCategory.reductionModIdeal (Scheme.ProEt.topology X) J ≅
      L(sheafExtendScalars (algebraMap Λ (Λ ⧸ J)) X) ⋙
        Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X) (Ideal.Quotient.mk J) :=
  (-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]).flip.mapIso
      ((DerivedCategory.singleFunctor _ 0).mapIso
        ((constantSheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} Λ)).mapIso
          (ModuleCat.restrictScalarsQuotientMkUnitIso J).symm) ≪≫
        (derivedSingleSheafRestrictScalarsUnitIso Λ (Λ ⧸ J) X).symm) ≪≫
    (leftDerivedTensorRightIso _).symm ≪≫
    asIso (leftDerivedSheafExtendScalarsProjection Λ (Λ ⧸ J) X)

/-- Reduction `Λ → Λ ⧸ (ϖ)ⁿ` commutes with the basic operations of the pro-étale derived
categories. -/
theorem reductionCompatibility {ϖ : Λ} (hϖ : ϖ ∈ nonZeroDivisors Λ) (n : ℕ) :
    ReductionCompatibility.{u} Λ (Ideal.span {ϖ}) n where
  exists_isDerivedBaseChange X := Sheaf.exists_isDerivedBaseChange _ _
  leftDerivedUpperStar f L Ln η hη :=
    exists_isDerivedBaseChange_leftDerivedUpperStar _ f L Ln η hη
  rightDerivedLowerShriekOfCompactification c K Kn η hη :=
    exists_isDerivedBaseChange_rightDerivedLowerShriekOfCompactification_of_isIso _ _ c K Kn η hη
      (isIso_rightDerivedLowerStarExtendScalarsMap_app_quotient_span_pow hϖ n _ _)
  exchange sq c K Kn η hη := by
    obtain ⟨e⟩ := nonempty_iso_leftDerivedSheafExtendScalars_of_isDerivedBaseChange _ _ _ hη
    obtain ⟨a⟩ :=
      nonempty_arrowIso_extendScalars_rightDerivedLowerShriekOfCompactificationBaseChangeMap
        _ _ sq c K (isIso_rightDerivedLowerStarExtendScalarsMap_app_quotient_span_pow hϖ n _ _)
        (isIso_rightDerivedLowerStarExtendScalarsMap_app_quotient_span_pow hϖ n _ _)
    exact ⟨Arrow.isoOfNatIso (reductionModIdealIsoExtendScalarsRestrictScalars _ _) (Arrow.mk _) ≪≫
      (Sheaf.derivedRestrictScalars _ _).mapArrow.mapIso (a ≪≫ Arrow.isoMapApp
        (rightDerivedLowerShriekOfCompactificationBaseChangeMap (ModuleCat.{u + 1} _) sq c)
        (𝟭 _) e)⟩
  derivedTensor K L Kn Ln η η' hη hη' :=
    exists_isDerivedBaseChange_derivedTensor _ K L Kn Ln η η' hη hη'
  rightDerivedLowerStar f K Kn η hη :=
    exists_isDerivedBaseChange_rightDerivedLowerStar_of_isIso _ _ f K Kn η hη
      (isIso_rightDerivedLowerStarExtendScalarsMap_app_quotient_span_pow hϖ n f K)
  derivedHom K L Kn Ln η η' hη hη' :=
    exists_isDerivedBaseChange_derivedHom_quotient_span_pow _ hϖ n hη hη'
  rightDerivedUpperShriek f _ _ _ L Ln η hη :=
    exists_isDerivedBaseChange_rightDerivedUpperShriek_quotient_span_pow hϖ n f L Ln η hη

set_option maxHeartbeats 400000 in
-- Unifying the base change maps of the two compactifications in `exchange` is slow.
/-- The common-stage scalar extension `𝒪_E → 𝒪_{E'}` commutes with the basic operations of the
pro-étale derived categories. -/
theorem scalarExtensionCompatibility (l : ℕ) [Fact l.Prime] (E E' : Type) [Field E]
    [Field E'] [Algebra E (PadicAlgCl l)] [Algebra E' (PadicAlgCl l)] [Algebra E E']
    [IsScalarTower E E' (PadicAlgCl l)] [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] E (PadicAlgCl l)]
    [FiniteDimensional ℚ_[l] E] [Algebra ℚ_[l] E'] [IsScalarTower ℚ_[l] E' (PadicAlgCl l)]
    [FiniteDimensional ℚ_[l] E'] [Small.{u + 1} E] [Small.{u + 1} E'] :
    ScalarExtensionCompatibility.{u} l E E' where
  leftDerivedUpperStar f L _ L' η hη :=
    exists_isDerivedBaseChange_leftDerivedUpperStar _ f L L' η hη
  derivedTensor K L _ _ K' L' η η' hη hη' :=
    exists_isDerivedBaseChange_derivedTensor _ K L K' L' η η' hη hη'
  rightDerivedLowerShriekOfCompactification c K _ K' η hη := by
    let := (PadicAlgCl.integersShrinkMap.{0, u} l E E').toAlgebra
    exact exists_isDerivedBaseChange_rightDerivedLowerShriekOfCompactification_of_isIso _ _ c K
      K' η hη (isIso_rightDerivedLowerStarExtendScalarsMap_app_integersShrinkMap l E E' _ _)
  exchange {X' X Y' Y g' f' f g} sq c K _ K' η hη := by
    let := (PadicAlgCl.integersShrinkMap.{0, u} l E E').toAlgebra
    let R := Shrink.{u + 1} (PadicAlgCl.integers l E)
    let S := Shrink.{u + 1} (PadicAlgCl.integers l E')
    obtain ⟨e⟩ := nonempty_iso_leftDerivedSheafExtendScalars_of_isDerivedBaseChange R S X hη
    have h₁ := isIso_rightDerivedLowerStarExtendScalarsMap_app_integersShrinkMap l E E' c.g
      (D((c.i)_!open[ModuleCat.{u + 1} R]).obj K)
    have h₂ := isIso_rightDerivedLowerStarExtendScalarsMap_app_integersShrinkMap l E E'
      (c.ofIsPullback sq).g
      (D(((c.ofIsPullback sq).i)_!open[ModuleCat.{u + 1} R]).obj
        (L((g')^*[ModuleCat.{u + 1} R]).obj K))
    obtain ⟨a⟩ :=
      nonempty_arrowIso_extendScalars_rightDerivedLowerShriekOfCompactificationBaseChangeMap
        R S sq c K h₁ h₂
    exact Sheaf.exists_isDerivedBaseChange_comp_eq_of_arrowIso _ _
      (leftDerivedSheafExtendScalarsAdjunction R S Y') _ _ ⟨a ≪≫ Arrow.isoMapApp
        (rightDerivedLowerShriekOfCompactificationBaseChangeMap (ModuleCat.{u + 1} S) sq c) (𝟭 _) e⟩
  rightDerivedLowerStar f K K' η hη := by
    let := (PadicAlgCl.integersShrinkMap.{0, u} l E E').toAlgebra
    exact exists_isDerivedBaseChange_rightDerivedLowerStar_of_isIso _ _ f K K' η hη
      (isIso_rightDerivedLowerStarExtendScalarsMap_app_integersShrinkMap l E E' f K)

set_option maxHeartbeats 1600000 in
-- Unifying the base change maps of the two compactifications in `exchange` is slow.
/-- Reduction `Λ ⧸ (ϖ)ⁿ → Λ ⧸ (ϖ)ᵐ` between finite quotients commutes with the basic operations
of the pro-étale derived categories on `Dctf`, when `Λ ⧸ (ϖ)ⁿ` is finite. -/
theorem finiteReductionCompatibility {ϖ : Λ} {m n : ℕ} (h : m ≤ n)
    [Finite (Λ ⧸ Ideal.span {ϖ} ^ n)] : FiniteReductionCompatibility.{u} Λ (Ideal.span {ϖ}) h where
  leftDerivedUpperStar f L _ L' η hη :=
    exists_isDerivedBaseChange_leftDerivedUpperStar _ f L L' η hη
  derivedTensor K L _ _ K' L' η η' hη hη' :=
    exists_isDerivedBaseChange_derivedTensor _ K L K' L' η η' hη hη'
  rightDerivedLowerShriekOfCompactification c K hK K' η hη := by
    let := (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := Ideal.span {ϖ}) h)).toAlgebra
    exact exists_isDerivedBaseChange_rightDerivedLowerShriekOfCompactification_of_isIso _ _ c K
      K' η hη (isIso_rightDerivedLowerStarExtendScalarsMap_app _ _ c.g c.i hK)
  exchange {X' X Y' Y g' f' f g} sq c K hK K' η hη := by
    let := (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := Ideal.span {ϖ}) h)).toAlgebra
    obtain ⟨e⟩ := nonempty_iso_leftDerivedSheafExtendScalars_of_isDerivedBaseChange
      (Λ ⧸ Ideal.span {ϖ} ^ n) (Λ ⧸ Ideal.span {ϖ} ^ m) X hη
    obtain ⟨a⟩ :=
      nonempty_arrowIso_extendScalars_rightDerivedLowerShriekOfCompactificationBaseChangeMap
        (Λ ⧸ Ideal.span {ϖ} ^ n) (Λ ⧸ Ideal.span {ϖ} ^ m) sq c K
      (isIso_rightDerivedLowerStarExtendScalarsMap_app _ _ c.g c.i hK)
      (isIso_rightDerivedLowerStarExtendScalarsMap_app _ _ (c.ofIsPullback sq).g
        (c.ofIsPullback sq).i (constructibleFiniteTor_leftDerivedFunctor_upperStar_obj g' hK))
    exact Sheaf.exists_isDerivedBaseChange_comp_eq_of_arrowIso _ _
      (leftDerivedSheafExtendScalarsAdjunction (Λ ⧸ Ideal.span {ϖ} ^ n) (Λ ⧸ Ideal.span {ϖ} ^ m) Y')
      _ _ ⟨a ≪≫ Arrow.isoMapApp (rightDerivedLowerShriekOfCompactificationBaseChangeMap
        (ModuleCat.{u + 1} (Λ ⧸ Ideal.span {ϖ} ^ m)) sq c) (𝟭 _) e⟩

end ProEtale

/-- The statement that reduction of coefficients commutes with the basic operations, assembled from
its parts:

* `reduction`, `proEtaleReduction`: for a nonzerodivisor `ϖ` of `Λ` (for `Λ = 𝒪_E` a
  uniformizer, so that `Λ → Λ ⧸ (ϖ)ⁿ` is `𝒪_E → A_{E,n}`), reduction modulo `(ϖ)ⁿ` commutes with
  derived pullback, derived tensor product, ordinary and compact-support direct image, internal
  Hom with arbitrary first variable and the exceptional inverse image `Rf^!`, in the étale and
  in the pro-étale model; it is compatible with the projection map, with the unit and counit of
  `Rf_! ⊣ Rf^!` (étale) and with the compact-support exchange map (pro-étale);
* `finiteReduction`, `proEtaleFiniteReduction`: the reduction `Λ ⧸ (ϖ)ⁿ → Λ ⧸ (ϖ)ᵐ` between
  finite quotients (for `Λ = 𝒪_E`, the reduction `A_{E,n} → A_{E,m}`; the ring `Λ ⧸ (ϖ)` is
  assumed finite) commutes with derived pullback, tensor product and compact-support direct
  image on `Dctf`, compatibly with the projection map (étale) and the exchange map
  (pro-étale), and with internal Hom for site-perfect first variable (étale);
* `scalarExtension`, `proEtaleScalarExtension`: the common-stage scalar extension
  `𝒪_E → 𝒪_{E'}` commutes with the same operations, the projection map (étale) and the exchange
  map (pro-étale), and, in the étale model, also after rationalization. -/
structure CoefficientChangeCompatibility : Prop where
  /-- Reduction `Λ → Λ ⧸ (ϖ)ⁿ` and the étale operations. -/
  reduction {Λ : Type (u + 1)} [CommRing Λ] {ϖ : Λ} (hϖ : ϖ ∈ nonZeroDivisors Λ) (n : ℕ) :
    Etale.ReductionCompatibility.{u} Λ (Ideal.span {ϖ}) n
  /-- Reduction `Λ → Λ ⧸ (ϖ)ⁿ` and the pro-étale operations. -/
  proEtaleReduction {Λ : Type (u + 1)} [CommRing Λ] {ϖ : Λ} (hϖ : ϖ ∈ nonZeroDivisors Λ)
    (n : ℕ) : ProEtale.ReductionCompatibility.{u} Λ (Ideal.span {ϖ}) n
  /-- Reduction `Λ ⧸ (ϖ)ⁿ → Λ ⧸ (ϖ)ᵐ` between finite quotients and the étale operations. -/
  finiteReduction {Λ : Type (u + 1)} [CommRing Λ] {ϖ : Λ} (hϖ : ϖ ∈ nonZeroDivisors Λ)
    {m n : ℕ} (h : m ≤ n) [Finite (Λ ⧸ Ideal.span {ϖ})] :
    Etale.FiniteReductionCompatibility.{u} Λ (Ideal.span {ϖ}) h
  /-- Common-stage scalar extension `𝒪_E → 𝒪_{E'}`, and rationalization. -/
  scalarExtension (l : ℕ) [Fact l.Prime] (E E' : Type) [Field E] [Field E']
    [Algebra E (PadicAlgCl l)] [Algebra E' (PadicAlgCl l)] [Algebra E E']
    [IsScalarTower E E' (PadicAlgCl l)] [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] E (PadicAlgCl l)]
    [FiniteDimensional ℚ_[l] E] [Algebra ℚ_[l] E'] [IsScalarTower ℚ_[l] E' (PadicAlgCl l)]
    [FiniteDimensional ℚ_[l] E'] [Small.{u + 1} E] [Small.{u + 1} E'] :
    Etale.ScalarExtensionCompatibility.{u} l E E'
  /-- Reduction `Λ ⧸ (ϖ)ⁿ → Λ ⧸ (ϖ)ᵐ` between finite quotients and the pro-étale operations. -/
  proEtaleFiniteReduction {Λ : Type (u + 1)} [CommRing Λ] {ϖ : Λ}
    (hϖ : ϖ ∈ nonZeroDivisors Λ) {m n : ℕ} (h : m ≤ n)
    [Finite (Λ ⧸ Ideal.span {ϖ})] :
    ProEtale.FiniteReductionCompatibility.{u} Λ (Ideal.span {ϖ}) h
  /-- Common-stage scalar extension `𝒪_E → 𝒪_{E'}` and the pro-étale operations. -/
  proEtaleScalarExtension (l : ℕ) [Fact l.Prime] (E E' : Type) [Field E] [Field E']
    [Algebra E (PadicAlgCl l)] [Algebra E' (PadicAlgCl l)] [Algebra E E']
    [IsScalarTower E E' (PadicAlgCl l)] [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] E (PadicAlgCl l)]
    [FiniteDimensional ℚ_[l] E] [Algebra ℚ_[l] E'] [IsScalarTower ℚ_[l] E' (PadicAlgCl l)]
    [FiniteDimensional ℚ_[l] E'] [Small.{u + 1} E] [Small.{u + 1} E'] :
    ProEtale.ScalarExtensionCompatibility.{u} l E E'


/-- Basic operations and coefficient reduction: reduction `𝒪_E → A_{E,n}` commutes with derived
pullback, tensor, ordinary direct image and compact-support direct image; finite reduction
`A_{E,n} → A_{E,m}` commutes with pullback, tensor and compact-support direct image on the
finite-Tor domains; internal Hom commutes with reduction for arbitrary first variables, and
between finite quotients for site-perfect first variables; the same operations commute with
rationalization and common-stage scalar extension. Here `𝒪_E` is generalised to a commutative
ring `Λ` with a nonzerodivisor `ϖ` (with `Λ ⧸ (ϖ)` finite for the reductions between finite
quotients, as for `𝒪_E`), and both the étale and the pro-étale model are covered. -/
theorem coefficientChangeCompatibility : CoefficientChangeCompatibility.{u} where
  reduction := Etale.reductionCompatibility
  proEtaleReduction := ProEtale.reductionCompatibility
  finiteReduction := by
    intro Λ _ ϖ _ m n h _
    have := Ideal.finite_quotient_pow (Submodule.fg_span_singleton ϖ) n
    exact Etale.finiteReductionCompatibility h
  scalarExtension := Etale.scalarExtensionCompatibility
  proEtaleFiniteReduction := by
    intro Λ _ ϖ _ m n h _
    have := Ideal.finite_quotient_pow (Submodule.fg_span_singleton ϖ) n
    exact ProEtale.finiteReductionCompatibility h
  proEtaleScalarExtension := ProEtale.scalarExtensionCompatibility

namespace ProEtale

set_option hygiene false in
/-- The derived category `D(X_proét, Λ)` of pro-étale sheaves of `Λ`-modules on `X`. -/
local notation "𝐃(" X ", " Λ ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} Λ))

variable {Λ : Type (u + 1)} [CommRing Λ] {I : Ideal Λ}
  {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- Restriction of scalars `D(X_proét, Λ/Iⁿ) ⥤ D(X_proét, Λ)` along the quotient map. -/
local notation "𝐑𝐞𝐬[" X ", " n "]" =>
  Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X) (Ideal.Quotient.mk (I ^ n))

/-- Compatibility of the reduction `Λ → Λ/Iⁿ` with the compact-support exchange transformation.
For an ideal `I` of `Λ` generated by a nonzerodivisor, a cartesian square `g' ≫ f = f' ≫ g`, a
compactification `c` of `f` and `K ∈ D(X_proét, Λ)` with a reduction `K_n = K ⊗ᴸ_Λ Λ/Iⁿ`, the
reduction modulo `Iⁿ` of the exchange map `Ex_!(c)` at `K` is isomorphic, as an arrow, to the
restriction of scalars of the exchange map `Ex_!(c)` over `Λ/Iⁿ` at `K_n`. -/
theorem nonempty_arrowIso_reductionModIdeal_rightDerivedLowerShriekOfCompactificationBaseChangeMap
    (hI : ∃ ϖ ∈ nonZeroDivisors Λ, I = Ideal.span {ϖ})
    (n : ℕ) (sq : IsPullback g' f' f g) (c : Compactification f) (K : 𝐃(X, Λ))
    (Kn : 𝐃(X, Λ ⧸ I ^ n)) (η : K ⟶ 𝐑𝐞𝐬[X, n].obj Kn) (hη : Sheaf.IsDerivedBaseChange η) :
    Nonempty (Arrow.mk
        ((_root_.DerivedCategory.reductionModIdeal (Scheme.ProEt.topology Y') (I ^ n)).map
        ((rightDerivedLowerShriekOfCompactificationBaseChangeMap (ModuleCat.{u + 1} Λ) sq
          c).app K)) ≅
      Arrow.mk (𝐑𝐞𝐬[Y', n].map ((rightDerivedLowerShriekOfCompactificationBaseChangeMap
        (ModuleCat.{u + 1} (Λ ⧸ I ^ n)) sq c).app Kn))) := by
  obtain ⟨ϖ, hϖ, rfl⟩ := hI
  exact (reductionCompatibility hϖ n).exchange sq c K Kn η hη

end ProEtale

end AlgebraicGeometry
