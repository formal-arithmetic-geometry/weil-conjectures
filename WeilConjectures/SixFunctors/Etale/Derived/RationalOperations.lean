/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.BoundedConstructibleUpperShriek
public import WeilConjectures.SixFunctors.Etale.Derived.Stability.LowerShriekTorAmplitude
public import WeilConjectures.SixFunctors.Adic.Reduction

/-!
# The exceptional adjunction at the integral and rational stages

Let `Λ` be a Noetherian domain, complete for a principal ideal `I = (ϖ)` with `Λ ⧸ I` finite of
exponent invertible on a field `k` (the integral stage `Λ = 𝒪_E`, `I = 𝔪_E`), and `M` a submonoid
of `Λ` (the nonzero elements, or the powers of `ϖ`), so that the rational stage is
`Dᵇc(X, E) = Dᵇc(X, 𝒪_E)[M⁻¹]` (`CategoryTheory.Rationalization`). For a separated finite-type
morphism `f : X ⟶ Y` of separated finite-type `k`-schemes this file constructs the
compact-support direct image and the exceptional inverse image on `Dᵇc(-, 𝒪_E)` and
`Dᵇc(-, E)`, with the adjunction `Rf_! ⊣ Rf^!`:

* at the integral stage, the derived completion of `Rf_!` carries `Dᵇc(X, 𝒪_E)` into
  `Dᵇc(Y, 𝒪_E)` (`AlgebraicGeometry.Etale.boundedConstructibleIntegral_rightDerivedLowerShriek`)
  and `Rf^!` preserves `Dᵇc(-, 𝒪_E)`
  (`AlgebraicGeometry.Etale.boundedConstructibleIntegral_rightDerivedUpperShriek`), so that the
  adjunction `Rf_! ⊣ Rf^!` of `D(X_ét, Λ)`, composed with the derived completion, restricts to the
  constructible categories
  (`AlgebraicGeometry.Etale.boundedConstructibleIntegralLowerShriekUpperShriekAdjunction`);
* at the rational stage, the functors and the adjunction are the rationalizations of the integral
  ones (`AlgebraicGeometry.Etale.boundedConstructibleRationalLowerShriekUpperShriekAdjunction`),
  so that the rational `Rf_E^!` is right adjoint to the rational `Rf_{!,E}` with the localized
  units and counits;
* the rational `Rf_E^!` is computed by coefficient passage from the integral formula
  `Rf^! L ≅ 𝔻_X f^*_comp 𝔻_Y L`
  (`AlgebraicGeometry.Etale.nonempty_iso_boundedConstructibleRationalUpperShriek`).

## Implementation notes

The rational internal hom and the rational dualizing object are those obtained by coefficient
passage, that is the images under the localization functor of the integral ones; they are not
introduced as separate functors here, and the formula for `Rf_E^!` is stated on objects coming
from the integral stage, which are all the objects of `Dᵇc(X, E)`. The compatibilities of the
identifications with evaluations, units and counits under finite scalar extension are not
recorded.

The exceptional inverse images at both stages are
`AlgebraicGeometry.Etale.boundedConstructibleIntegralUpperShriek` and
`AlgebraicGeometry.Etale.boundedConstructibleRationalUpperShriek`. As there, the lower shrieks on
`D(-_ét, Λ)` along `f` and the structure morphisms are assumed to be left adjoints, which is how
`Rf^!` on `D(-_ét, Λ)` is defined.

The integral `Rf_!` is the derived completion of the étale one: along non-proper morphisms the
étale `Rf_!` does not preserve derived completeness (see
`WeilConjectures.SixFunctors.Etale.Derived.DerivedComplete`). The completion does not change the
reductions modulo `Iⁿ`, which are computed by the finite-stage `Rf_!`
(`AlgebraicGeometry.Etale.boundedConstructible_and_torAmplitudeIn_rightDerivedLowerShriek`).
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

set_option hygiene false in
/-- The derived category `D(X_ét, Λ)` of étale sheaves of `Λ`-modules on `X`. -/
local notation "𝐃(" X ", " Λ ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))

/-- The small étale site of a scheme is essentially small. Instance search does not find this
in the presence of the imports of this file. -/
local instance instEssentiallySmallEtale_rationalOperations
    (X : Scheme.{u}) : EssentiallySmall.{u + 1} X.Etale :=
  have : LocallySmall.{u + 1} X.Etale :=
    @locallySmall_of_univLE X.Etale _ (@univLE_of_max.{u, u + 1} UnivLE.self)
  essentiallySmall_of_small_of_locallySmall _

variable {Λ : Type (u + 1)} [CommRing Λ] (M : Submonoid Λ) {I : Ideal Λ}

/-- The derived complete objects form a triangulated subcategory. -/
local instance isTriangulated_derivedComplete_of_fact
    [hϖI : Fact (∃ ϖ ∈ nonZeroDivisors Λ, I = Ideal.span {ϖ})] (T : Scheme.{u}) :
    (_root_.DerivedCategory.derivedComplete T.smallEtaleTopology I).IsTriangulated :=
  have ⟨_, hϖ, hI⟩ := hϖI.out
  _root_.DerivedCategory.isTriangulated_derivedComplete hϖ hI

/-- The derived completion commutes with the shifts, as a left adjoint. -/
noncomputable local instance commShift_derivedCompletion_of_fact
    [hϖI : Fact (∃ ϖ ∈ nonZeroDivisors Λ, I = Ideal.span {ϖ})] (T : Scheme.{u}) :
    (_root_.DerivedCategory.derivedCompletion T.smallEtaleTopology I hϖI.out).CommShift ℤ :=
  (_root_.DerivedCategory.derivedCompletionAdjunction _ I hϖI.out).leftAdjointCommShift ℤ

/-- The derived completion adjunction is compatible with the shifts. -/
local instance commShift_derivedCompletionAdjunction_of_fact
    [hϖI : Fact (∃ ϖ ∈ nonZeroDivisors Λ, I = Ideal.span {ϖ})] (T : Scheme.{u}) :
    (_root_.DerivedCategory.derivedCompletionAdjunction T.smallEtaleTopology I
      hϖI.out).CommShift ℤ :=
  (_root_.DerivedCategory.derivedCompletionAdjunction _ I hϖI.out).commShift_of_rightAdjoint ℤ

/-- The derived completion is triangulated, as a left adjoint. -/
local instance isTriangulated_derivedCompletion_of_fact
    [hϖI : Fact (∃ ϖ ∈ nonZeroDivisors Λ, I = Ideal.span {ϖ})] (T : Scheme.{u}) :
    (_root_.DerivedCategory.derivedCompletion T.smallEtaleTopology I hϖI.out).IsTriangulated :=
  (_root_.DerivedCategory.derivedCompletionAdjunction _ I hϖI.out).isTriangulated_leftAdjoint

/-- The derived completion is `Λ`-linear, as a left adjoint. -/
local instance linear_derivedCompletion_of_fact
    [hϖI : Fact (∃ ϖ ∈ nonZeroDivisors Λ, I = Ideal.span {ϖ})] (T : Scheme.{u}) :
    (_root_.DerivedCategory.derivedCompletion T.smallEtaleTopology I hϖI.out).Linear Λ :=
  (_root_.DerivedCategory.derivedCompletionAdjunction _ I hϖI.out).left_adjoint_linear

section Integral

variable [IsDomain Λ] [IsNoetherianRing Λ] [IsAdicComplete I Λ] [Finite (Λ ⧸ I)]
  {k : Type u} [Field k] [IsAlgClosed k] [HasInvertibleExponent (Λ ⧸ I) (Spec (.of k))]
  {X Y : Scheme.{u}}

omit [IsDomain Λ] [IsAlgClosed k] in
/-- The reductions of `Rf_! K` for `K ∈ Dᵇc(X, Λ)` at the integral stage: if `dim X ≤ d` and the
reductions of `K` have Tor amplitude in `[a, b]`, those of `Rf_! K` are bounded constructible
with Tor amplitude in `[a, b + 2d]`. -/
theorem boundedConstructible_and_torAmplitudeIn_reductionModIdeal_rightDerivedLowerShriek
    {ϖ : Λ} (hϖ : ϖ ∈ nonZeroDivisors Λ) (hI : I = Ideal.span {ϖ}) (aY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType aY] [QuasiCompact aY] (f : X ⟶ Y) [QuasiCompact f]
    [HasCompactification f] {K : 𝐃(X, Λ)}
    (hK : DerivedCategory.boundedConstructibleIntegral I X K) (d : ℕ)
    (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) (a b : ℤ)
    (hab : ∀ n : ℕ, DerivedCategory.torAmplitudeIn (ModuleCat.{u + 1} Λ) X a b
      ((reductionModIdeal Λ X (I ^ (n + 1))).obj K)) (n : ℕ) :
    DerivedCategory.boundedConstructible (ModuleCat.{u + 1} Λ) Y
        ((reductionModIdeal Λ Y (I ^ (n + 1))).obj ((R(f)_![ModuleCat.{u + 1} Λ]).obj K)) ∧
      DerivedCategory.torAmplitudeIn (ModuleCat.{u + 1} Λ) Y a (b + 2 * (d : ℤ))
        ((reductionModIdeal Λ Y (I ^ (n + 1))).obj ((R(f)_![ModuleCat.{u + 1} Λ]).obj K)) := by
  have : Finite (Λ ⧸ I ^ (n + 1)) := Ideal.finite_quotient_pow (IsNoetherian.noetherian I) _
  have : HasInvertibleExponent (Λ ⧸ I) Y := HasInvertibleExponent.of_hom aY
  obtain ⟨m, hm, hm0, hmu⟩ := HasInvertibleExponent.exists_isUnit_natCast (Λ := Λ ⧸ I) (X := Y)
  have hmI : (m : Λ) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hm0)
  have : NeZero (m ^ (n + 1)) := ⟨(pow_pos hm _).ne'⟩
  have hNJ : ((m ^ (n + 1) : ℕ) : Λ) ∈ I ^ (n + 1) := by
    simpa using Ideal.pow_mem_pow hmI (n + 1)
  have hNY : IsUnit ((m ^ (n + 1) : ℕ) : Γ(Y, ⊤)) := by simpa using hmu.pow (n + 1)
  have hred : IsIso ((rightDerivedLowerShriekReductionModIdealMap Λ (I ^ (n + 1))
      (HasCompactification.compactification f)).app K) := by
    subst hI
    have := isIso_rightDerivedLowerShriekReductionModIdealMap_span_pow
      (HasCompactification.compactification f) hϖ (n + 1)
    infer_instance
  let e : (reductionModIdeal Λ Y (I ^ (n + 1))).obj ((R(f)_![ModuleCat.{u + 1} Λ]).obj K) ≅
      (R(f)_![ModuleCat.{u + 1} Λ]).obj ((reductionModIdeal Λ X (I ^ (n + 1))).obj K) :=
    asIso ((rightDerivedLowerShriekReductionModIdealMap Λ (I ^ (n + 1))
      (HasCompactification.compactification f)).app K)
  obtain ⟨a', b', h⟩ := hK.2
  have h := boundedConstructible_and_torAmplitudeIn_rightDerivedLowerShriek (I ^ (n + 1)) aY f
    (m ^ (n + 1)) hNJ hNY (fun r hr ↦ smul_id_reductionModIdeal hr K) (h n).1 d hd a b (hab n)
  exact ⟨(DerivedCategory.boundedConstructible _ Y).prop_of_iso e.symm h.1,
    (DerivedCategory.torAmplitudeIn _ Y _ _).prop_of_iso e.symm h.2⟩

omit [IsDomain Λ] [IsAlgClosed k] in
/-- **Integral compact support.** Let `f : X ⟶ Y` be a separated finite-type morphism of
separated finite-type `k`-schemes and `K ∈ Dᵇc(X, Λ)`, at the integral stage `Λ = 𝒪_E`,
`I = (ϖ)`. Then the derived completion `(Rf_! K)^` of `Rf_! K` lies in `Dᵇc(Y, Λ)`, the canonical
compact-support coefficient comparison `(Rf_! K) ⊗ᴸ A_n ≅ Rf_{!,n} K_n` is an isomorphism (read
after restriction of scalars to `Λ`, where `Rf_{!,n} K_n` is `Rf_!(K ⊗ᴸ A_n)`), and if
`dim X ≤ d` and the reductions of `K` have Tor amplitude in `[a, b]`, those of `Rf_! K` have Tor
amplitude in `[a, b + 2d]`. -/
theorem boundedConstructibleIntegral_rightDerivedLowerShriek {ϖ : Λ}
    (hϖ : ϖ ∈ nonZeroDivisors Λ) (hI : I = Ideal.span {ϖ}) (aX : X ⟶ Spec (.of k))
    (aY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType aX] [QuasiCompact aX] [LocallyOfFiniteType aY]
    [QuasiCompact aY] [IsSeparated aX] [IsSeparated aY] (f : X ⟶ Y) (_hf : f ≫ aY = aX)
    [QuasiCompact f] [HasCompactification f] {K : 𝐃(X, Λ)}
    (hK : DerivedCategory.boundedConstructibleIntegral I X K) :
    DerivedCategory.boundedConstructibleIntegral I Y
        ((_root_.DerivedCategory.derivedCompletion Y.smallEtaleTopology I ⟨ϖ, hϖ, hI⟩).obj
          ((R(f)_![ModuleCat.{u + 1} Λ]).obj K)).obj ∧
      (∀ n : ℕ, IsIso ((rightDerivedLowerShriekReductionModIdealMap Λ (I ^ n)
        (HasCompactification.compactification f)).app K)) ∧
      ∀ d : ℕ, topologicalKrullDim X ≤ (d : WithBot ℕ∞) → ∀ a b : ℤ,
        (∀ n : ℕ, DerivedCategory.torAmplitudeIn (ModuleCat.{u + 1} Λ) X a b
          ((reductionModIdeal Λ X (I ^ (n + 1))).obj K)) →
        ∀ n : ℕ, DerivedCategory.torAmplitudeIn (ModuleCat.{u + 1} Λ) Y a (b + 2 * (d : ℤ))
          ((reductionModIdeal Λ Y (I ^ (n + 1))).obj ((R(f)_![ModuleCat.{u + 1} Λ]).obj K)) := by
  refine ⟨⟨((_root_.DerivedCategory.derivedCompletion Y.smallEtaleTopology I ⟨ϖ, hϖ, hI⟩).obj
    ((R(f)_![ModuleCat.{u + 1} Λ]).obj K)).property, ?_⟩, fun n ↦ ?_, fun d hd a b hab n ↦
    (boundedConstructible_and_torAmplitudeIn_reductionModIdeal_rightDerivedLowerShriek hϖ hI aY
      f hK d hd a b hab n).2⟩
  · obtain ⟨d, hd⟩ := exists_topologicalKrullDim_le aX
    obtain ⟨a, b, hab⟩ := hK.2
    refine ⟨a, b + 2 * (d : ℤ), fun n ↦ ?_⟩
    have h := boundedConstructible_and_torAmplitudeIn_reductionModIdeal_rightDerivedLowerShriek
      hϖ hI aY f hK d hd a b (fun n ↦ (hab n).2) n
    -- the reductions of `Rf_! K` and of its derived completion agree
    let h' : ∃ ϖ ∈ nonZeroDivisors Λ, I = Ideal.span {ϖ} := ⟨ϖ, hϖ, hI⟩
    obtain ⟨C, g, h'', hT, hC⟩ :=
      _root_.DerivedCategory.exists_distinguished_derivedCompletionAdjunction_unit_app
        (J := Y.smallEtaleTopology) h' ((R(f)_![ModuleCat.{u + 1} Λ]).obj K)
    have key : ∀ J : Ideal Λ, J = Ideal.span {h'.choose} → IsIso ((reductionModIdeal Λ Y
        (J ^ (n + 1))).map ((_root_.DerivedCategory.derivedCompletionAdjunction _ I h').unit.app
          ((R(f)_![ModuleCat.{u + 1} Λ]).obj K))) := by
      rintro _ rfl
      exact isIso_reductionModIdeal_map_of_distinguished h'.choose_spec.1 (n + 1) hT hC
    have := key I h'.choose_spec.2
    let e := asIso ((reductionModIdeal Λ Y (I ^ (n + 1))).map
      ((_root_.DerivedCategory.derivedCompletionAdjunction _ I h').unit.app
        ((R(f)_![ModuleCat.{u + 1} Λ]).obj K)))
    exact ⟨(DerivedCategory.boundedConstructible _ Y).prop_of_iso e h.1,
      (DerivedCategory.torAmplitudeIn _ Y _ _).prop_of_iso e h.2⟩
  · subst hI
    have := isIso_rightDerivedLowerShriekReductionModIdealMap_span_pow
      (HasCompactification.compactification f) hϖ n
    infer_instance

variable [hϖI : Fact (∃ ϖ ∈ nonZeroDivisors Λ, I = Ideal.span {ϖ})]

variable (I) in
/-- The compact-support direct image `Rf_! : Dᵇc(X, Λ) ⥤ Dᵇc(Y, Λ)` at the integral stage, the
derived completion of the étale `Rf_!`
(`AlgebraicGeometry.Etale.boundedConstructibleIntegral_rightDerivedLowerShriek`). -/
noncomputable abbrev boundedConstructibleIntegralRightDerivedLowerShriek (aX : X ⟶ Spec (.of k))
    (aY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType aX] [QuasiCompact aX] [LocallyOfFiniteType aY]
    [QuasiCompact aY] [IsSeparated aX] [IsSeparated aY] (f : X ⟶ Y) (hf : f ≫ aY = aX)
    [QuasiCompact f] [HasCompactification f] :
    (DerivedCategory.boundedConstructibleIntegral I X).FullSubcategory ⥤
      (DerivedCategory.boundedConstructibleIntegral I Y).FullSubcategory :=
  ObjectProperty.liftFullSubcategory _ _ (R(f)_![ModuleCat.{u + 1} Λ] ⋙
      _root_.DerivedCategory.derivedCompletion Y.smallEtaleTopology I hϖI.out ⋙
        (_root_.DerivedCategory.derivedComplete Y.smallEtaleTopology I).ι) fun _ hK ↦
    have ⟨_, hϖ, hI⟩ := hϖI.out
    (boundedConstructibleIntegral_rightDerivedLowerShriek hϖ hI aX aY f hf hK).1

/-- The integral exceptional adjunction: the adjunction `Rf_! ⊣ Rf^!` of `D(X_ét, Λ)`, composed
with the derived completion, restricts to the integral constructible categories. -/
noncomputable def boundedConstructibleIntegralLowerShriekUpperShriekAdjunction
    (aX : X ⟶ Spec (.of k)) (aY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType aX] [QuasiCompact aX]
    [LocallyOfFiniteType aY] [QuasiCompact aY] [IsSeparated aX] [IsSeparated aY]
    [HasCompactification aX] [HasCompactification aY]
    [(R(aX)_![ModuleCat.{u + 1} Λ]).IsLeftAdjoint] [(R(aY)_![ModuleCat.{u + 1} Λ]).IsLeftAdjoint]
    (f : X ⟶ Y) (hf : f ≫ aY = aX) [QuasiCompact f] [HasCompactification f]
    [(R(f)_![ModuleCat.{u + 1} Λ]).IsLeftAdjoint] :
    boundedConstructibleIntegralRightDerivedLowerShriek I aX aY f hf ⊣
      boundedConstructibleIntegralUpperShriek I aX aY f hf :=
  ((Adjunction.ofIsLeftAdjoint (R(f)_![ModuleCat.{u + 1} Λ])).comp
      (_root_.DerivedCategory.derivedCompletionAdjunction Y.smallEtaleTopology I
        hϖI.out)).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulιOfLE fun _ hL ↦ hL.1)
    (Iso.refl _) (Iso.refl _)

end Integral

section Rational

variable [IsDomain Λ] [IsNoetherianRing Λ] [IsAdicComplete I Λ]
  [Finite (Λ ⧸ I)] [hϖI : Fact (∃ ϖ ∈ nonZeroDivisors Λ, I = Ideal.span {ϖ})]
  {k : Type u} [Field k] [IsAlgClosed k] [HasInvertibleExponent (Λ ⧸ I) (Spec (.of k))]
  {X Y : Scheme.{u}} (aX : X ⟶ Spec (.of k)) (aY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType aX]
  [QuasiCompact aX] [LocallyOfFiniteType aY] [QuasiCompact aY] [IsSeparated aX] [IsSeparated aY]
  [HasCompactification aX] [HasCompactification aY]
  [(R(aX)_![ModuleCat.{u + 1} Λ]).IsLeftAdjoint] [(R(aY)_![ModuleCat.{u + 1} Λ]).IsLeftAdjoint]
  (f : X ⟶ Y) (hf : f ≫ aY = aX) [QuasiCompact f] [HasCompactification f]
  [(R(f)_![ModuleCat.{u + 1} Λ]).IsLeftAdjoint]

variable (I) in
/-- The compact-support direct image `Rf_{!,E} : Dᵇc(X, E) ⥤ Dᵇc(Y, E)` at the rational stage,
induced by the integral `Rf_!`
(`AlgebraicGeometry.Etale.boundedConstructibleIntegralRightDerivedLowerShriek`). -/
noncomputable abbrev boundedConstructibleRationalRightDerivedLowerShriek :=
  Rationalization.map M (boundedConstructibleIntegralRightDerivedLowerShriek I aX aY f hf)

/-- Identification with the rational internal Hom and exceptional inverse image, the adjunction.

On the rationalized constructible categories `Dᵇc(-, E) = Dᵇc(-, 𝒪_E)[M⁻¹]`, the exceptional
inverse image `Rf_E^!` obtained by coefficient passage from the integral `Rf^!` is right adjoint
to the compact-support direct image `Rf_{!,E}`, with the localized units and counits: this is the
localization (`CategoryTheory.Rationalization.mapAdjunction`) of the integral adjunction
`AlgebraicGeometry.Etale.boundedConstructibleIntegralLowerShriekUpperShriekAdjunction`. -/
noncomputable def boundedConstructibleRationalLowerShriekUpperShriekAdjunction :
    boundedConstructibleRationalRightDerivedLowerShriek M I aX aY f hf ⊣
      boundedConstructibleRationalUpperShriek (M := M) I aX aY f hf :=
  Rationalization.mapAdjunction M
    (boundedConstructibleIntegralLowerShriekUpperShriekAdjunction (I := I) aX aY f hf)

/-- Identification with the rational internal Hom and exceptional inverse image, the dual formula
`Rf_E^! M ≅ 𝔻_{X,E} f^* 𝔻_{Y,E} M`.

Let `ω_X`, `ω_Y` be the integral dualizing complexes, the homotopy limits of the towers
`n ↦ Ra^!(Λ ⧸ Iⁿ)`, with `ω_X ∈ Dᵇc(X, 𝒪_E)`, so that the integral Verdier dual is
`𝔻_X = RHom(-, ω_X)` and the rational one is its image `𝔻_{X,E}`. For `L ∈ Dᵇc(Y, 𝒪_E)` and a
completed pullback `N ∈ Dᵇc(X, 𝒪_E)` of `𝔻_Y L` (a morphism `Lf^* 𝔻_Y L ⟶ N` inducing
isomorphisms on all reductions), the rational exceptional inverse image of the image of `L` in
`Dᵇc(Y, E)` is the image of `𝔻_X N` in `Dᵇc(X, E)`. It is the image of the integral formula
(`AlgebraicGeometry.Etale.boundedConstructibleIntegral_exceptionalAdjoint`) under the
localization functor; every object of `Dᵇc(Y, E)` is the image of some `L`. -/
theorem nonempty_iso_boundedConstructibleRationalUpperShriek
    (L : (DerivedCategory.boundedConstructibleIntegral I Y).FullSubcategory)
    (ωX : Cone (DerivedCategory.quotPowFunctor (Spec (.of k)).smallEtaleTopology I ⋙
      (R(aX)_![ModuleCat.{u + 1} Λ]).rightAdjoint)) (hωX : Pretriangulated.IsHomotopyLimit ωX)
    (hωXc : DerivedCategory.boundedConstructibleIntegral I X ωX.pt)
    (ωY : Cone (DerivedCategory.quotPowFunctor (Spec (.of k)).smallEtaleTopology I ⋙
      (R(aY)_![ModuleCat.{u + 1} Λ]).rightAdjoint)) (hωY : Pretriangulated.IsHomotopyLimit ωY)
    (N : (DerivedCategory.boundedConstructibleIntegral I X).FullSubcategory)
    (φ : (L((f)^*[ModuleCat.{u + 1} Λ])).obj
      (((derivedHom (ModuleCat.{u + 1} Λ) Y).obj (op L.obj)).obj ωY.pt) ⟶ N.obj)
    (hφ : ∀ n : ℕ, IsIso ((reductionModIdeal Λ X (I ^ n)).map φ)) :
    ∃ hD : DerivedCategory.boundedConstructibleIntegral I X
        (((derivedHom (ModuleCat.{u + 1} Λ) X).obj (op N.obj)).obj ωX.pt),
      Nonempty ((boundedConstructibleRationalUpperShriek (M := M) I aX aY f hf).obj
          ((Rationalization.Q M _).obj L) ≅
        (Rationalization.Q M _).obj ⟨_, hD⟩) := by
  obtain ⟨ϖ, hϖ, hI⟩ := hϖI.out
  have hD := (boundedConstructibleIntegral_derivedHom I hϖ hI aX N.property hωXc).1
  refine ⟨hD, ?_⟩
  have hc := L.property.1.map (R(f)_![ModuleCat.{u + 1} Λ]).rightAdjoint
  obtain ⟨e⟩ := (boundedConstructibleIntegral_exceptionalAdjoint I hϖ hI aX aY f hf L.property
    hc).2.2.1 ωX hωX ωY hωY N.obj φ N.property.1 hφ
  exact ⟨(Rationalization.mapFac M _).app L ≪≫
    (Rationalization.Q M _).mapIso (ObjectProperty.isoMk _ e)⟩

end Rational

end Etale

end AlgebraicGeometry
