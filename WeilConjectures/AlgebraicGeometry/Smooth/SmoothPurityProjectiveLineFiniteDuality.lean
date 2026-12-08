/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityNormalizedTowers
public import WeilConjectures.AlgebraicGeometry.Reduction.ReductionDirectImageComparison
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineAdjunction
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekToLowerStar
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginOpenRestrictionTransport
public import WeilConjectures.AlgebraicGeometry.Canonical.CanonicalCompactSupportSiteComparisonSplit
public import WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleFiniteModuleIntrinsicComparison
public import WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleUnitLerayChainFormula
public import WeilConjectures.Compactification.ProjectiveSpace
public import WeilConjectures.SixFunctors.Etale.Derived.TorAmplitude
import all WeilConjectures.AlgebraicGeometry.Compact.CompactSupportUniformTorBound
import WeilConjectures.AlgebraicGeometry.Finite.Ring.FiniteRingConstructibleDerivedOrigin
import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension
import WeilConjectures.EtaleCohomology.Purity.Smooth.AffineSpace
import WeilConjectures.EtaleCohomology.TateTwist.Normalized
import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.FlatModel
import WeilConjectures.SixFunctors.Etale.Derived.Stability.DirectImage

/-!
# Finite duality for the projective line on pro-étale constructible objects

Let `S` be a separated scheme of finite type over a field `k`, let `ℓ` be a prime invertible
in `k`, let `A` be a finite ring killed by a power of `ℓ`, and let `q : ℙ¹_S ⟶ S` be the
projective line. We show that the compactly supported direct image
`reductionCompactSupport A (𝟙 _) q = Rq_*` on pro-étale derived categories with coefficients `A`
preserves constructible objects of finite Tor dimension (`spFiniteConstructibleTor`), and that
it is a left adjoint on them.

## Main statements

* `AlgebraicGeometry.ProEtale.exists_isLeftAdjoint_lift_reductionCompactSupport_projectiveLine`

## Implementation details

The statement is transported from the étale site. The étale projective-line adjunction
`Rq_! ⊣ Lq^*(1)[2]` (`AlgebraicGeometry.Etale.exists_projectiveLineAdjunction`) restricts to
`D_ctf`, since both functors preserve it. The comparison to pro-étale constant coefficients
`finiteCoefficientIntrinsicDerivedComparison` restricts to an equivalence from étale `D_ctf`
onto `spFiniteConstructibleTor` (`finiteRing_constructibleDerived_origin` together with the
comparison of Tor amplitudes), and on bounded below objects it intertwines `Rq_! ≅ Rq_*` with
the pro-étale direct image (`fixedComparisonDirectImageMateι`).
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option linter.privateModule false
set_option synthInstance.maxSize 4096

universe u

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

namespace Etale

open Scheme

/-- **The projective-line adjunction on `D_ctf`.** For a finite `Λ` whose exponent is invertible
on `S`, and `q : ℙ¹_S ⟶ S`, the compactly supported direct image `Rq_!`, restricted to
constructible complexes of finite Tor amplitude (given that it preserves them), is a left
adjoint: the adjunction `Rq_! ⊣ Lq^*(1)[2]` restricts, since `Lq^*(1)[2]` preserves
`D_ctf`. -/
theorem isLeftAdjoint_lift_rightDerivedLowerShriek_projectiveLine (Λ : Type (u + 1))
    [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)] (S : Scheme.{u}) [HasInvertibleExponent Λ S]
    (hF : ∀ K, DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ)
        ℙ(Option (ULift.{u} (Fin 1)); S) K →
      DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) S
        ((R((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))_![ModuleCat.{u + 1} Λ]).obj K)) :
    ((DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) S).lift
      ((DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ)
          ℙ(Option (ULift.{u} (Fin 1)); S)).ι ⋙
        R((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))_![ModuleCat.{u + 1} Λ])
      fun K ↦ hF _ K.property).IsLeftAdjoint := by
  have : HasInvertibleExponent Λ ℙ(Option (ULift.{u} (Fin 1)); S) :=
    HasInvertibleExponent.of_hom (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
  obtain ⟨adj, -⟩ := exists_projectiveLineAdjunction Λ S
  exact ⟨_, ⟨adj.restrictFullyFaithful
    (DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ)
      ℙ(Option (ULift.{u} (Fin 1)); S)).fullyFaithfulι
    (DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) S).fullyFaithfulι
    (R := (DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ)
        ℙ(Option (ULift.{u} (Fin 1)); S)).lift
      ((DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) S).ι ⋙
        L(((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))^*[ModuleCat.{u + 1} Λ]) ⋙
          twistShift Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)
      fun K ↦ boundedConstructibleFiniteTor_twistShift_leftDerivedUpperStar Λ
        (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) 1 K.property)
    (Iso.refl _) (Iso.refl _)⟩⟩

end Etale

namespace ProEtale

open Scheme

/-- A finite ring has nonzero characteristic, also after lifting it to a higher universe. -/
theorem neZero_ringChar_ulift (A : Type u) [CommRing A] [Finite A] :
    NeZero (ringChar (ULift.{u + 1, u} A)) :=
  haveI := ringChar.charP (ULift.{u + 1, u} A)
  ⟨CharP.char_ne_zero_of_finite (ULift.{u + 1, u} A) (ringChar (ULift.{u + 1, u} A))⟩

/-- If a positive integer `n` kills `Λ` and is nonzero in the field `k`, then the exponent of `Λ`
is invertible on `Spec k`. -/
theorem hasInvertibleExponent_spec_of_natCast {Λ : Type*} [CommRing Λ] (k : Type u) [Field k]
    (n : ℕ) (hn : 0 < n) (hΛ : (n : Λ) = 0) (hk : (n : k) ≠ 0) :
    HasInvertibleExponent Λ (Spec (.of k)) :=
  ⟨n, hn, hΛ, by simpa using (Ne.isUnit hk).map (Scheme.ΓSpecIso (.of k)).inv.hom⟩

/-- If `ℓ` is invertible in `k` and `A` is killed by a power of `ℓ`, then the exponent of `A`
is invertible on `Spec k`. -/
theorem hasInvertibleExponent_spec_of_pow_eq_zero (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    [NeZero (ℓ : k)] (A : Type u) [CommRing A] (hA : ∃ m : ℕ, (ℓ : A) ^ m = 0) :
    HasInvertibleExponent (ULift.{u + 1, u} A) (Spec (.of k)) := by
  obtain ⟨m, hm⟩ := hA
  refine hasInvertibleExponent_spec_of_natCast k (ℓ ^ m) (pow_pos (Fact.out : ℓ.Prime).pos m)
    ?_ ?_
  · apply ULift.ext
    simp [hm]
  · simpa using pow_ne_zero m (NeZero.ne (ℓ : k))

/-- The two presentations of the comparison from étale to pro-étale constant coefficients agree:
termwise comparison followed by realization, and the composite of the two derived functors. -/
private def finiteCoefficientIntrinsicDerivedComparisonIso (A : Type u) [CommRing A] [Finite A]
    (T : Scheme.{u}) :
    finiteCoefficientIntrinsicDerivedComparison T A ≅ etaleOriginOpenComparison A T :=
  comparison_coordinates A T

/-- On bounded below étale complexes, the étale derived direct image followed by the comparison
to pro-étale constant coefficients is the comparison followed by the pro-étale constant derived
direct image, for a quasi-compact quasi-separated morphism. This is the invertible direct-image
mate `fixedComparisonDirectImageMateι`, transported by the realization. -/
def etaleOriginDirectImagePlusIso (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] :
    DerivedCategory.Plus.ι ⋙
        (Etale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).rightDerivedFunctor ⋙
          etaleOriginOpenComparison A Y ≅
      DerivedCategory.Plus.ι ⋙ etaleOriginOpenComparison A X ⋙
        proEtaleConstantDerivedDirectImage f A :=
  haveI := isIso_fixedComparisonDirectImageMatePlus (ULift.{u + 1, u} A) f
  haveI : IsIso (fixedComparisonDirectImageMateι (ULift.{u + 1, u} A) f) := by
    unfold fixedComparisonDirectImageMateι
    infer_instance
  Functor.isoWhiskerRight (asIso (fixedComparisonDirectImageMateι (ULift.{u + 1, u} A) f))
      (sfIntrinsicDerivedEquivalence Y A).functor ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.ι ⋙
        (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).mapDerivedCategory)
      (sfIntrinsicDerivedDirectImageComparison f A).symm

/-- Compact support along the trivial compactification `(𝟙, p)` is the pro-étale constant
derived direct image along `p`. -/
private def reductionCompactSupportIdIso (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}}
    (p : X ⟶ Y) :
    reductionCompactSupport A (𝟙 X) p ≅ proEtaleConstantDerivedDirectImage p A :=
  Functor.isoWhiskerRight (sfIntrinsicDerivedOpenId A X) _ ≪≫ Functor.leftUnitor _ ≪≫
    push_coordinates A p

/-- The comparison from étale to pro-étale constant coefficients sends constructible complexes
of finite Tor amplitude to objects of `spFiniteConstructibleTor`. -/
theorem spFiniteConstructibleTor_finiteCoefficientIntrinsicDerivedComparison (X : Scheme.{u})
    (A : Type u) [CommRing A] [Finite A]
    {K : Etale.DerivedCategoryModule (ULift.{u + 1, u} A) X}
    (hK : Etale.DerivedCategory.constructibleFiniteTor
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X K) :
    spFiniteConstructibleTor X A ((finiteCoefficientIntrinsicDerivedComparison X A).obj K) := by
  obtain ⟨hbc, a, b, ht⟩ := hK
  have hb := (etale_bounded_iff X (ULift.{u + 1, u} A) K).mpr hbc
  have hc := ((finiteRing_constructibleDerived_origin X A).2.2.1 _).mp ⟨⟨K, hb⟩, ⟨Iso.refl _⟩⟩
  have ht' := Etale.DerivedCategory.hasTorAmplitudeIn_iff_torAmplitudeIn.mpr
    (_root_.DerivedCategory.torAmplitudeIn.mono (min_le_left a b) (le_max_right a b) ht)
  exact ⟨hc.2, hc.1, min a b, max a b,
    (comparison_tor X A (min a b) (max a b) min_le_max K hbc.1.1).mp ht'⟩

/-- Every object of `spFiniteConstructibleTor` is the comparison of an étale constructible
complex of finite Tor amplitude. -/
theorem exists_constructibleFiniteTor_iso (X : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]
    {M : proEtaleDerivedCategory X A} (hM : spFiniteConstructibleTor X A M) :
    ∃ K, Etale.DerivedCategory.constructibleFiniteTor
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X K ∧
      Nonempty ((finiteCoefficientIntrinsicDerivedComparison X A).obj K ≅ M) := by
  obtain ⟨K, ⟨e⟩⟩ := ((finiteRing_constructibleDerived_origin X A).2.2.1 M).mpr ⟨hM.2.1, hM.1⟩
  obtain ⟨a, b, ht⟩ := hM.2.2
  have hKb := (etale_bounded_iff X (ULift.{u + 1, u} A) K.obj).mp K.property
  have hKt := (comparison_tor X A a b ht.1 K.obj hKb.1.1).mpr (tor_of_iso X A e.symm ht)
  exact ⟨K.obj, ⟨hKb, a, b, Etale.DerivedCategory.hasTorAmplitudeIn_iff_torAmplitudeIn.mp hKt⟩,
    ⟨e⟩⟩

/-- The comparison from étale to pro-étale constant coefficients, restricted to constructible
objects of finite Tor amplitude. -/
abbrev finiteTorComparison (X : Scheme.{u}) (A : Type u) [CommRing A] [Finite A] :
    (Etale.DerivedCategory.constructibleFiniteTor
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).FullSubcategory ⥤
      (spFiniteConstructibleTor X A).FullSubcategory :=
  (spFiniteConstructibleTor X A).lift
    ((Etale.DerivedCategory.constructibleFiniteTor
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).ι ⋙
      finiteCoefficientIntrinsicDerivedComparison X A)
    fun K ↦ spFiniteConstructibleTor_finiteCoefficientIntrinsicDerivedComparison X A K.property

/-- The comparison from étale `D_ctf` to `spFiniteConstructibleTor` is an equivalence. -/
instance isEquivalence_finiteTorComparison (X : Scheme.{u}) (A : Type u) [CommRing A]
    [Finite A] : (finiteTorComparison X A).IsEquivalence := by
  have := (finiteRing_constructibleDerived_origin X A).1
  have := (finiteRing_constructibleDerived_origin X A).2.1
  let P := Etale.DerivedCategory.isBoundedConstructible (ULift.{u + 1, u} A) X
  let i (K : (Etale.DerivedCategory.constructibleFiniteTor
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).FullSubcategory) : P.FullSubcategory :=
    ⟨K.obj, (etale_bounded_iff X (ULift.{u + 1, u} A) K.obj).mpr K.property.1⟩
  have : (finiteTorComparison X A).Full := ⟨fun {K M} f ↦ by
    obtain ⟨g, hg⟩ := (P.ι ⋙ finiteCoefficientIntrinsicDerivedComparison X A).map_surjective
      (X := i K) (Y := i M) f.hom
    exact ⟨ObjectProperty.homMk g.hom, (spFiniteConstructibleTor X A).hom_ext hg⟩⟩
  have : (finiteTorComparison X A).Faithful := ⟨fun {K M} f g h ↦
    ObjectProperty.hom_ext _ (congrArg (·.hom)
      ((P.ι ⋙ finiteCoefficientIntrinsicDerivedComparison X A).map_injective
        (X := i K) (Y := i M) (a₁ := ObjectProperty.homMk f.hom)
        (a₂ := ObjectProperty.homMk g.hom) (congrArg (·.hom) h)))⟩
  have : (finiteTorComparison X A).EssSurj := ⟨fun M ↦ by
    obtain ⟨K, hK, ⟨e⟩⟩ := exists_constructibleFiniteTor_iso X A M.property
    exact ⟨⟨K, hK⟩, ⟨(spFiniteConstructibleTor X A).isoMk e⟩⟩⟩
  exact { }

/-- On étale `D_ctf` of the projective line `q : ℙ¹_S ⟶ S`, the comparison to pro-étale
constant coefficients intertwines `Rq_!` with compact support along `(𝟙, q)`. -/
private def finiteTorComparisonProjectiveLineIso (A : Type u) [CommRing A] [Finite A]
    (S : Scheme.{u}) :
    (Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
        ℙ(Option (ULift.{u} (Fin 1)); S)).ι ⋙
      finiteCoefficientIntrinsicDerivedComparison ℙ(Option (ULift.{u} (Fin 1)); S) A ⋙
        reductionCompactSupport A (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S))
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) ≅
    (Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
        ℙ(Option (ULift.{u} (Fin 1)); S)).ι ⋙
      Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
        (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) ⋙
        finiteCoefficientIntrinsicDerivedComparison S A :=
  Functor.isoWhiskerLeft (Etale.DerivedCategory.constructibleFiniteTor
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) ℙ(Option (ULift.{u} (Fin 1)); S)).ι
      (Functor.isoWhiskerRight
          (finiteCoefficientIntrinsicDerivedComparisonIso A ℙ(Option (ULift.{u} (Fin 1)); S)) _ ≪≫
        Functor.isoWhiskerLeft _
          (reductionCompactSupportIdIso A (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))) ≪≫
    Functor.isoWhiskerLeft
      ((DerivedCategory.TStructure.t (C := Sheaf ℙ(Option (ULift.{u} (Fin 1)); S).smallEtaleTopology
          (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).plus.lift
        (Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
          ℙ(Option (ULift.{u} (Fin 1)); S)).ι fun K ↦ K.property.1.1.1)
      (etaleOriginDirectImagePlusIso A (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).symm ≪≫
    Functor.isoWhiskerLeft (Etale.DerivedCategory.constructibleFiniteTor
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) ℙ(Option (ULift.{u} (Fin 1)); S)).ι
      (Functor.isoWhiskerRight (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
          (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).symm _ ≪≫
        Functor.isoWhiskerLeft _ (finiteCoefficientIntrinsicDerivedComparisonIso A S).symm)

/-- **Finite duality for the projective line on pro-étale `D_ctf`.** Let `S` be a separated
scheme of finite type over a field `k` in which the prime `ℓ` is invertible, let `A` be a finite
ring killed by a power of `ℓ`, and let `q : P ⟶ S` be the projective line over `S`. Compact
support `Rq_*` along `(𝟙, q)` on pro-étale derived categories with coefficients `A` preserves
constructible objects of finite Tor dimension, and is a left adjoint on them. -/
theorem exists_isLeftAdjoint_lift_reductionCompactSupport_projectiveLine (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] (A : Type u) [CommRing A] [Finite A]
    (hA : ∃ m : ℕ, (ℓ : A) ^ m = 0) (S : Scheme.{u})
    [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))] :
    ∃ hF : ∀ M, spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) A M →
        spFiniteConstructibleTor S A ((reductionCompactSupport A
          (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S)) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).obj M),
      (ObjectProperty.lift _ ((spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) A).ι ⋙
        reductionCompactSupport A (𝟙 _) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
        fun M ↦ hF _ M.property).IsLeftAdjoint := by
  have := neZero_ringChar_ulift A
  have := hasInvertibleExponent_spec_of_pow_eq_zero k ℓ A hA
  have : HasInvertibleExponent (ULift.{u + 1, u} A) S :=
    HasInvertibleExponent.of_hom (S ↘ Spec (.of k))
  have hG (K) (hK : Etale.DerivedCategory.constructibleFiniteTor
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) ℙ(Option (ULift.{u} (Fin 1)); S) K) :
      Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) S
        ((Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).obj K) :=
    Etale.constructibleFiniteTor_rightDerivedLowerShriek _ (S ↘ Spec (.of k)) _ hK
  have := Etale.isLeftAdjoint_lift_rightDerivedLowerShriek_projectiveLine
    (ULift.{u + 1, u} A) S hG
  let γ := finiteTorComparisonProjectiveLineIso A S
  have hF (M) (hM : spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) A M) :
      spFiniteConstructibleTor S A ((reductionCompactSupport A
        (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S)) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).obj M) := by
    obtain ⟨K, hK, ⟨e⟩⟩ := exists_constructibleFiniteTor_iso _ A hM
    exact spFiniteConstructibleTor_of_iso A
      ((γ.app ⟨K, hK⟩).symm ≪≫ (reductionCompactSupport A _ _).mapIso e)
      (spFiniteConstructibleTor_finiteCoefficientIntrinsicDerivedComparison S A (hG K hK))
  refine ⟨hF, ?_⟩
  let J := finiteTorComparison ℙ(Option (ULift.{u} (Fin 1)); S) A
  let F := ObjectProperty.lift _ ((spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) A).ι ⋙
    reductionCompactSupport A (𝟙 _) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    fun M ↦ hF _ M.property
  let G := (Etale.DerivedCategory.constructibleFiniteTor
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) S).lift
    ((Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
        ℙ(Option (ULift.{u} (Fin 1)); S)).ι ⋙
      Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
        (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) fun K ↦ hG _ K.property
  let β : J ⋙ F ≅ G ⋙ finiteTorComparison S A :=
    ((spFiniteConstructibleTor S A).fullyFaithfulι.whiskeringRight _).preimageIso γ
  exact Functor.isLeftAdjoint_of_iso
    (Functor.isoWhiskerLeft J.asEquivalence.inverse β.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight J.asEquivalence.counitIso F ≪≫ Functor.leftUnitor F)

end ProEtale

end AlgebraicGeometry
