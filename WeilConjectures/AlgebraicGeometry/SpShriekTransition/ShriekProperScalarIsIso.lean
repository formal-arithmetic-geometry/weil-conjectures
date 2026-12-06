/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpShriekTransition.ShriekNormalizedTransitionData
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityNormalizedTowers
import WeilConjectures.AlgebraicGeometry.Scalar.ScalarExtensionFunctor
import WeilConjectures.AlgebraicGeometry.Finite.Ring.FiniteRingConstructibleDerivedOrigin
import WeilConjectures.AlgebraicGeometry.FiniteCompactScalar.FiniteCompactScalarCoordinates
import WeilConjectures.AlgebraicGeometry.Proper.Etale.ProperEtaleOriginScalarIsomorphism
import WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport

/-!
# The proper coefficient-change comparison on `j_!` of `D^b_ctf`

For a compactification `X ⟶ Z ⟶ Y` of a morphism of schemes and levels
`m ≤ n`, the proper scalar comparison `Rp_*(K) ⊗^L 𝒪_E/ℓ^{m+1} ⟶ Rp_*(K ⊗^L 𝒪_E/ℓ^{m+1})` is an
isomorphism at `K = j_! M` for every `M` in `D^b_ctf(X, 𝒪_E/ℓ^{n+1})`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale.SpShriekTransition

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- **Proper coefficient change on `j_!` of `D^b_ctf`.** For a compactification `X ⟶ Z ⟶ Y` and
levels `m ≤ n`, the proper comparison `Rp_*(K) ⊗^L 𝒪_E/ℓ^{m+1} ⟶ Rp_*(K ⊗^L 𝒪_E/ℓ^{m+1})` is an
isomorphism at `K = j_! M` for `M` in `D^b_ctf(X, 𝒪_E/ℓ^{n+1})`. -/
theorem isIso_directImageScalarComparison_app_extensionByZero {X Y : Scheme.{u}} {f : X ⟶ Y}
    (c : Compactification f) {m n : ℕ} (h : m ≤ n)
    (M : proEtaleDerivedCategory X (SpTowerShriek.R l E n))
    (hM : spFiniteConstructibleTor X (SpTowerShriek.R l E n) M) :
    IsIso ((directImageScalarComparison (quotientMap l E h) c.g).app
      ((sfIntrinsicExtensionByZero c.i (SpTowerShriek.R l E n)).mapDerivedCategory.obj M)) := by
  classical
  let A := SpTowerShriek.R l E n
  let B := SpTowerShriek.R l E m
  let φ := quotientMap l E h
  obtain ⟨⟨a, b, hle, hab⟩, hc, t₁, t₂, hTor⟩ := hM
  obtain ⟨G₀, ⟨eK⟩⟩ := ((finiteRing_constructibleDerived_origin X A).2.2.1 M).mpr
    ⟨hc, a, b, hle, hab⟩
  have hGplus : DerivedCategory.TStructure.t.plus G₀.obj := by
    obtain ⟨lo, _, _, hv⟩ := G₀.property.2
    exact ⟨lo, (DerivedCategory.isGE_iff _ lo).mpr fun i hi ↦ hv i (Or.inl hi)⟩
  let G : DerivedCategory.Plus
      (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) :=
    ⟨G₀.obj, hGplus⟩
  let LB := (Etale.scalarExtension (RingHom.ulift.{u + 1, u + 1} φ) X).obj G.obj
  let eB : (ProEtale.finiteCoefficientIntrinsicDerivedComparison X B).obj LB ≅
      (scalarExtensionFunctor φ X).obj M :=
    (FiniteCompactScalar.siteScalarIso (A := A) (B := B) φ X).symm.app G.obj ≪≫
      (scalarExtensionFunctor φ X).mapIso eK
  have hfin : Set.Finite {i : ℤ | ¬ Limits.IsZero ((DerivedCategory.homologyFunctor
      (proEtaleRingModules X (proEtaleConstantRing X A)) i).obj M)} := by
    refine (Set.finite_Icc a b).subset fun i hi ↦ ?_
    by_contra hne
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hne
    exact hi (hab i hne)
  have hpow (k : ℕ) (x : SpTowerShriek.R l E k) : (l ^ (k + 1)) • x = 0 := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
  have hTorB := (scalarExtensionFunctor_preserves_constructible_tor l
    ⟨n + 1, hpow n⟩ ⟨m + 1, hpow m⟩
    φ X M hfin hc t₁ t₂ hTor).2.2
  have hvB : ∀ i : ℤ, (i < t₁ ∨ t₂ < i) →
      Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj LB) := by
    refine ((finiteRing_constructibleDerived_origin X B).2.2.2 LB t₁ t₂).mpr fun i hi ↦ ?_
    refine Limits.IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso eB)
    by_contra hne
    have := proEtaleCohomologicalSupport_subset_of_hasProEtaleTorAmplitude _ _ _ t₁ t₂ hTorB hne
    rw [Set.mem_Icc] at this
    omega
  let GB : DerivedCategory.Plus
      (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} B))) :=
    ⟨LB, ⟨t₁, (DerivedCategory.isGE_iff _ t₁).mpr fun i hi ↦ hvB i (Or.inl hi)⟩⟩
  let H := (Etale.openImmersionLowerShriek
    (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) c.i).mapDerivedCategoryPlus.obj G
  let HB := (Etale.openImmersionLowerShriek
    (ModuleCat.{u + 1} (ULift.{u + 1, u} B)) c.i).mapDerivedCategoryPlus.obj GB
  let eH : (Etale.scalarExtension (RingHom.ulift.{u + 1, u + 1} φ) c.Z).obj H.obj ≅ HB.obj :=
    (Etale.FiniteCompactScalar.openScalarIso (RingHom.ulift.{u + 1, u + 1} φ) c.i).app G.obj
  have hH : ∃ b : ℤ, (ProEtale.properOriginEtaleTensor
      (RingHom.ulift.{u + 1, u + 1} φ) c.Z H.obj).IsGE b := by
    obtain ⟨b, hb⟩ := HB.property
    have : HB.obj.IsGE b := hb
    have : ((Etale.scalarExtension
        (RingHom.ulift.{u + 1, u + 1} φ) c.Z).obj H.obj).IsGE b :=
      DerivedCategory.TStructure.t.isGE_of_iso eH.symm b
    have ht : ((Etale.scalarExtension (RingHom.ulift.{u + 1, u + 1} φ) c.Z ⋙
        Sheaf.derivedRestrictScalars c.Z.smallEtaleTopology
          (RingHom.ulift.{u + 1, u + 1} φ)).obj H.obj).IsGE b :=
      (Sheaf.restrictScalars c.Z.smallEtaleTopology
        (RingHom.ulift.{u + 1, u + 1} φ)).isGE_mapDerivedCategory_obj
          ((Etale.scalarExtension (RingHom.ulift.{u + 1, u + 1} φ) c.Z).obj H.obj) b
    exact ⟨b, DerivedCategory.TStructure.t.isGE_of_iso
      ((Etale.scalarTensorIso (RingHom.ulift.{u + 1, u + 1} φ) c.Z).app H.obj) b⟩
  have := (ProEtale.properEtaleOriginScalarIsomorphism (A := A) (B := B) φ c.g H hH).1
  let eM : (sfIntrinsicExtensionByZero c.i A).mapDerivedCategory.obj M ≅
      (ProEtale.finiteCoefficientIntrinsicDerivedComparison c.Z A).obj H.obj :=
    (sfIntrinsicExtensionByZero c.i A).mapDerivedCategory.mapIso eK.symm ≪≫
      (FiniteCompactScalar.openSiteIso A c.i).symm.app G.obj
  exact IsIso.of_isIso_fac_left ((directImageScalarComparison φ c.g).naturality eM.inv)

end AlgebraicGeometry.ProEtale.SpShriekTransition
