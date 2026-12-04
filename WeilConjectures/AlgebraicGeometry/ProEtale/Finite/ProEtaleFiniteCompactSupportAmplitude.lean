/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.Finite.FiniteTorAmplitude
public import WeilConjectures.AlgebraicGeometry.Sf.SfIntrinsicCompactSupport
public import WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleCohomologicalSupport
public import WeilConjectures.Compactification.FiniteFieldDatum.FiniteFieldFiberSupplement
import all WeilConjectures.AlgebraicGeometry.Compact.CompactSupportUniformTorBound
import all WeilConjectures.SixFunctors.Etale.EtaleGeometricBiduality
import WeilConjectures.AlgebraicGeometry.Etale.Compact.EtaleCompactSupportAmplitude
import WeilConjectures.AlgebraicGeometry.Finite.Ring.FiniteRingConstructibleDerivedOrigin
import WeilConjectures.AlgebraicGeometry.Finite.Type.FiniteTypeFibreDimensionBound
import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.CompactSupport
import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekIndependence
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Cohomological amplitude of finite-coefficient compact support

For a separated morphism of finite type `f : X → Y` over a finite field with a compactification,
the intrinsic pro-étale compact support `Rg_* j_!` with coefficients `𝒪_E/πⁿ` sends
constructible complexes with cohomology in `[a, b]` to complexes with cohomology in
`[a, b + 2d]`, for a bound `d` on the dimensions of the geometric fibres of `f`, independent of
`E` and `n`.

## Implementation details

A constructible complex is the pro-étale pullback of a bounded constructible étale complex, and
the pro-étale pullback detects the cohomological support. The étale compact support is left
t-exact, and raises the upper bound by at most `2d` by the vanishing for sheaves
(`Etale.isZero_homology_rightDerivedLowerShriek_of_geometricFiberDimensionLE`) and dévissage.
The étale and pro-étale compact supports are compared as in the uniform Tor bound of
`AlgebraicGeometry.Compact.CompactSupportUniformTorBound`.

## References

* [Stacks, Tag 0F10], [Stacks, Tag 095U]
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 4096

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale

/-- A finite bound for the dimensions of the geometric fibres of a morphism of finite type
with quasi-compact target. -/
private theorem exists_geometricFibre_bound {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [CompactSpace Y] :
    ∃ d : ℕ, ∀ y : Y, topologicalKrullDim
      (pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap (Y.residueField y) (AlgebraicClosure (Y.residueField y)))) ≫
          Y.fromSpecResidueField y) : Scheme.{u}) ≤ (d : WithBot ℕ∞) := by
  obtain ⟨d, hd⟩ := exists_fibre_dimension_bound f
  refine ⟨d, fun y ↦ ?_⟩
  have he := topologicalKrullDim_pullback_eq_of_field
    (k := Y.residueField y) (pullback.snd f (Y.fromSpecResidueField y))
    (Spec.map (CommRingCat.ofHom
      (algebraMap (Y.residueField y) (AlgebraicClosure (Y.residueField y)))))
  have hi := IsHomeomorph.topologicalKrullDim_eq _
    (pullbackLeftPullbackSndIso f (Y.fromSpecResidueField y)
      (Spec.map (CommRingCat.ofHom
        (algebraMap (Y.residueField y)
          (AlgebraicClosure (Y.residueField y)))))).hom.homeomorph.isHomeomorph
  exact (hi.symm.trans he).le.trans (hd y)

/-- For a separated morphism of finite type over a finite field with a compactification, there
is `d` such that the intrinsic finite-coefficient compact support sends constructible
complexes with cohomology in `[a, b]` to complexes with cohomology in `[a, b + 2d]`. -/
theorem exists_sfIntrinsicCompactSupport_cohomologicalSupport_subset
    (D : WeilConjectures.FiniteFieldDatum.{u}) (l : ℕ) [Fact l.Prime] (hl : l ≠ D.p)
    {X Y : Scheme.{u}} [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
    [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
    {f : X ⟶ Y} [f.IsOver (Spec (.of D.k))] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (c : Compactification f) :
    ∃ d : ℕ, ∀ (E : Type u) [Field E] [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
      (n : ℕ) (hn : 1 ≤ n)
      (K : Scheme.proEtaleDerivedCategory X (Padic.coefficientExtensionRing l E n)),
      Scheme.intrinsicFiniteTorsionConstructible l E n hn X K → ∀ a b : ℤ,
      Scheme.proEtaleCohomologicalSupport K ⊆ Set.Icc a b →
      letI := Padic.finite_coefficientExtensionRing l E n hn
      Scheme.proEtaleCohomologicalSupport
          ((Scheme.sfIntrinsicCompactSupport c (Padic.coefficientExtensionRing l E n)).obj K) ⊆
        Set.Icc a (b + 2 * (d : ℤ)) := by
  classical
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of D.k))
  obtain ⟨d, hd⟩ := exists_geometricFibre_bound f
  refine ⟨d, fun E _ _ _ n hn K hK ↦ ?_⟩
  let B := Padic.coefficientExtensionRing l E n
  let : Finite B := Padic.finite_coefficientExtensionRing l E n hn
  let Λ := ULift.{u + 1, u} B
  let : HasInvertibleExponent Λ (Spec (.of D.k)) :=
    WeilConjectures.coefficient_invertible_exponent D l hl E n
  let : HasCompactification f := c.hasCompactification
  let : HasInvertibleExponent Λ X := HasInvertibleExponent.of_hom (X ↘ Spec (.of D.k))
  let : HasInvertibleExponent Λ Y := HasInvertibleExponent.of_hom (Y ↘ Spec (.of D.k))
  let : QuasiCompact c.i := c.quasiCompact_openImmersion inferInstance
  -- the statement for a nonempty interval
  have main (a b : ℤ) (hab : a ≤ b)
      (h : Scheme.proEtaleCohomologicalSupport K ⊆ Set.Icc a b) :
      Scheme.proEtaleCohomologicalSupport
          ((Scheme.sfIntrinsicCompactSupport c B).obj K) ⊆ Set.Icc a (b + 2 * (d : ℤ)) := by
    have hvan (i : ℤ) (hi : i < a ∨ b < i) :
        IsZero ((DerivedCategory.homologyFunctor _ i).obj K) := by
      by_contra hz
      have := h hz
      rcases hi with hi | hi
      · exact absurd this.1 (not_le.mpr hi)
      · exact absurd this.2 (not_le.mpr hi)
    obtain ⟨K₀, ⟨eK⟩⟩ := (finiteRing_constructibleDerived_origin X B).2.2.1 K |>.mpr
      ⟨hK.2, a, b, hab, hvan⟩
    have hKb := (etale_bounded_iff X Λ K₀.obj).mp K₀.property
    have hvan₀ := ((finiteRing_constructibleDerived_origin X B).2.2.2 K₀.obj a b).mpr
      (fun i hi ↦ (hvan i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso eK))
    have hge : K₀.obj.IsGE a := (DerivedCategory.isGE_iff K₀.obj a).mpr
      (fun i hi ↦ hvan₀ i (.inl hi))
    have hle : K₀.obj.IsLE b := (DerivedCategory.isLE_iff K₀.obj b).mpr
      (fun i hi ↦ hvan₀ i (.inr hi))
    have hbK : DerivedCategory.TStructure.t.bounded K₀.obj := ⟨⟨a, hge⟩, ⟨b, hle⟩⟩
    let H := Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} Λ) f
    let L := H.obj K₀.obj
    have hLge : L.IsGE a := Etale.isGE_rightDerivedLowerShriek_obj Λ f K₀.obj hbK a
    have hsheaf (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
        (H.obj ((DerivedCategory.singleFunctor _ 0).obj F)).IsLE (2 * (d : ℤ)) := by
      apply (DerivedCategory.isLE_iff _ _).mpr
      intro q hq
      let Fplus := (DerivedCategory.Plus.singleFunctor
        (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) 0).obj F
      have hz := Etale.isZero_homology_rightDerivedLowerShriek_of_geometricFiberDimensionLE
        D.k Λ X Y f d hd F q hq
      exact hz.of_iso ((DerivedCategory.homologyFunctor _ q).mapIso
        ((Etale.rightDerivedLowerShriekOfCompactificationPlusιIso Λ
          (Etale.compactSupportAmplitudeCompactification D.k Y f)
          (HasCompactification.compactification f)).app Fplus)).symm
    have hLle : L.IsLE (b + 2 * (d : ℤ)) :=
      DerivedCategory.isLE_obj_of_isLE H (2 * (d : ℤ)) hsheaf K₀.obj hbK b
    let Kplus : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
      ⟨K₀.obj, hKb.1.1⟩
    let ei : (etaleOriginOpenComparison B X).obj K₀.obj ≅ K :=
      (comparison_coordinates B X).symm.app K₀.obj ≪≫ eK
    let ec := (Etale.rightDerivedLowerShriekOfCompactificationPlusιIso Λ
      (HasCompactification.compactification f) c).app Kplus
    let eo : (finiteCoefficientIntrinsicDerivedComparison Y B).obj L ≅
        (Scheme.sfIntrinsicCompactSupport c B).obj K :=
      (comparison_coordinates B Y).app L ≪≫
        (etaleOriginOpenComparison B Y).mapIso ec ≪≫ compact_comparison B c Kplus ≪≫
        (sfIntrinsicDerivedOpen B c.i ⋙ proEtaleConstantDerivedDirectImage c.g B).mapIso ei
    have hv' := ((finiteRing_constructibleDerived_origin Y B).2.2.2 L a
      (b + 2 * (d : ℤ))).mp (fun q hq ↦ by
        rcases hq with hq | hq
        · exact (DerivedCategory.isGE_iff L a).mp hLge q hq
        · exact (DerivedCategory.isLE_iff L (b + 2 * (d : ℤ))).mp hLle q hq)
    intro q hq
    by_contra hq'
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hq'
    exact hq ((hv' q hq').of_iso ((DerivedCategory.homologyFunctor _ q).mapIso eo).symm)
  intro a b h q hq
  by_cases hab : a ≤ b
  · exact main a b hab h hq
  · have hempty : Scheme.proEtaleCohomologicalSupport K = ∅ :=
      Set.eq_empty_of_forall_notMem fun r hr ↦ hab ((h hr).1.trans (h hr).2)
    have ha := main a a le_rfl (by simp [hempty]) hq
    have hb := main b b le_rfl (by simp [hempty]) hq
    exact ⟨ha.1, hb.2⟩

end AlgebraicGeometry.ProEtale
