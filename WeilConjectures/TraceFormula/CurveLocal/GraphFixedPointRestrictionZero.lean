/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.CurveLocal.ExchangeRestrictionTransfer
public import WeilConjectures.TraceFormula.CurveLocal.RestrictionZero
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsConstructible
public import WeilConjectures.SixFunctors.Etale.Derived.PrimaryDecomposition
public import WeilConjectures.TraceFormula.CurveLocal.StalkExchangeRestriction

/-!

# The étale supported restriction vanishes at the fixed point

Let `M` be a strictly local model of a curve (`AlgebraicGeometry.Etale.CurveLocalModel`): a smooth
curve `X` over an algebraically closed field `k`, an endomorphism `h` and a fixed point `y` at which
`h` contracts, for instance an iterate of the Frobenius at a fixed rational point
(`AlgebraicGeometry.Etale.CurveLocalModel.ofModelFrobenius`). Let `Λ` be a finite ring of exponent
invertible in `k`. For `K, L ∈ Dctf(X, Λ)` with `Ly^* K = 0`, this file proves that the pullback to
a point `z` over `y` of the étale exchange restriction `ρ_P : Lι^* Rc^! P ⟶ Rd^! LΔ^* P` of a
fixed square of the graph `c = (𝟙, h)`, `P = K ⊠ L`, vanishes
(`AlgebraicGeometry.Etale.CurveLocalModel.upperStar_map_exchangeRestriction_eq_zero`).

## Implementation details

The exponent of `Λ` is a product of prime powers `ℓ ^ a`, and the vanishing is checked after
extension of scalars to each `Λ ⧸ ℓ ^ a`, a ring of `ℓ`-power order
(`AlgebraicGeometry.Etale.eq_zero_of_forall_extendScalars_map_eq_zero`,
`AlgebraicGeometry.Etale.exists_extendScalars_map_exchangeRestriction_comp_eq`).
For `Λ` of `ℓ`-power order
`AlgebraicGeometry.Etale.CurveLocalModel.upperStar_map_exchangeRestriction_eq_zero_of_pow_eq_zero`:
interchanging the factors of `X ×_k X` turns the fixed square into a fixed square of the
transposed graph `(h, 𝟙)` and `P` into `L ⊠ K`
(`AlgebraicGeometry.Etale.exists_exchangeRestriction_comp_eq_of_isIso`). The geometric stalk at
`z` of the exchange restriction factors through the classical supported restriction `ρ_{a,b}`
on the strict localization
(`AlgebraicGeometry.Etale.CurveLocalModel.exists_geometricStalk_map_exchangeRestriction`), which
vanishes (`AlgebraicGeometry.Etale.CurveLocalModel.sectionsWithSupportRestriction_eq_zero`).
The global sections on `Spec k` are faithful.

-/


@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

namespace CurveLocalModel

variable {k : Type u} [Field k] [IsAlgClosed k] (M : CurveLocalModel k)

/-- **The supported restriction of the graph vanishes at the fixed point, primary
coefficients**: on a strictly local model, let `ι ≫ (𝟙, h) = d ≫ Δ` be a cartesian square with
`d` a closed immersion and `z` a point of its corner over the fixed point `y`. For a prime `ℓ`
invertible in `k`, a finite ring `Λ` of `ℓ`-power order and `K, L ∈ Dctf(X, Λ)` with `Ly^* K = 0`,
the pullback along `z` of the exchange restriction of `P = K ⊠ L` vanishes. -/
theorem upperStar_map_exchangeRestriction_eq_zero_of_pow_eq_zero (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] (hΛ : ∃ n : ℕ, (ℓ : Λ) ^ n = 0)
    {K L : DerivedCategory (Sheaf M.X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hK : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) M.X K)
    (hL : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) M.X L)
    (hKy : IsZero ((L((M.y)^*[ModuleCat.{u + 1} Λ])).obj K)) (w : 𝟙 M.X ≫ M.f = M.h ≫ M.f)
    [HasCompactification (pullback.lift (𝟙 M.X) M.h w)] {F : Scheme.{u}} {ι d : F ⟶ M.X}
    [IsClosedImmersion d] [HasCompactification d] [QuasiCompact d]
    (sq : IsPullback ι d (pullback.lift (𝟙 M.X) M.h w) (pullback.diagonal M.f))
    (z : Spec (.of k) ⟶ F) (hz : z ≫ d = M.y) :
    (L((z)^*[ModuleCat.{u + 1} Λ])).map
      (exchangeRestriction Λ sq (externalProduct (ModuleCat.{u + 1} Λ) M.f M.f K L)) = 0 := by
  let φ := (pullbackSymmetry M.f M.f).hom
  have hg : M.graph ≫ φ = pullback.lift (𝟙 M.X) M.h w := by
    apply pullback.hom_ext <;> simp [graph, φ]
  have hΔ : pullback.diagonal M.f ≫ φ = pullback.diagonal M.f := by
    apply pullback.hom_ext <;> simp [φ]
  have sq' : IsPullback ι d M.graph (pullback.diagonal M.f) :=
    sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso φ).symm (by simp) (by simp)
      (by rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq, hg])
      (by rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq]
          exact hΔ.symm)
  have : HasCompactification M.graph :=
    HasCompactification.of_isPullback (IsPullback.of_horiz_isIso (fst := 𝟙 M.X)
      (g := φ) ⟨by rw [Category.id_comp, hg]⟩)
  obtain ⟨s, β, hβ, hsβ⟩ := exists_exchangeRestriction_comp_eq_of_isIso Λ sq φ hg hΔ sq'
    (externalProduct (ModuleCat.{u + 1} Λ) M.f M.f K L)
  -- the pullback of `P = K ⊠ L` along the symmetry, a bounded below complex
  let P' : DerivedCategory.Plus
      (Sheaf (pullback M.f M.f).smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
    ⟨(L((φ)^*[ModuleCat.{u + 1} Λ])).obj (externalProduct (ModuleCat.{u + 1} Λ) M.f M.f K L),
      (constructibleFiniteTor_leftDerivedUpperStar _ φ
        (constructibleFiniteTor_externalProduct Λ M.f M.f hK hL)).1.1.1⟩
  suffices h0 : (L((z)^*[ModuleCat.{u + 1} Λ])).map (exchangeRestriction Λ sq' P'.obj) = 0 by
    have h1 := congrArg (L((z)^*[ModuleCat.{u + 1} Λ])).map hsβ
    rw [Functor.map_comp, Functor.map_comp, h0, Limits.comp_zero] at h1
    exact (Preadditive.IsIso.comp_right_eq_zero _ _).1 h1
  obtain ⟨e, s', hes⟩ := M.exists_geometricStalk_map_exchangeRestriction Λ sq' z hz P'
  obtain ⟨eP⟩ := nonempty_leftDerivedUpperStar_pullbackSymmetry_externalProduct_iso Λ M.f M.f K L
  rw [M.sectionsWithSupportRestriction_eq_zero ℓ hℓ hΛ L K hL hK hKy _
    (((leftDerivedUpperStarIsoMapDerivedCategory _ M.τ).app P'.obj).symm ≪≫
      (L((M.τ)^*[ModuleCat.{u + 1} Λ])).mapIso eP), Limits.comp_zero] at hes
  apply (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of k))).map_injective
  rw [Functor.map_zero]
  exact (Preadditive.IsIso.comp_right_eq_zero _ e.hom).1 hes

/-- **The supported restriction of the graph vanishes at the fixed point**: on a strictly local
model, let `ι ≫ (𝟙, h) = d ≫ Δ` be a cartesian square with `d` a closed immersion and `z` a point
of its corner over the fixed point `y`. For a finite ring `Λ` of exponent invertible in `k` and
`K, L ∈ Dctf(X, Λ)` with `Ly^* K = 0`, the pullback along `z` of the exchange restriction of
`P = K ⊠ L` vanishes.

The exponent `n` of `Λ` is a product of prime powers `ℓ ^ a_ℓ`, and the vanishing is checked after
extension of scalars to each `Λ ⧸ ℓ ^ a_ℓ`
(`AlgebraicGeometry.Etale.eq_zero_of_forall_extendScalars_map_eq_zero`), which commutes with the
exchange restriction and with external products, where it is
`AlgebraicGeometry.Etale.CurveLocalModel.upperStar_map_exchangeRestriction_eq_zero_of_pow_eq_zero`.
-/
theorem upperStar_map_exchangeRestriction_eq_zero {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]
    [HasInvertibleExponent Λ (Spec (.of k))]
    {K L : DerivedCategory (Sheaf M.X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hK : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) M.X K)
    (hL : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) M.X L)
    (hKy : IsZero ((L((M.y)^*[ModuleCat.{u + 1} Λ])).obj K)) (w : 𝟙 M.X ≫ M.f = M.h ≫ M.f)
    [hc : HasCompactification (pullback.lift (𝟙 M.X) M.h w)] {F : Scheme.{u}} {ι d : F ⟶ M.X}
    [IsClosedImmersion d] [HasCompactification d] [QuasiCompact d]
    (sq : IsPullback ι d (pullback.lift (𝟙 M.X) M.h w) (pullback.diagonal M.f))
    (z : Spec (.of k) ⟶ F) (hz : z ≫ d = M.y) :
    (L((z)^*[ModuleCat.{u + 1} Λ])).map
      (exchangeRestriction Λ sq (externalProduct (ModuleCat.{u + 1} Λ) M.f M.f K L)) = 0 := by
  have : Smooth M.f := SmoothOfRelativeDimension.smooth 1 M.f
  have : HasInvertibleExponent Λ M.X := .of_hom M.f
  have hP : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) M.X
      ((L((pullback.diagonal M.f)^*[ModuleCat.{u + 1} Λ])).obj
        (externalProduct (ModuleCat.{u + 1} Λ) M.f M.f K L)) :=
    constructibleFiniteTor_leftDerivedUpperStar _ _
      (constructibleFiniteTor_externalProduct Λ M.f M.f hK hL)
  obtain ⟨n, hn, hΛn, hu⟩ := HasInvertibleExponent.exists_isUnit_natCast (Λ := Λ)
    (X := Spec (.of k))
  have hnk : (n : k) ≠ 0 := by
    simpa using (hu.map (Scheme.ΓSpecIso (.of k)).hom.hom).ne_zero
  refine eq_zero_of_forall_extendScalars_map_eq_zero (Nat.pos_iff_ne_zero.1 hn) hΛn _
    fun ℓ hℓ ↦ ?_
  have : Fact ℓ.Prime := ⟨Nat.prime_of_mem_primeFactors hℓ⟩
  have hℓk : (ℓ : k) ≠ 0 := fun h0 ↦ hnk <| by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mem_primeFactors hℓ
    rw [hq, Nat.cast_mul, h0, zero_mul]
  let S := Λ ⧸ Ideal.span {((ℓ ^ n.factorization ℓ : ℕ) : Λ)}
  have hS : ∃ a : ℕ, (ℓ : S) ^ a = 0 := ⟨n.factorization ℓ, by
    rw [← Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)⟩
  have : Finite S := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  -- extension of scalars to `S` commutes with `Lz^*` and with the exchange restriction
  refine NatIso.map_eq_zero_of_map_eq_zero
    (leftDerivedUpperStarEtaleSheafExtendScalarsIso (algebraMap Λ S) z) ?_
  obtain ⟨s, β, _, hsβ⟩ :=
    exists_extendScalars_map_exchangeRestriction_comp_eq Λ S M.f sq _ hP
  suffices h0 : (L((z)^*[ModuleCat.{u + 1} S])).map (exchangeRestriction S sq
      ((L(sheafExtendScalars (algebraMap Λ S) (pullback M.f M.f))).obj
        (externalProduct (ModuleCat.{u + 1} Λ) M.f M.f K L))) = 0 by
    have h1 := congrArg (L((z)^*[ModuleCat.{u + 1} S])).map hsβ
    rw [Functor.map_comp, Functor.map_comp, h0, Limits.comp_zero] at h1
    exact (Preadditive.IsIso.comp_right_eq_zero _ _).1 h1
  -- and with external products
  obtain ⟨eP⟩ := nonempty_extendScalars_externalProduct_iso Λ S M.f M.f K L
  have : (L(sheafExtendScalars (algebraMap Λ S) (Spec (.of k)))).PreservesZeroMorphisms :=
    have :=
      (leftDerivedEtaleSheafExtendScalarsAdjunction (algebraMap Λ S) (Spec (.of k))).isLeftAdjoint
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  have hKy' : IsZero ((L((M.y)^*[ModuleCat.{u + 1} S])).obj
      ((L(sheafExtendScalars (algebraMap Λ S) M.X)).obj K)) :=
    (Functor.map_isZero _ hKy).of_iso
      ((leftDerivedUpperStarEtaleSheafExtendScalarsIso (algebraMap Λ S) M.y).app K)
  have h3 := M.upperStar_map_exchangeRestriction_eq_zero_of_pow_eq_zero ℓ hℓk hS
    (constructibleFiniteTor_leftDerivedSheafExtendScalars M.f hK)
    (constructibleFiniteTor_leftDerivedSheafExtendScalars M.f hL) hKy' w sq z hz
  refine (Preadditive.IsIso.comp_right_eq_zero _
    ((L((z)^*[ModuleCat.{u + 1} S])).map ((R(d)^![S]).map
      ((L((pullback.diagonal M.f)^*[ModuleCat.{u + 1} S])).map eP.hom)))).1 ?_
  refine (Functor.map_comp _ _ _).symm.trans <|
    (congrArg (L((z)^*[ModuleCat.{u + 1} S])).map
      (exchangeRestriction_naturality S sq eP.hom)).trans
      <| (Functor.map_comp _ _ _).trans <| (congrArg (_ ≫ ·) h3).trans Limits.comp_zero


end CurveLocalModel

end AlgebraicGeometry.Etale
