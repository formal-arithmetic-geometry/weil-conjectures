/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ClosedImmersionLiftReduced
public import WeilConjectures.AlgebraicGeometry.FrobeniusTwistFixedPoints
public import WeilConjectures.AlgebraicGeometry.GeometricFiberFrobenius
public import WeilConjectures.Compactification.NagataCompactification
public import WeilConjectures.EtaleCohomology.PoincareDuality.CompactSupportPerfect
public import WeilConjectures.SixFunctors.Etale.Derived.AdicFrobenius
public import WeilConjectures.SixFunctors.Etale.Derived.CorrespondenceRestriction
public import WeilConjectures.SixFunctors.Etale.Derived.FrobeniusCorrespondence
public import WeilConjectures.SixFunctors.Etale.Derived.StalkFrobeniusIterate
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarCompTransport
public import WeilConjectures.SixFunctors.Etale.Derived.WeilComplex
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.Affine
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.ClosedUnitCorrespondence
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.FrobeniusPullback
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.OpenCounitCorrespondence
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.ProperTriangleAdditivity
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.RelativeFrobenius

/-!
# The Grothendieck–Lefschetz trace formula with finite coefficients

Let `X₀` be a separated scheme of finite type over a finite field `k = 𝔽_q`, with geometric
fibre `X = X₀ ×_k k̄`, scheme Frobenius `Φ_X` (`Scheme.Hom.geometricFiberFrobenius`), geometric
Galois Frobenius `g_X` (`Scheme.Hom.geometricGaloisFrobenius`) over the geometric Frobenius `σ`
of `Spec k̄`, and let `Λ` be a finite ring whose exponent is invertible in `k̄`.

For `K ∈ Dᵇctf(X, Λ)` and a Frobenius correspondence `ψ : LΦ_X^* K ⟶ K`, not necessarily
invertible, the trace formula for Frobenius correspondences reads
```
tr_Λ(T_{c_m}(ψ_m) ∣ RΓ_c(X, K)) = ∑_{x̄ = Φ_X^m(x̄)} tr_Λ(ψ_{m,x̄} ∣ K_x̄)
```
for every `m ≥ 1`, the traces being categorical traces in `D(Λ)` for the Koszul braiding.

For a Weil datum `φ : Lg_X^* K ⟶ K`, the global Frobenius operator `F_{c,m} = F_c(φ^{[m]})` on
`RΓ_c(X, K)` and the local Frobenius operators `F_{x̄,m} = F_x̄(φ^{[m]})` on the stalks at the
points `x̄ ∈ X(k̄)` fixed by `(g_X^m, σ^m)`, that is at the points of `X₀(𝔽_{q^m})`
(`Etale.globalOperator`, `Etale.localOperator`), are the operators of the Frobenius
correspondence `ψ = φ ∘ κ_{1,K}`,
and the points fixed by `(g_X^m, σ^m)` are the points fixed by `Φ_X^m`. This gives
```
tr_Λ(F_{c,m} ∣ RΓ_c(X, K)) = ∑_{x̄} tr_Λ(F_{x̄,m} ∣ K_x̄).
```

## Main statements

- `AlgebraicGeometry.Etale.trace_frobeniusCompactOperator_eq_finsum`: the trace formula for
  Frobenius correspondences, from its affine case
  `AlgebraicGeometry.Etale.frobeniusTraceFormulaHolds_of_isAffine` and the additivity of the
  global trace along an open subscheme and its closed complement
  `AlgebraicGeometry.Etale.trace_frobeniusCompactOperator_eq_add`.
- `AlgebraicGeometry.Etale.trace_frobeniusCompactOperator_eq_add`: the additivity, from the
  additivity along the localization triangle on `X`
  `AlgebraicGeometry.Etale.trace_frobeniusCompactOperator_eq_add_lowerShriek` and the
  comparison of the operators on `RΓ_c(X, Rj_! K_{|U})` and `RΓ_c(U, K_{|U})`
  (`AlgebraicGeometry.Etale.frobeniusCompactOperator_lowerShriekFrobeniusCorrespondence`), and
  likewise for `Z`.
- `AlgebraicGeometry.Etale.frobeniusTraceFormulaHolds_of_isAffine`: the affine case, the trace
  formula in degree one for the model Frobenius `Φ_X^m` of the model `X₀ ×_k 𝔽_{q^m}`
  (`AlgebraicGeometry.Etale.traceFormulaHolds_of_isAffine`).
- `AlgebraicGeometry.Etale.FrobeniusTraceFormulaHolds.of_isCompl`: the trace formula for an open
  subscheme and its closed complement gives the trace formula for `X₀`.
- `AlgebraicGeometry.Etale.correspondenceOperator_iterateHom_geometricFiberFrobenius`,
  `AlgebraicGeometry.Etale.frobeniusStalkMap_iterateHom_geometricFiberFrobenius`: the operators
  of `κ_{m,K} ≫ v` are the Frobenius operators of `v`.
- `AlgebraicGeometry.Etale.geometricFixedPointEquiv`: the points fixed by `(g_X^m, σ^m)` are the
  points fixed by `Φ_X^m`.
- `AlgebraicGeometry.Etale.finite_geometricFixedPoint`: `X₀(𝔽_{q^m})` is finite for `m ≥ 1`.
- `AlgebraicGeometry.Etale.trace_globalOperator_iterateWeilDatum_eq_finsum`: the formula for an
  arbitrary Weil datum `φ`, not necessarily invertible.
- `AlgebraicGeometry.Etale.WeilComplex.trace_globalOperator_eq_finsum`: the formula for a strict
  Weil complex.

## Implementation details

The trace formula for all Frobenius correspondences on `X₀`
(`AlgebraicGeometry.Etale.FrobeniusTraceFormulaHolds`) is proved by induction on the number of
affine opens covering `X₀`: removing one affine open `U₀` leaves its reduced closed complement
`Z₀`, covered by one affine open fewer, and the formula for `X₀` follows from those for `U₀` and
`Z₀` by additivity. On the local side, the points of `X` fixed by `Φ_X^m` are those of `U` and
of `Z` (`AlgebraicGeometry.Etale.bijective_sumElim_frobeniusFixedPointMap`), and the stalks of the
restrictions of `ψ` are those of `ψ` (`AlgebraicGeometry.Etale.trace_frobeniusStalkMap_restrict`).
The duals on `U` and `Z` needed to apply the formula there exist by perfectness
(`AlgebraicGeometry.Etale.isPerfect_compactlySupportedGlobalSections`,
`AlgebraicGeometry.Etale.isPerfect_geometricStalk`).

The additivity on `X₀` is reduced to the localization triangle
`Rj_! K_{|U} ⟶ K ⟶ Ri_! K_{|Z} ⟶` on `X` itself: the composition isomorphisms
`RΓ_c(X, Rj_! K_{|U}) ≅ RΓ_c(U, K_{|U})` and `RΓ_c(X, Ri_! K_{|Z}) ≅ RΓ_c(Z, K_{|Z})`
intertwine the operators of the pushforwards `ψ'_U = Rj_! ψ_{|U} ∘ θ_{j,1}` and
`ψ'_Z = Ri_! ψ_{|Z} ∘ θ_{i,1}` of the restrictions with those of the restrictions. The
additivity along the localization triangle
(`AlgebraicGeometry.Etale.trace_frobeniusCompactOperator_eq_add_lowerShriek`) is moved to a
compactification `X̄₀` of `X₀` over `k`, by the same composition isomorphisms for the open
immersion `X ⟶ X̄`. On `X̄` the localization triangle, pushed forward, is a distinguished triangle
with compatible correspondences: the counit `Rj_! Lj^* K ⟶ K` and the unit `K ⟶ Ri_! Li^* K`
intertwine `ψ'_U`, `ψ` and `ψ'_Z`
(`AlgebraicGeometry.Etale.lowerShriekOpenCounit_comp_eq`,
`AlgebraicGeometry.Etale.lowerShriekClosedUnit_comp_eq`), and there are no morphisms from the
open piece shifted by one to the pushforward along `Φ^m` of the closed piece. Over the proper base
the traces then add up
(`AlgebraicGeometry.Etale.trace_correspondenceOperator_eq_add_of_distTriang`). A morphism of
distinguished triangles alone would not suffice: over `ℤ/ℓ²` the trace is not additive along an
arbitrary endomorphism of a distinguished triangle
(`DerivedCategory.exists_triangle_endomorphism_trace_ne_add`).

The geometric fibre over `k̄` (`AlgebraicGeometry.Scheme.Hom.geometricFiberOverField`) lies over
`Spec k̄` with the ring structure `Field.toCommRing`, as in the statements over a field `Ω` that
are applied to it, so that the objects of `D(Λ)` they produce are syntactically the ones in the
statements here and their duals are found by instance search.

The fixed points are morphisms `x̄ : Spec k̄ ⟶ X` over `Spec k̄`; there are finitely many of
them, and the sums are `finsum`s. The perfectness of `RΓ_c(X, K)` and of the stalks is given by
right duals, as in
`AlgebraicGeometry.Etale.AdicSystem.FrobeniusSystem.exists_trace_eq_globalOperatorFamily`; the
traces do not depend on their choice. The Frobenius operators use the iterates `endIterate` and
the Frobenius correspondences the iterates `ProEtale.iterateHom`; they agree
(`AlgebraicGeometry.Etale.endIterate_eq_iterateHom`,
`AlgebraicGeometry.Etale.eqToHom_comp_iterateWeilDatum`). The lemma `endIterate_eq_iterateHom` is
`endIterate_eq_pow` with the right-hand side folded back into `iterateHom`, for rewriting.

The operator of `κ_{m,K} ≫ v` is compared with the global Frobenius operator of `v` through the
factorization `Φ_X^m = F_X ≫ g_X^m` by the absolute `q ^ m`-power Frobenius `F_X`
(`AlgebraicGeometry.Etale.iterateHom_geometricFiberFrobenius_eq`), under which `κ_m` is the
trivialization of `L(F_X)^*`
(`AlgebraicGeometry.Etale.leftDerivedUpperStarGeometricFiberFrobeniusIterateIso_hom_app_eq`), and
`AlgebraicGeometry.Etale.correspondenceOperator_comp_eq_globalOperator`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (.of k))

/-- The model Frobenius `Φ₀` of a scheme locally of finite type over `k` is finite. -/
instance [LocallyOfFiniteType f] : IsFinite f.modelFrobenius :=
  f.isFrobenius_modelFrobenius.isFinite f

/-- The scheme Frobenius `Φ_X` of the geometric fibre of a scheme locally of finite type over
`k` is finite. -/
instance [LocallyOfFiniteType f] : IsFinite f.geometricFiberFrobenius :=
  geometricFiberMap_of_isStableUnderBaseChange (P := @IsFinite) _ _ inferInstance

/-- The geometric fibre `X = X₀ ×_k k̄` of a scheme over `k`, as a scheme over `k̄`. -/
noncomputable abbrev geometricFiberOverField :
    Over (Spec (@CommRingCat.of (AlgebraicClosure k) Field.toCommRing)) :=
  Over.mk f.geometricFiberToAlgebraicClosure

/-- The scheme Frobenius `Φ_X` of the geometric fibre, as an endomorphism over `k̄`. -/
noncomputable abbrev geometricFiberFrobeniusOverField :
    f.geometricFiberOverField ⟶ f.geometricFiberOverField :=
  Over.homMk f.geometricFiberFrobenius
    f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure

/-- The base change `φ_k̄ : Y ⟶ X` of a morphism `φ : Y₀ ⟶ X₀` over `k`, as a morphism
over `k̄`. -/
noncomputable abbrev geometricFiberMapOverField {Y₀ : Scheme.{u}} (φ : Y₀ ⟶ X₀) :
    (φ ≫ f).geometricFiberOverField ⟶ f.geometricFiberOverField :=
  Over.homMk (geometricFiberMap φ rfl)
    (geometricFiberMap_comp_geometricFiberToAlgebraicClosure φ rfl)

instance [LocallyOfFiniteType f] : LocallyOfFiniteType f.geometricFiberOverField.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (specAlgebraicClosure k).hom))

instance [QuasiCompact f] : QuasiCompact f.geometricFiberOverField.hom :=
  inferInstanceAs (QuasiCompact (Limits.pullback.snd f (specAlgebraicClosure k).hom))

instance [IsSeparated f] : IsSeparated f.geometricFiberOverField.hom :=
  inferInstanceAs (IsSeparated (Limits.pullback.snd f (specAlgebraicClosure k).hom))

instance [LocallyOfFiniteType f] : IsFinite f.geometricFiberFrobeniusOverField.left :=
  inferInstanceAs (IsFinite f.geometricFiberFrobenius)

/-- The base change `φ_k̄` of a morphism over `k` commutes with the scheme Frobenii. -/
lemma geometricFiberFrobeniusOverField_comp_map {Y₀ : Scheme.{u}}
    (φ : Y₀ ⟶ X₀) :
    (φ ≫ f).geometricFiberFrobeniusOverField ≫ f.geometricFiberMapOverField φ =
      f.geometricFiberMapOverField φ ≫ f.geometricFiberFrobeniusOverField := by
  ext1
  exact (geometricFiberMap_comp_geometricFiberFrobenius φ rfl).symm

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Etale

open Scheme

open ProEtale (iterateHom)

open ProEtale.CondensedRing (IsModelFrobenius RationalPoint frobeniusIterate frobeniusIterate_left
  exists_finiteField_natCard_eq_pow rationalPoint_left_comp_hom)

section Iterate

/-- The iterate `endIterate g m` is the iterate `ProEtale.iterateHom g m`. -/
lemma endIterate_eq_iterateHom {X : Scheme.{u}} (g : X ⟶ X) (m : ℕ) :
    endIterate g m = iterateHom g m :=
  endIterate_eq_pow g m

/-- The iterates of an automorphism are its powers in `Aut X`. -/
lemma endIterate_hom_eq_pow_hom {X : Scheme.{u}} (e : Aut X) (m : ℕ) :
    endIterate e.asIso.hom m = (e ^ m).asIso.hom := by
  induction m with
  | zero => rfl
  | succ m ih => rw [endIterate_succ, ih, pow_succ, Aut.mul_asIso, Iso.trans_hom]

variable {Λ : Type (u + 1)} [CommRing Λ]

/-- The iterates `iterateWeilDatum` (along `endIterate`) and `weilDatumIterate` (along
`ProEtale.iterateHom`) of a Weil datum agree, up to the identification
`endIterate g m = iterateHom g m`. -/
lemma eqToHom_comp_iterateWeilDatum {X : Scheme.{u}} (g : X ⟶ X)
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : (L((g)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) (m : ℕ) :
    eqToHom (by rw [endIterate_eq_iterateHom]) ≫ iterateWeilDatum Λ g φ m =
      weilDatumIterate φ m := by
  induction m with
  | zero => exact Category.id_comp _
  | succ m ih =>
    rw [iterateWeilDatum, weilDatumIterate_succ, ← ih, Functor.map_comp,
      ← eqToHom_comp_leftDerivedUpperStarComp_hom_app g (endIterate_eq_iterateHom g m).symm
        (by rw [ProEtale.iterateHom_succ, endIterate_eq_iterateHom])
        (ProEtale.iterateHom_succ g m) rfl]
    erw [Category.assoc, eqToHom_trans_assoc]
    simp

end Iterate

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (.of k))

/-- The `m`-th power of the inverse `σ⁻¹` of the geometric Frobenius of `Spec k̄` is the
absolute `q ^ m`-power Frobenius of `Spec k̄`. -/
lemma specGeometricFrobenius_pow_inv_eq_iterateFrobenius (hp : (ringChar k).Prime)
    (hK : (ringChar k : Γ(Spec (.of (AlgebraicClosure k)), ⊤)) = 0) (m : ℕ) :
    (specGeometricFrobenius k ^ m).asIso.inv =
      (Spec (.of (AlgebraicClosure k))).iterateFrobenius hp hK
        (FiniteField.frobeniusExponent k * m) := by
  induction m with
  | zero =>
    rw [pow_zero, mul_zero, Scheme.iterateFrobenius_zero]
    rfl
  | succ m ih =>
    rw [pow_succ, Aut.mul_asIso, Iso.trans_inv, ih, mul_add_one, Scheme.iterateFrobenius_add,
      specGeometricFrobenius_inv_eq_iterateFrobenius k hp hK]

/-- A `k̄`-point `x̄` of the geometric fibre is fixed by the `m`-th iterate of the scheme
Frobenius `Φ_X` if and only if it is fixed by the pair `(g_X^m, σ^m)`. -/
lemma comp_iterateHom_geometricFiberFrobenius_eq_self_iff
    (x : Spec (.of (AlgebraicClosure k)) ⟶ f.geometricFiber) (m : ℕ) :
    x ≫ iterateHom f.geometricFiberFrobenius m = x ↔
      endIterate (specGeometricFrobenius k).asIso.hom m ≫ x =
        x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m := by
  have hp := FiniteField.ringChar_prime (k := k)
  have hK : (ringChar k : Γ(Spec (.of (AlgebraicClosure k)), ⊤)) = 0 :=
    isOfCharacteristic_Spec ringChar_cast_algebraicClosure
  have hX : (ringChar k : Γ(f.geometricFiber, ⊤)) = 0 := f.isOfCharacteristic_geometricFiber
  have H := comp_iterateFrobenius hp x hX hK
    (FiniteField.frobeniusExponent k * m)
  rw [Hom.iterateFrobenius_geometricFiber_mul_eq,
    ← specGeometricFrobenius_pow_inv_eq_iterateFrobenius hp hK] at H
  rw [endIterate_hom_eq_pow_hom, endIterate_hom_eq_pow_hom, ← Iso.eq_inv_comp, ← Category.assoc,
    ← Iso.comp_inv_eq, ← H, ← Category.assoc, eq_comm]
  exact (cancel_mono _).symm


/-- The points `x̄ ∈ X(k̄)` of the geometric fibre fixed by `(g_X^m, σ^m)`, that is
`σ^m ≫ x̄ = x̄ ≫ g_X^m`: the points of `X₀(𝔽_{q^m})`. -/
abbrev geometricFixedPoint (m : ℕ) : Type u :=
  {x : Spec (.of (AlgebraicClosure k)) ⟶ f.geometricFiber //
    x ≫ f.geometricFiberToAlgebraicClosure = 𝟙 _ ∧
      endIterate (specGeometricFrobenius k).asIso.hom m ≫ x =
        x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m}

/-- The points `x̄ ∈ X(k̄)` of the geometric fibre over `k̄` fixed by the `m`-th iterate of the
scheme Frobenius `Φ_X`, that is `x̄ ≫ Φ_X^m = x̄`. -/
abbrev frobeniusFixedPoint (m : ℕ) : Type u :=
  {x : Spec (.of (AlgebraicClosure k)) ⟶ f.geometricFiber //
    x ≫ f.geometricFiberToAlgebraicClosure = 𝟙 _ ∧
      x ≫ iterateHom f.geometricFiberFrobenius m = x}

/-- The bijection between the points fixed by `(g_X^m, σ^m)` (the points of `X₀(𝔽_{q^m})`) and
the `k̄`-points of the geometric fibre fixed by the `m`-th iterate of the scheme Frobenius
`Φ_X`; the underlying morphisms are the same. -/
def geometricFixedPointEquiv (m : ℕ) : geometricFixedPoint f m ≃ frobeniusFixedPoint f m :=
  Equiv.subtypeEquivRight fun x ↦
    and_congr_right' (comp_iterateHom_geometricFiberFrobenius_eq_self_iff f x m).symm

@[simp]
lemma coe_geometricFixedPointEquiv_apply (m : ℕ) (x : geometricFixedPoint f m) :
    (geometricFixedPointEquiv f m x).val = x.val :=
  rfl

@[simp]
lemma coe_geometricFixedPointEquiv_symm_apply (m : ℕ) (x : frobeniusFixedPoint f m) :
    ((geometricFixedPointEquiv f m).symm x).val = x.val :=
  rfl

/-- The points of `X₀(𝔽_{q^m})`, `m ≥ 1`, are finite. -/
theorem finite_geometricFixedPoint [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    {m : ℕ} (hm : m ≠ 0) : Finite (geometricFixedPoint f m) := by
  have hp := FiniteField.ringChar_prime (k := k)
  have hK : (ringChar k : Γ(Spec (.of (AlgebraicClosure k)), ⊤)) = 0 :=
    isOfCharacteristic_Spec ringChar_cast_algebraicClosure
  have := f.finite_fixedPoints_comp_absoluteFrobenius (𝟙 X₀) (Category.id_comp f) hm
    (AlgebraicClosure k) (Scheme.specAlgebraicClosure k).hom
  obtain ⟨ρ, hρ, hσ⟩ : ∃ ρ : CommRingCat.of (AlgebraicClosure k) ⟶ .of (AlgebraicClosure k),
      (∀ r, ρ.hom r = r ^ (Nat.card k ^ m)) ∧
        Spec.map ρ = (specGeometricFrobenius k ^ m).asIso.inv := by
    refine ⟨CommRingCat.ofHom (iterateFrobeniusOfPrime (AlgebraicClosure k) hp
      ringChar_cast_algebraicClosure (FiniteField.frobeniusExponent k * m)), fun r ↦ ?_, ?_⟩
    · rw [CommRingCat.hom_ofHom, iterateFrobeniusOfPrime_apply,
        FiniteField.card_eq_ringChar_pow_frobeniusExponent, ← pow_mul]
    · rw [specGeometricFrobenius_pow_inv_eq_iterateFrobenius hp hK,
        iterateFrobenius_Spec hp _ ringChar_cast_algebraicClosure]
  have hmem (x : geometricFixedPoint f m) : (x.val ≫ f.geometricFiberProj) ≫ f =
      (Scheme.specAlgebraicClosure k).hom ∧
        (x.val ≫ f.geometricFiberProj) ≫ 𝟙 X₀ ≫ f.absoluteFrobenius m =
          x.val ≫ f.geometricFiberProj := by
    have hx : (specGeometricFrobenius k ^ m).asIso.hom ≫ x.val =
        x.val ≫ (f.geometricGaloisFrobenius ^ m).asIso.hom := by
      rw [← endIterate_hom_eq_pow_hom, ← endIterate_hom_eq_pow_hom]
      exact x.property.2
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, Hom.geometricFiber_condition]
      exact (reassoc_of% x.property.1) _
    · rw [Category.id_comp, f.isFrobenius_absoluteFrobenius m (x.val ≫ f.geometricFiberProj) ρ hρ,
        hσ, Iso.inv_comp_eq,
        reassoc_of% hx, Hom.geometricGaloisFrobenius_pow_hom_comp_geometricFiberProj]
  exact Finite.of_injective (fun x ↦ (⟨_, hmem x⟩ : {y : Spec (.of (AlgebraicClosure k)) ⟶ X₀ //
    y ≫ f = (Scheme.specAlgebraicClosure k).hom ∧ y ≫ 𝟙 X₀ ≫ f.absoluteFrobenius m = y}))
    fun x y h ↦
    Subtype.ext (Hom.geometricFiber_hom_ext f (congrArg Subtype.val h) (x.property.1.trans
        y.property.1.symm))

/-- The `m`-th iterate of the scheme Frobenius `Φ_X` is the absolute `q ^ m`-power Frobenius
followed by the `m`-th iterate of the geometric Galois Frobenius `g_X`. -/
lemma iterateHom_geometricFiberFrobenius_eq (m : ℕ) :
    iterateHom f.geometricFiberFrobenius m =
      f.geometricFiber.iterateFrobenius (FiniteField.ringChar_prime (k := k))
          f.isOfCharacteristic_geometricFiber (FiniteField.frobeniusExponent k * m) ≫
        endIterate f.geometricGaloisFrobenius.asIso.hom m := by
  rw [Hom.iterateFrobenius_geometricFiber_mul_eq, endIterate_hom_eq_pow_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ProEtale.iterateHom]

/-- The isomorphism `κ_m : L(Φ_X^m)^* ≅ L(g_X^m)^*` is the composition isomorphism for
`Φ_X^m = F_X ≫ g_X^m` followed by the trivialization `L(F_X)^* ≅ L(𝟙)^* ≅ 𝟭` of the pullback
along the absolute `q ^ m`-power Frobenius `F_X`. -/
lemma leftDerivedUpperStarGeometricFiberFrobeniusIterateIso_hom_app_eq {A : Type (u + 1)}
    [CommRing A] (m : ℕ)
    (K : DerivedCategory (Sheaf f.geometricFiber.smallEtaleTopology (ModuleCat.{u + 1} A))) :
    (leftDerivedUpperStarGeometricFiberFrobeniusIterateIso _ f m).hom.app K ≫
        eqToHom (by rw [endIterate_eq_iterateHom]; rfl) =
      (leftDerivedUpperStarComp _ _ _ _ (iterateHom_geometricFiberFrobenius_eq f m)).hom.app K ≫
        (leftDerivedUpperStarIterateFrobeniusIso _ (FiniteField.ringChar_prime (k := k))
          f.isOfCharacteristic_geometricFiber (FiniteField.frobeniusExponent k * m) ≪≫
            leftDerivedUpperStarId _ _).hom.app
          (L((endIterate f.geometricGaloisFrobenius.asIso.hom m)^*[ModuleCat.{u + 1} A]).obj
            K) := by
  have P := leftDerivedUpperStarComp_hom_app_map_leftDerivedUpperStarIterateHomIso_hom_app
    (ModuleCat.{u + 1} A) (FiniteField.ringChar_prime (k := k)) f.isOfCharacteristic_geometricFiber
    f.isOfCharacteristic_geometricFiber (FiniteField.frobeniusExponent k)
    (iterateFrobenius_geometricFiber_comp_geometricGaloisFrobenius_hom f) m (𝟙 _)
    (Category.id_comp _).symm
    (by rw [Category.id_comp, endIterate_eq_iterateHom])
    (iterateHom_geometricFiberFrobenius_eq f m) K
  rw [leftDerivedUpperStarComp_id_left_inv_app_of_eq] at P
  have hI := leftDerivedUpperStarComp_id_left_hom_app (ModuleCat.{u + 1} A)
    (iterateHom f.geometricFiberFrobenius m) K
  rw [← P]
  have hn := (leftDerivedUpperStarId (ModuleCat.{u + 1} A) f.geometricFiber).hom.naturality
    ((leftDerivedUpperStarGeometricFiberFrobeniusIterateIso _ f m).hom.app K)
  dsimp only [Functor.id_map, Functor.id_obj] at hn
  erw [reassoc_of% hn, reassoc_of% hI]

section Restriction

variable {Λ : Type (u + 1)} [CommRing Λ] {Y₀ : Scheme.{u}}

/-- The restriction `ψ_{|Y}` of a Frobenius correspondence `ψ : LΦ_X^* K ⟶ K` along a morphism
`φ : Y₀ ⟶ X₀` over `k`: a Frobenius correspondence on the pullback `Lφ_k̄^* K` of `K` to the
geometric fibre `Y` of `Y₀`. -/
noncomputable def FrobeniusCorrespondence.restrict (φ : Y₀ ⟶ X₀)
    {K : DerivedCategoryFiniteTor (ModuleCat.{u + 1} Λ) f.geometricFiber}
    (ψ : FrobeniusCorrespondence Λ f K) :
    FrobeniusCorrespondence Λ (φ ≫ f)
      ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap φ rfl)).obj K) :=
  upperStarRestrict _ (Hom.geometricFiberMap_comp_geometricFiberFrobenius φ rfl) ψ

/-- A point of `Y` fixed by `Φ_Y^m` maps to a point of `X` fixed by `Φ_X^m`, along a morphism
`φ : Y₀ ⟶ X₀` over `k`. -/
noncomputable def frobeniusFixedPointMap (φ : Y₀ ⟶ X₀) {m : ℕ} (y : frobeniusFixedPoint (φ ≫ f) m) :
    frobeniusFixedPoint f m :=
  ⟨y.val ≫ Hom.geometricFiberMap φ rfl, by simpa using y.property.1, by
    rw [Category.assoc, ← (CommSq.iterateHom
      ⟨(Hom.geometricFiberMap_comp_geometricFiberFrobenius φ rfl).symm⟩ m).w, reassoc_of%
          y.property.2]⟩

@[simp]
lemma coe_frobeniusFixedPointMap (φ : Y₀ ⟶ X₀) {m : ℕ} (y : frobeniusFixedPoint (φ ≫ f) m) :
    (frobeniusFixedPointMap f φ y).val = y.val ≫ Hom.geometricFiberMap φ rfl :=
  rfl

/-- A `k̄`-point `x̄` of `X` whose image in `X₀` factors through a monomorphism `φ : Y₀ ⟶ X₀`
over `k` comes from a `k̄`-point of `Y`, fixed by `Φ_Y^m` if `x̄` is fixed by `Φ_X^m`. -/
lemma exists_frobeniusFixedPointMap_eq (φ : Y₀ ⟶ X₀) [Mono φ] {m : ℕ}
    (x : frobeniusFixedPoint f m) (w : Spec (.of (AlgebraicClosure k)) ⟶ Y₀)
    (hw : w ≫ φ = x.val ≫ f.geometricFiberProj) :
    ∃ y : frobeniusFixedPoint (φ ≫ f) m, frobeniusFixedPointMap f φ y = x := by
  have H := Hom.isPullback_geometricFiberMap φ (rfl : φ ≫ f = φ ≫ f)
  have : Mono (Hom.geometricFiberMap φ (rfl : φ ≫ f = φ ≫ f)) := H.mono_fst_of_mono
  let y := H.lift x.val w hw.symm
  have hy : y ≫ Hom.geometricFiberMap φ rfl = x.val := H.lift_fst _ _ _
  refine ⟨⟨y, ?_, ?_⟩, Subtype.ext hy⟩
  · rw [← Hom.geometricFiberMap_comp_geometricFiberToAlgebraicClosure φ rfl, reassoc_of% hy]
    exact x.property.1
  · rw [← cancel_mono (Hom.geometricFiberMap φ rfl), Category.assoc,
      (CommSq.iterateHom
        ⟨(Hom.geometricFiberMap_comp_geometricFiberFrobenius φ rfl).symm⟩ m).w, reassoc_of% hy, hy]
    exact x.property.2

/-- For an open immersion `j : U₀ ⟶ X₀` and a closed immersion `i : Z₀ ⟶ X₀` with complementary
images, the points of `X` fixed by `Φ_X^m` are those of `U` fixed by `Φ_U^m` and those of `Z`
fixed by `Φ_Z^m`. -/
lemma bijective_sumElim_frobeniusFixedPointMap {U₀ Z₀ : Scheme.{u}} (j : U₀ ⟶ X₀) (i : Z₀ ⟶ X₀)
    [IsOpenImmersion j] [IsClosedImmersion i]
    (hji : IsCompl (Set.range j.base) (Set.range i.base)) (m : ℕ) :
    Function.Bijective (Sum.elim (frobeniusFixedPointMap f j (m := m))
      (frobeniusFixedPointMap f i (m := m))) := by
  have : Mono (Hom.geometricFiberMap j (rfl : j ≫ f = j ≫ f)) :=
    (Hom.isPullback_geometricFiberMap j rfl).mono_fst_of_mono
  have : Mono (Hom.geometricFiberMap i (rfl : i ≫ f = i ≫ f)) :=
    (Hom.isPullback_geometricFiberMap i rfl).mono_fst_of_mono
  have hpt (a b : Spec (.of (AlgebraicClosure k))) : a = b :=
    Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure k)) a b
  obtain ⟨pt⟩ : Nonempty (Spec (.of (AlgebraicClosure k))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (AlgebraicClosure k)))
  have hdisj (y : Spec (.of (AlgebraicClosure k)) ⟶ (j ≫ f).geometricFiber)
      (z : Spec (.of (AlgebraicClosure k)) ⟶ (i ≫ f).geometricFiber)
      (h : y ≫ Hom.geometricFiberMap j rfl = z ≫ Hom.geometricFiberMap i rfl) : False := by
    have h' := congrArg (fun t ↦ (t ≫ f.geometricFiberProj).base pt) h
    simp only [Category.assoc, Hom.geometricFiberMap_comp_geometricFiberProj] at h'
    refine Set.disjoint_left.1 hji.disjoint
      (⟨(y ≫ (j ≫ f).geometricFiberProj).base pt, rfl⟩ : _ ∈ Set.range j.base)
      ⟨(z ≫ (i ≫ f).geometricFiberProj).base pt, ?_⟩
    simpa [Scheme.Hom.comp_base] using h'.symm
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro (y | y) (y' | y') h
    · exact congrArg Sum.inl (Subtype.ext ((cancel_mono _).1 (congrArg Subtype.val h)))
    · exact (hdisj _ _ (congrArg Subtype.val h)).elim
    · exact (hdisj _ _ (congrArg Subtype.val h).symm).elim
    · exact congrArg Sum.inr (Subtype.ext ((cancel_mono _).1 (congrArg Subtype.val h)))
  · have hx : (x.val ≫ f.geometricFiberProj).base pt ∈ Set.range j.base ∪ Set.range i.base := by
      have h : Set.range j.base ∪ Set.range i.base = Set.univ := hji.sup_eq_top
      rw [h]
      trivial
    have hrange (t : Set X₀) (ht : (x.val ≫ f.geometricFiberProj).base pt ∈ t) :
        Set.range (x.val ≫ f.geometricFiberProj).base ⊆ t := by
      rintro _ ⟨a, rfl⟩
      rwa [hpt a pt]
    rcases hx with hx | hx
    · obtain ⟨y, hy⟩ := exists_frobeniusFixedPointMap_eq f j x
        (IsOpenImmersion.lift j _ (hrange _ hx)) (IsOpenImmersion.lift_fac _ _ _)
      exact ⟨Sum.inl y, hy⟩
    · obtain ⟨y, hy⟩ := exists_frobeniusFixedPointMap_eq f i x
        (IsClosedImmersion.lift i _ (ker_le_ker_of_isReduced i _ (hrange _ hx)))
        (IsClosedImmersion.lift_fac _ _ _)
      exact ⟨Sum.inr y, hy⟩

attribute [local instance] DerivedCategory.braidedCategory'

/-- The trace of the stalk of the restriction `ψ_{|Y}` at a point `ȳ` of `Y` fixed by `Φ_Y^m` is
the trace of the stalk of `ψ` at its image in `X`. -/
lemma trace_frobeniusStalkMap_restrict (φ : Y₀ ⟶ X₀)
    {K : DerivedCategoryFiniteTor (ModuleCat.{u + 1} Λ) f.geometricFiber}
    (ψ : FrobeniusCorrespondence Λ f K) {m : ℕ} (y : frobeniusFixedPoint (φ ≫ f) m)
    [HasRightDual ((geometricStalk Λ y.val).obj ((DerivedCategoryFiniteTor.ι _ _).obj
      ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap φ rfl)).obj K)))]
    [HasRightDual ((geometricStalk Λ (frobeniusFixedPointMap f φ y).val).obj
      ((DerivedCategoryFiniteTor.ι _ _).obj K))] :
    trace (X := (geometricStalk Λ y.val).obj ((DerivedCategoryFiniteTor.ι _ _).obj
        ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap φ rfl)).obj K)))
        (frobeniusStalkMap y.property.2 (weilDatumIterate (ψ.restrict f φ) m)) =
      trace (X := (geometricStalk Λ (frobeniusFixedPointMap f φ y).val).obj
        ((DerivedCategoryFiniteTor.ι _ _).obj K))
        (frobeniusStalkMap (frobeniusFixedPointMap f φ y).property.2 (weilDatumIterate ψ m)) := by
  rw [FrobeniusCorrespondence.restrict]
  rw [weilDatumIterate_upperStarRestrict,
    frobeniusStalkMap_upperStarRestrict _ _ _ y.property.2 (frobeniusFixedPointMap f φ
        y).property.2]
  exact trace_conj (X := (geometricStalk Λ y.val).obj ((DerivedCategoryFiniteTor.ι _ _).obj
      ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap φ rfl)).obj K)))
    (Y := (geometricStalk Λ (frobeniusFixedPointMap f φ y).val).obj
      ((DerivedCategoryFiniteTor.ι _ _).obj K))
    ((rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) _).mapIso
      ((leftDerivedUpperStarComp _ y.val (Hom.geometricFiberMap φ rfl)).app _)).symm _

end Restriction

section Push

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

variable {Ω : Type u} [Field Ω] {X Y : Over (Spec (.of Ω))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (ΦX : X ⟶ X) (ΦY : Y ⟶ Y) [IsFinite ΦX.left] [IsUniversalHomeomorphism ΦX.left]
  [IsFinite ΦY.left] [IsUniversalHomeomorphism ΦY.left] {f : X ⟶ Y} (hf : ΦX ≫ f = f ≫ ΦY)

attribute [local instance] HasCompactification.of_over

/-- **Pushforwards of compatible correspondences are compatible**: if `u : K ⟶ K'` intertwines
correspondences `ψ` on `K` and `ψ'` on `K'`, then `Rf_! u` intertwines the iterates of their
pushforwards `ψ'_m = Rf_! ψ_m ∘ θ_{f,m}`, for `m ≥ 1`. -/
lemma leftDerivedUpperStar_map_comp_weilDatumIterate_lowerShriekFrobeniusCorrespondence
    {K K' : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K}
    {ψ' : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K' ⟶ K'} {u : K ⟶ K'}
    (hu : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).map u ≫ ψ' = ψ ≫ u) {m : ℕ} (hm : 1 ≤ m) :
    L((iterateHom ΦY.left m)^*[ModuleCat.{u + 1} Λ]).map
        ((R(f.left)_![ModuleCat.{u + 1} Λ]).map u) ≫
        weilDatumIterate (lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ') m =
      weilDatumIterate (lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ) m ≫
        (R(f.left)_![ModuleCat.{u + 1} Λ]).map u := by
  rw [weilDatumIterate_lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ' hm,
    weilDatumIterate_lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ hm]
  have hn := (lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf m).hom.naturality u
  dsimp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    leftDerivedUpperStar_map_comp_weilDatumIterate hu m]

end Push

section Devissage

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

attribute [local instance] DerivedCategory.braidedCategory'

/-- The trace formula for Frobenius correspondences with finite coefficients `Λ` holds for `X₀`:
for every `K ∈ Dᵇctf(X, Λ)` on the geometric fibre `X`, every Frobenius correspondence
`ψ : LΦ_X^* K ⟶ K` and every `m ≥ 1`,
`tr_Λ(T_{c_m}(ψ_m) ∣ RΓ_c(X, K)) = ∑_{x̄ = Φ_X^m(x̄)} tr_Λ(ψ_{m,x̄} ∣ K_x̄)`, for all choices of
duals. -/
def FrobeniusTraceFormulaHolds [LocallyOfFiniteType f] [QuasiCompact f] : Prop :=
  ∀ (_ : HasCompactification f.geometricFiberToAlgebraicClosure)
    (K : DerivedCategoryFiniteTor (ModuleCat.{u + 1} Λ) f.geometricFiber)
    (ψ : FrobeniusCorrespondence Λ f K) {m : ℕ} (_ : m ≠ 0)
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure).obj ((DerivedCategoryFiniteTor.ι _ _).obj K))]
    [∀ x : frobeniusFixedPoint f m,
      HasRightDual ((geometricStalk Λ x.val).obj ((DerivedCategoryFiniteTor.ι _ _).obj K))],
    trace (frobeniusCompactOperator Λ f.geometricFiberFrobenius
        f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure ψ m) =
      ∑ᶠ x : frobeniusFixedPoint f m,
        trace (X := (geometricStalk Λ x.val).obj ((DerivedCategoryFiniteTor.ι _ _).obj K))
          (frobeniusStalkMap x.property.2 (weilDatumIterate ψ m))

variable [HasInvertibleExponent Λ (Spec (.of (AlgebraicClosure k)))]

/-- The rational points of the geometric fibre `X`, as a scheme over `k̄`, fixed by `Φ_X^m` are the
`k̄`-points of `X` fixed by `Φ_X^m`. -/
noncomputable def rationalPointFixedPointEquiv (m : ℕ) :
    {x : RationalPoint (Over.mk f.geometricFiberToAlgebraicClosure) //
      x ≫ Over.homMk (iterateHom f.geometricFiberFrobenius m)
        (ProEtale.iterateHom_comp_of_comp_eq
          f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure m) = x} ≃
      frobeniusFixedPoint f m where
  toFun x := ⟨x.val.left, rationalPoint_left_comp_hom x.val, congrArg CommaMorphism.left x.property⟩
  invFun x := ⟨Over.homMk x.val x.property.1, Over.OverMorphism.ext x.property.2⟩
  left_inv _ := Subtype.ext (Over.OverMorphism.ext rfl)
  right_inv _ := rfl

/-- The scheme Frobenius `Φ_X` of the geometric fibre `X = X₀ ×_k k̄` is the model Frobenius of
the model `X₀` of `X` over `k`. -/
lemma isModelFrobenius_geometricFiberFrobenius :
    IsModelFrobenius (Over.homMk f.geometricFiberFrobenius
        f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure :
          Over.mk f.geometricFiberToAlgebraicClosure ⟶ Over.mk f.geometricFiberToAlgebraicClosure)
      f f.geometricFiberProj where
  isPullback := IsPullback.of_hasPullback f (Scheme.specAlgebraicClosure k).hom
  exists_isFrobenius := ⟨f.modelFrobenius, f.isFrobenius_modelFrobenius,
    f.geometricFiberFrobenius_comp_geometricFiberProj⟩

/-- The scheme Frobenius `Φ_X` of the geometric fibre is a universal homeomorphism. -/
instance [LocallyOfFiniteType f] : IsUniversalHomeomorphism f.geometricFiberFrobenius := by
  have := (isModelFrobenius_geometricFiberFrobenius f).isUniversalHomeomorphism 1
  rwa [ProEtale.CondensedRing.frobeniusIterate_one] at this

instance [LocallyOfFiniteType f] :
    IsUniversalHomeomorphism f.geometricFiberFrobeniusOverField.left :=
  inferInstanceAs (IsUniversalHomeomorphism f.geometricFiberFrobenius)

/-- **The trace formula for Frobenius correspondences on an affine scheme**: the trace formula
with finite coefficients holds for an affine scheme `X₀` of finite type over `k`. It is the trace
formula in degree one for the model Frobenius `Φ_X^m` of the model `X₀ ×_k 𝔽_{q^m}` of `X`
(`AlgebraicGeometry.Etale.traceFormulaHolds_of_isAffine`). -/
theorem frobeniusTraceFormulaHolds_of_isAffine [IsAffine X₀] [LocallyOfFiniteType f]
    [QuasiCompact f] : FrobeniusTraceFormulaHolds f Λ := by
  intro _ K ψ m hm hΓ hx
  let X : Over (Spec (.of (AlgebraicClosure k))) := Over.mk f.geometricFiberToAlgebraicClosure
  let Φ : X ⟶ X := Over.homMk f.geometricFiberFrobenius
    f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure
  have hΦ : IsModelFrobenius Φ f f.geometricFiberProj := isModelFrobenius_geometricFiberFrobenius f
  obtain ⟨k₁, _, _, _, _, _, hcard⟩ := exists_finiteField_natCard_eq_pow k (AlgebraicClosure k) hm
  have hΦm := hΦ.fieldChange (k₁ := k₁) hcard
  have : IsSeparated f := inferInstance
  have : LocallyOfFiniteType X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd _ _))
  have : QuasiCompact X.hom := inferInstanceAs (QuasiCompact (Limits.pullback.snd _ _))
  have : IsSeparated X.hom := inferInstanceAs (IsSeparated (Limits.pullback.snd _ _))
  have : IsAffine (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k k₁)))) := by
    infer_instance
  have : IsFinite (frobeniusIterate Φ m).left := hΦ.isFinite m
  let Φm : X ⟶ X := Over.homMk (iterateHom f.geometricFiberFrobenius m)
    (ProEtale.iterateHom_comp_of_comp_eq
      f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure m)
  have : IsProper Φm.left := inferInstanceAs (IsProper (iterateHom f.geometricFiberFrobenius m))
  have hm' : frobeniusIterate Φ m = Φm := by
    ext1
    exact frobeniusIterate_left Φ m
  have H := (traceFormulaHolds_congr hm').1 (traceFormulaHolds_of_isAffine Λ hΦm)
  let hx' (x : {x : RationalPoint X // x ≫ Φm = x}) :
      HasRightDual ((geometricStalk Λ x.val.left).obj K.obj) :=
    hx ⟨x.val.left, rationalPoint_left_comp_hom x.val, congrArg CommaMorphism.left x.property⟩
  refine (@H K.obj K.property (weilDatumIterate ψ m) hΓ hx').trans ?_
  rw [← finsum_comp_equiv (rationalPointFixedPointEquiv f m)]

set_option backward.isDefEq.respectTransparency true in
set_option maxSynthPendingDepth 1 in
/-- **Additivity of the trace along the localization triangle on `X`**: for a quasi-compact open
immersion `j : U₀ ⟶ X₀` and a closed immersion `i : Z₀ ⟶ X₀` with complementary images,
`K ∈ Dᵇctf(X, Λ)`, a Frobenius correspondence `ψ` on `K` and `m ≥ 1`,
```
tr_Λ(T_{c_m}(ψ_m) ∣ RΓ_c(X, K)) = tr_Λ(T_{c_m}(ψ'_{U,m}) ∣ RΓ_c(X, Rj_! K_{|U}))
  + tr_Λ(T_{c_m}(ψ'_{Z,m}) ∣ RΓ_c(X, Ri_! K_{|Z}))
```
for the pushforwards `ψ'_U`, `ψ'_Z` (`AlgebraicGeometry.Etale.lowerShriekFrobeniusCorrespondence`)
of the restrictions of `ψ` to `U` and `Z`, for all choices of duals. -/
theorem trace_frobeniusCompactOperator_eq_add_lowerShriek [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f] {U₀ Z₀ : Scheme.{u}} (j : U₀ ⟶ X₀)
    (i : Z₀ ⟶ X₀) [IsOpenImmersion j] [QuasiCompact j] [IsClosedImmersion i]
    (hji : IsCompl (Set.range j.base) (Set.range i.base))
    [HasCompactification f.geometricFiberToAlgebraicClosure]
    (K : DerivedCategoryFiniteTor (ModuleCat.{u + 1} Λ) f.geometricFiber)
    (ψ : FrobeniusCorrespondence Λ f K) {m : ℕ} (hm : m ≠ 0)
    [dK : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure).obj ((DerivedCategoryFiniteTor.ι _ _).obj K))]
    [dU : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure).obj
        ((R((f.geometricFiberMapOverField j).left)_![ModuleCat.{u + 1} Λ]).obj
          ((DerivedCategoryFiniteTor.ι _ (j ≫ f).geometricFiber).obj
            ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap j rfl)).obj
              K))))]
    [dZ : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure).obj
        ((R((f.geometricFiberMapOverField i).left)_![ModuleCat.{u + 1} Λ]).obj
          ((DerivedCategoryFiniteTor.ι _ (i ≫ f).geometricFiber).obj
            ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap i rfl)).obj
              K))))] :
    trace (frobeniusCompactOperator Λ f.geometricFiberFrobenius
        f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure ψ m) =
      trace (frobeniusCompactOperator Λ f.geometricFiberFrobenius
          f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure
          (lowerShriekFrobeniusCorrespondence Λ (j ≫ f).geometricFiberFrobeniusOverField
            f.geometricFiberFrobeniusOverField
            (f.geometricFiberFrobeniusOverField_comp_map j) (ψ.restrict f j)) m) +
        trace (frobeniusCompactOperator Λ f.geometricFiberFrobenius
          f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure
          (lowerShriekFrobeniusCorrespondence Λ (i ≫ f).geometricFiberFrobeniusOverField
            f.geometricFiberFrobeniusOverField
            (f.geometricFiberFrobeniusOverField_comp_map i) (ψ.restrict f i)) m) := by
  -- a compactification `X₀ ⟶ Y₀ ⟶ Spec k` of `X₀`
  obtain ⟨Y₀, ι₀, g₀, rfl, _, _, _⟩ : ∃ (Y₀ : Scheme.{u}) (ι₀ : X₀ ⟶ Y₀)
      (g₀ : Y₀ ⟶ Spec (.of k)), ι₀ ≫ g₀ = f ∧ IsOpenImmersion ι₀ ∧ QuasiCompact ι₀ ∧
        IsProper g₀ := by
    let c := HasCompactification.compactification f
    have := c.isOpenImmersion
    have := c.isProper
    exact ⟨c.Z, c.i, c.g, c.comm.symm, inferInstance, c.quasiCompact_openImmersion inferInstance,
      inferInstance⟩
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have : HasInvertibleExponent Λ g₀.geometricFiber := .of_hom g₀.geometricFiberToAlgebraicClosure
  have : HasInvertibleExponent Λ (ι₀ ≫ g₀).geometricFiber :=
    .of_hom (ι₀ ≫ g₀).geometricFiberToAlgebraicClosure
  have : IsProper g₀.geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) ‹IsProper g₀›
  -- the geometric fibres and their Frobenii
  let ΦX := (ι₀ ≫ g₀).geometricFiberFrobeniusOverField
  let ΦXb := g₀.geometricFiberFrobeniusOverField
  let ι := g₀.geometricFiberMapOverField ι₀
  have hι : ΦX ≫ ι = ι ≫ ΦXb := g₀.geometricFiberFrobeniusOverField_comp_map ι₀
  have : IsOpenImmersion ι.left := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (Hom.isPullback_geometricFiberMap ι₀ rfl).flip inferInstance
  have : QuasiCompact ι.left := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (Hom.isPullback_geometricFiberMap ι₀ rfl).flip inferInstance
  let jX := (ι₀ ≫ g₀).geometricFiberMapOverField j
  let iX := (ι₀ ≫ g₀).geometricFiberMapOverField i
  have : IsOpenImmersion jX.left := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (Hom.isPullback_geometricFiberMap j rfl).flip inferInstance
  have : QuasiCompact jX.left := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (Hom.isPullback_geometricFiberMap j rfl).flip inferInstance
  have : IsClosedImmersion iX.left := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (Hom.isPullback_geometricFiberMap i rfl).flip inferInstance
  have hj := (ι₀ ≫ g₀).geometricFiberFrobeniusOverField_comp_map j
  have hi := (ι₀ ≫ g₀).geometricFiberFrobeniusOverField_comp_map i
  -- the localization triangle on `X`
  have hrange {W : Scheme.{u}} (φ : W ⟶ X₀) :
      Set.range (Hom.geometricFiberMap (f := φ ≫ ι₀ ≫ g₀) φ rfl).base =
      (ι₀ ≫ g₀).geometricFiberProj.base ⁻¹' Set.range φ.base := by
    have H := Hom.isPullback_geometricFiberMap φ (rfl : φ ≫ ι₀ ≫ g₀ = φ ≫ ι₀ ≫ g₀)
    rw [← H.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      show Set.range H.isoPullback.hom.base = Set.univ from
        Set.range_eq_univ.mpr H.isoPullback.hom.homeomorph.surjective, Set.image_univ,
      Scheme.Pullback.range_fst]
  have hij : Set.range iX.left.base = (Set.range jX.left.base)ᶜ := by
    change Set.range (Hom.geometricFiberMap i rfl).base =
      (Set.range (Hom.geometricFiberMap j rfl).base)ᶜ
    rw [hrange i, hrange j, ← Set.preimage_compl, hji.compl_eq.symm]
  let K' := (DerivedCategoryFiniteTor.ι _ _).obj K
  obtain ⟨w, hT⟩ := exists_distTriang_lowerShriekOpenCounit_lowerShriekClosedUnit Λ jX.left
    iX.left hij K'
  have h₁ := lowerShriekOpenCounit_comp_eq (Λ := Λ) (hj := hj) (ψ := ψ)
  have h₂ := lowerShriekClosedUnit_comp_eq (Λ := Λ) (hi := hi) (ψ := ψ)
  -- the pushforward of the triangle to the compactification `X̄` of `X`
  let T := Pretriangulated.Triangle.mk (lowerShriekOpenCounit Λ jX.left K')
    (lowerShriekClosedUnit Λ iX.left K') w
  let F := R(ι.left)_![ModuleCat.{u + 1} Λ]
  let ΦU := (j ≫ ι₀ ≫ g₀).geometricFiberFrobeniusOverField
  let ψU := lowerShriekFrobeniusCorrespondence Λ ΦU ΦX hj (ψ.restrict (ι₀ ≫ g₀) j)
  let ψZ := lowerShriekFrobeniusCorrespondence Λ (i ≫ ι₀ ≫ g₀).geometricFiberFrobeniusOverField
    ΦX hi (ψ.restrict (ι₀ ≫ g₀) i)
  have c₁ := leftDerivedUpperStar_map_comp_weilDatumIterate_lowerShriekFrobeniusCorrespondence Λ
    ΦX ΦXb hι (u := T.mor₁) (ψ := ψU) (ψ' := ψ) h₁ hm1
  have c₂ := leftDerivedUpperStar_map_comp_weilDatumIterate_lowerShriekFrobeniusCorrespondence Λ
    ΦX ΦXb hι (u := T.mor₂) (ψ := ψ) (ψ' := ψZ) h₂.symm hm1
  -- semi-orthogonality on `X̄`
  let h := iterateHom ΦXb.left m
  have hvan : ∀ y : (F.obj T.obj₁)⟦(1 : ℤ)⟧ ⟶
      ((h)_*[ModuleCat.{u + 1} Λ]).rightDerivedFunctor.obj (F.obj T.obj₃), y = 0 := by
    intro y
    let adj := derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h
    obtain ⟨y', rfl⟩ := (adj.homEquiv _ _).surjective y
    let θι := lowerShriekFrobeniusComparisonIterate Λ ΦX ΦXb hι m
    let θj := lowerShriekFrobeniusComparisonIterate Λ ΦU ΦX hj m
    obtain ⟨e⟩ : Nonempty (L((h)^*[ModuleCat.{u + 1} Λ]).obj ((F.obj T.obj₁)⟦(1 : ℤ)⟧) ≅
        (F.obj ((R(jX.left)_![ModuleCat.{u + 1} Λ]).obj
          (L((iterateHom ΦU.left m)^*[ModuleCat.{u + 1} Λ]).obj
            (L((jX.left)^*[ModuleCat.{u + 1} Λ]).obj K'))))⟦(1 : ℤ)⟧) :=
      ⟨((L((h)^*[ModuleCat.{u + 1} Λ])).commShiftIso (1 : ℤ)).app (F.obj T.obj₁) ≪≫
        (shiftFunctor _ (1 : ℤ)).mapIso (θι.app T.obj₁ ≪≫
          F.mapIso (θj.app (L((jX.left)^*[ModuleCat.{u + 1} Λ]).obj K')))⟩
    have hz : e.inv ≫ y' = 0 := eq_zero_of_hom_shift_rightDerivedLowerShriek Λ ι.left jX.left
      iX.left (by rw [hij]; exact disjoint_compl_left) _ _ 1 _
    have hy : y' = 0 := (e.hom_inv_id_assoc y').symm.trans (by rw [hz, Limits.comp_zero])
    rw [hy, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  -- perfectness of the compactly supported cohomology
  have hKU := ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap j rfl)).obj
    K).property
  have hKZ := ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap i rfl)).obj
    K).property
  have hp₁ := isPerfect_compactlySupportedGlobalSections Λ g₀.geometricFiberToAlgebraicClosure _
    (constructibleFiniteTor_rightDerivedLowerShriek Λ g₀.geometricFiberToAlgebraicClosure ι.left
      (constructibleFiniteTor_rightDerivedLowerShriek Λ (ι₀ ≫ g₀).geometricFiberToAlgebraicClosure
        jX.left hKU))
  have hp₂ := isPerfect_compactlySupportedGlobalSections Λ g₀.geometricFiberToAlgebraicClosure _
    (constructibleFiniteTor_rightDerivedLowerShriek Λ g₀.geometricFiberToAlgebraicClosure ι.left
      K.property)
  have hp₃ := isPerfect_compactlySupportedGlobalSections Λ g₀.geometricFiberToAlgebraicClosure _
    (constructibleFiniteTor_rightDerivedLowerShriek Λ g₀.geometricFiberToAlgebraicClosure ι.left
      (constructibleFiniteTor_rightDerivedLowerShriek Λ (ι₀ ≫ g₀).geometricFiberToAlgebraicClosure
        iX.left hKZ))
  let d₁ : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      g₀.geometricFiberToAlgebraicClosure).obj (F.obj ((R(jX.left)_![ModuleCat.{u + 1} Λ]).obj
        ((DerivedCategoryFiniteTor.ι _ (j ≫ ι₀ ≫ g₀).geometricFiber).obj
          ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap j rfl)).obj
            K))))) := hp₁.isDualizable.some
  let d₂ := hp₂.isDualizable.some
  let d₃ := hp₃.isDualizable.some
  -- the operators on `X̄` are those on `X`
  have t₁ := fun (a : HasRightDual _) (b : HasRightDual _) ↦ @trace_eq_of_iso _ _ _ _ _ _ a b
    ((compactlySupportedGlobalSectionsCompIso Λ ι).app _) _ _
    (frobeniusCompactOperator_lowerShriekFrobeniusCorrespondence Λ ΦX ΦXb hι ψU m)
  replace t₁ := t₁ d₁ dU
  have t₂ := fun (a : HasRightDual _) (b : HasRightDual _) ↦ @trace_eq_of_iso _ _ _ _ _ _ a b
    ((compactlySupportedGlobalSectionsCompIso Λ ι).app _) _ _
    (frobeniusCompactOperator_lowerShriekFrobeniusCorrespondence Λ ΦX ΦXb hι ψ m)
  replace t₂ := t₂ d₂ dK
  have t₃ := fun (a : HasRightDual _) (b : HasRightDual _) ↦ @trace_eq_of_iso _ _ _ _ _ _ a b
    ((compactlySupportedGlobalSectionsCompIso Λ ι).app _) _ _
    (frobeniusCompactOperator_lowerShriekFrobeniusCorrespondence Λ ΦX ΦXb hι ψZ m)
  replace t₃ := t₃ d₃ dZ
  have hA := @trace_correspondenceOperator_eq_add_of_distTriang Λ _ _ _ _
    g₀.geometricFiberToAlgebraicClosure _ _ _ h _
    (ProEtale.iterateHom_comp_of_comp_eq (Over.w ΦXb) m) (F.mapTriangle.obj T)
    (F.map_distinguished _ hT) _ _ _ c₁ c₂ hvan hp₁ hp₃ d₁ d₂ d₃
  exact t₂.symm.trans (hA.trans (congrArg₂ (· + ·) t₁ t₃))

/-- **Additivity of the trace on compactly supported cohomology for an open subscheme and its
closed complement**: for a quasi-compact open immersion `j : U₀ ⟶ X₀` and a closed immersion
`i : Z₀ ⟶ X₀` with complementary images, `K ∈ Dᵇctf(X, Λ)`, a Frobenius correspondence `ψ` on `K`
and `m ≥ 1`,
```
tr_Λ(T_{c_m}(ψ_m) ∣ RΓ_c(X, K)) = tr_Λ(T_{c_m} ∣ RΓ_c(U, K_{|U})) + tr_Λ(T_{c_m} ∣ RΓ_c(Z, K_{|Z}))
```
for the restrictions of `ψ` to `U` and `Z`, for all choices of duals. -/
theorem trace_frobeniusCompactOperator_eq_add [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated f] {U₀ Z₀ : Scheme.{u}} (j : U₀ ⟶ X₀) (i : Z₀ ⟶ X₀) [IsOpenImmersion j]
    [QuasiCompact j] [IsClosedImmersion i] (hji : IsCompl (Set.range j.base) (Set.range i.base))
    [HasCompactification f.geometricFiberToAlgebraicClosure]
    [HasCompactification (j ≫ f).geometricFiberToAlgebraicClosure]
    [HasCompactification (i ≫ f).geometricFiberToAlgebraicClosure]
    (K : DerivedCategoryFiniteTor (ModuleCat.{u + 1} Λ) f.geometricFiber)
    (ψ : FrobeniusCorrespondence Λ f K) {m : ℕ} (hm : m ≠ 0)
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure).obj ((DerivedCategoryFiniteTor.ι _ _).obj K))]
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      (j ≫ f).geometricFiberToAlgebraicClosure).obj ((DerivedCategoryFiniteTor.ι _ _).obj
        ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap j rfl)).obj K)))]
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      (i ≫ f).geometricFiberToAlgebraicClosure).obj ((DerivedCategoryFiniteTor.ι _ _).obj
        ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap i rfl)).obj K)))] :
    trace (frobeniusCompactOperator Λ f.geometricFiberFrobenius
        f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure ψ m) =
      trace (frobeniusCompactOperator Λ (j ≫ f).geometricFiberFrobenius
          (j ≫ f).geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure
          (ψ.restrict f j) m) +
        trace (frobeniusCompactOperator Λ (i ≫ f).geometricFiberFrobenius
          (i ≫ f).geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure
          (ψ.restrict f i) m) := by
  have : HasInvertibleExponent Λ f.geometricFiber := .of_hom f.geometricFiberToAlgebraicClosure
  let dU : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure).obj
        ((R((f.geometricFiberMapOverField j).left)_![ModuleCat.{u + 1} Λ]).obj
          ((DerivedCategoryFiniteTor.ι _ (j ≫ f).geometricFiber).obj
            ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap j rfl)).obj
              K)))) :=
    (isPerfect_compactlySupportedGlobalSections Λ f.geometricFiberToAlgebraicClosure _
      (constructibleFiniteTor_rightDerivedLowerShriek Λ f.geometricFiberToAlgebraicClosure
        (f.geometricFiberMapOverField j).left
        ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap j rfl)).obj
          K).property)).isDualizable.some
  let dZ : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure).obj
        ((R((f.geometricFiberMapOverField i).left)_![ModuleCat.{u + 1} Λ]).obj
          ((DerivedCategoryFiniteTor.ι _ (i ≫ f).geometricFiber).obj
            ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap i rfl)).obj
              K)))) :=
    (isPerfect_compactlySupportedGlobalSections Λ f.geometricFiberToAlgebraicClosure _
      (constructibleFiniteTor_rightDerivedLowerShriek Λ f.geometricFiberToAlgebraicClosure
        (f.geometricFiberMapOverField i).left
        ((DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap i rfl)).obj
          K).property)).isDualizable.some
  have hU := frobeniusCompactOperator_lowerShriekFrobeniusCorrespondence Λ _ _
    (f.geometricFiberFrobeniusOverField_comp_map j) (ψ.restrict f j) m
  have eU := @trace_eq_of_iso _ _ _ _ _ _ dU ‹_› (asIso _) _ _ hU
  have hZ := frobeniusCompactOperator_lowerShriekFrobeniusCorrespondence Λ _ _
    (f.geometricFiberFrobeniusOverField_comp_map i) (ψ.restrict f i) m
  have eZ := @trace_eq_of_iso _ _ _ _ _ _ dZ ‹_› (asIso _) _ _ hZ
  exact (trace_frobeniusCompactOperator_eq_add_lowerShriek f Λ j i hji K ψ hm).trans
    (congrArg₂ (· + ·) eU eZ)

/-- **Additivity of the trace formula for an open subscheme and its closed complement**: if
`j : U₀ ⟶ X₀` is a quasi-compact open immersion and `i : Z₀ ⟶ X₀` a closed immersion with
complementary images, and the trace formula for Frobenius correspondences with finite
coefficients holds for `U₀` and `Z₀`, then it holds for `X₀`. -/
theorem FrobeniusTraceFormulaHolds.of_isCompl [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated f] {U₀ Z₀ : Scheme.{u}} (j : U₀ ⟶ X₀) (i : Z₀ ⟶ X₀) [IsOpenImmersion j]
    [QuasiCompact j] [IsClosedImmersion i] (hji : IsCompl (Set.range j.base) (Set.range i.base))
    (hU : FrobeniusTraceFormulaHolds (j ≫ f) Λ) (hZ : FrobeniusTraceFormulaHolds (i ≫ f) Λ) :
    FrobeniusTraceFormulaHolds f Λ := by
  intro _ K ψ m hm _ _
  have : IsSeparated (j ≫ f).geometricFiberToAlgebraicClosure :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd _ _))
  have : IsSeparated (i ≫ f).geometricFiberToAlgebraicClosure :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd _ _))
  let KU := (DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap j rfl)).obj K
  let KZ := (DerivedCategoryFiniteTor.leftDerivedUpperStar _ (Hom.geometricFiberMap i rfl)).obj K
  have dual {P : DerivedCategory (ModuleCat.{u + 1} Λ)} (hP : P.IsPerfect) : HasRightDual P :=
    hP.isDualizable.some
  let : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      (j ≫ f).geometricFiberToAlgebraicClosure).obj ((DerivedCategoryFiniteTor.ι _ _).obj KU)) :=
    dual (isPerfect_compactlySupportedGlobalSections Λ _ _ KU.property)
  let : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      (i ≫ f).geometricFiberToAlgebraicClosure).obj ((DerivedCategoryFiniteTor.ι _ _).obj KZ)) :=
    dual (isPerfect_compactlySupportedGlobalSections Λ _ _ KZ.property)
  let (y : frobeniusFixedPoint (j ≫ f) m) :
      HasRightDual ((geometricStalk Λ y.val).obj ((DerivedCategoryFiniteTor.ι _ _).obj KU)) :=
    dual (isPerfect_geometricStalk Λ y.val _ KU.property)
  let (z : frobeniusFixedPoint (i ≫ f) m) :
      HasRightDual ((geometricStalk Λ z.val).obj ((DerivedCategoryFiniteTor.ι _ _).obj KZ)) :=
    dual (isPerfect_geometricStalk Λ z.val _ KZ.property)
  rw [trace_frobeniusCompactOperator_eq_add f Λ j i hji K ψ hm,
    hU inferInstance KU (ψ.restrict f j) hm, hZ inferInstance KZ (ψ.restrict f i) hm]
  have : Finite (frobeniusFixedPoint f m) :=
    have := finite_geometricFixedPoint f hm
    .of_equiv _ (geometricFixedPointEquiv f m)
  have : Finite (frobeniusFixedPoint (j ≫ f) m) :=
    .of_injective _ fun y y' h ↦ Sum.inl_injective
      ((bijective_sumElim_frobeniusFixedPointMap f j i hji m).1 (a₁ := .inl y) (a₂ := .inl y') h)
  have : Finite (frobeniusFixedPoint (i ≫ f) m) :=
    .of_injective _ fun z z' h ↦ Sum.inr_injective
      ((bijective_sumElim_frobeniusFixedPointMap f j i hji m).1 (a₁ := .inr z) (a₂ := .inr z') h)
  have := Fintype.ofFinite (frobeniusFixedPoint f m)
  have := Fintype.ofFinite (frobeniusFixedPoint (j ≫ f) m)
  have := Fintype.ofFinite (frobeniusFixedPoint (i ≫ f) m)
  rw [← finsum_comp_equiv (Equiv.ofBijective _ (bijective_sumElim_frobeniusFixedPointMap f j i
    hji m)), finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun y _ ↦ trace_frobeniusStalkMap_restrict f j ψ y
  · exact Finset.sum_congr rfl fun z _ ↦ trace_frobeniusStalkMap_restrict f i ψ z

/-- The trace formula for Frobenius correspondences with finite coefficients holds for a
separated scheme of finite type over `k` covered by at most `n` affine opens. -/
theorem frobeniusTraceFormulaHolds_of_card_le (n : ℕ) :
    ∀ {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
      [IsSeparated f] {s : Finset X₀.Opens}, s.card ≤ n → (∀ U ∈ s, IsAffineOpen U) →
        ⨆ U ∈ s, U = ⊤ → FrobeniusTraceFormulaHolds f Λ := by
  classical
  induction n with
  | zero =>
    intro X₀ f _ _ _ s hs _ hcov
    have : IsAffine X₀ := by
      have h : (⊤ : X₀.Opens) = ⊥ := by
        rw [← hcov, Finset.card_eq_zero.1 (Nat.le_zero.1 hs)]
        simp
      have : IsEmpty X₀ := ⟨fun x ↦ by
        have hx : x ∈ (⊤ : X₀.Opens) := trivial
        rw [h] at hx
        simp at hx⟩
      infer_instance
    exact frobeniusTraceFormulaHolds_of_isAffine f Λ
  | succ n ih =>
    intro X₀ f _ _ _ s hs hsa hcov
    obtain rfl | ⟨U, hU⟩ := s.eq_empty_or_nonempty
    · exact ih f (by simp) hsa hcov
    have : IsAffine U := hsa U hU
    have : QuasiSeparatedSpace X₀ := quasiSeparatedSpace_of_quasiSeparated f
    have : QuasiCompact U.ι := quasiCompact_of_compactSpace U.ι
    let I := Scheme.IdealSheafData.vanishingIdeal
      (⟨(U : Set X₀)ᶜ, U.isOpen.isClosed_compl⟩ : TopologicalSpace.Closeds X₀)
    have hrange : Set.range I.subschemeι = (U : Set X₀)ᶜ := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have hji : IsCompl (Set.range U.ι.base) (Set.range I.subschemeι.base) := by
      erw [hrange, Scheme.Opens.range_ι]
      exact isCompl_compl
    refine FrobeniusTraceFormulaHolds.of_isCompl f Λ U.ι I.subschemeι hji
      (frobeniusTraceFormulaHolds_of_isAffine _ Λ)
      (ih (I.subschemeι ≫ f) (s := (s.erase U).image fun V ↦ I.subschemeι ⁻¹ᵁ V)
        ((Finset.card_image_le).trans (by rw [Finset.card_erase_of_mem hU]; omega))
        (fun V hV ↦ ?_) (eq_top_iff.2 fun z _ ↦ ?_))
    · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
      exact (hsa W (Finset.mem_of_mem_erase hW)).preimage I.subschemeι
    · have hz : I.subschemeι z ∈ ⨆ V ∈ s, V := by
        rw [hcov]
        trivial
      have hzU : I.subschemeι z ∉ U := by
        have hz' : I.subschemeι z ∈ Set.range I.subschemeι := ⟨z, rfl⟩
        rw [hrange] at hz'
        exact hz'
      obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
      obtain ⟨hVs, hzV⟩ := TopologicalSpace.Opens.mem_iSup.1 hV
      have hVU : V ≠ U := fun h ↦ hzU (h ▸ hzV)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨I.subschemeι ⁻¹ᵁ V,
        TopologicalSpace.Opens.mem_iSup.2
          ⟨Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hVU, hVs⟩), hzV⟩⟩

/-- **The trace formula for Frobenius correspondences with finite coefficients** holds for every
separated scheme `X₀` of finite type over `k`. -/
theorem frobeniusTraceFormulaHolds [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] :
    FrobeniusTraceFormulaHolds f Λ := by
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X₀.affineOpens ↦ ((U : X₀.Opens) : Set X₀)) (fun U ↦ (U : X₀.Opens).isOpen)
    (fun x _ ↦ Set.mem_iUnion.2 (by
      obtain ⟨U, hU, hxU, -⟩ :=
        (TopologicalSpace.Opens.isBasis_iff_nbhd.1 X₀.isBasis_affineOpens)
          (show x ∈ (⊤ : X₀.Opens) from trivial)
      exact ⟨⟨U, hU⟩, hxU⟩))
  classical
  refine frobeniusTraceFormulaHolds_of_card_le Λ _ f le_rfl (s := t.image Subtype.val)
    (fun U hU ↦ ?_) (eq_top_iff.2 fun x _ ↦ ?_)
  · obtain ⟨V, -, rfl⟩ := Finset.mem_image.1 hU
    exact V.property
  · obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨U, TopologicalSpace.Opens.mem_iSup.2 ⟨Finset.mem_image_of_mem _ hU, hxU⟩⟩

end Devissage

section TraceFormula

variable [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  [HasCompactification f.geometricFiberToAlgebraicClosure]
  (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
  [HasInvertibleExponent Λ (Spec (.of (AlgebraicClosure k)))]

attribute [local instance] DerivedCategory.braidedCategory'

/-- **The trace formula for Frobenius correspondences with finite coefficients**. For
`K ∈ Dᵇctf(X, Λ)`, a Frobenius correspondence `ψ : LΦ_X^* K ⟶ K` (not necessarily invertible)
and `m ≥ 1`,
```
tr_Λ(T_{c_m}(ψ_m) ∣ RΓ_c(X, K)) = ∑_{x̄ = Φ_X^m(x̄)} tr_Λ(ψ_{m,x̄} ∣ K_x̄),
```
the sum running over the `k̄`-points of `X` fixed by `Φ_X^m`. -/
theorem trace_frobeniusCompactOperator_eq_finsum
    (K : DerivedCategoryFiniteTor (ModuleCat.{u + 1} Λ) f.geometricFiber)
    (ψ : FrobeniusCorrespondence Λ f K) {m : ℕ} (hm : m ≠ 0)
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure).obj ((DerivedCategoryFiniteTor.ι _ _).obj K))]
    [∀ x : frobeniusFixedPoint f m,
      HasRightDual ((geometricStalk Λ x.val).obj ((DerivedCategoryFiniteTor.ι _ _).obj K))] :
    trace (frobeniusCompactOperator Λ f.geometricFiberFrobenius
        f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure ψ m) =
      ∑ᶠ x : frobeniusFixedPoint f m,
        trace (X := (geometricStalk Λ x.val).obj ((DerivedCategoryFiniteTor.ι _ _).obj K))
          (frobeniusStalkMap x.property.2 (weilDatumIterate ψ m)) :=
  frobeniusTraceFormulaHolds f Λ inferInstance K ψ hm

omit [IsSeparated f] [HasInvertibleExponent Λ (Spec (.of (AlgebraicClosure k)))] in
/-- For `v : L(g_X^m)^* K ⟶ K`, the operator of the Frobenius correspondence `κ_{m,K} ≫ v` along
`Φ_X^m` is the global Frobenius operator of `v`, `T(κ_{m,K} ≫ v) = F_c(v)` on `RΓ_c(X, K)`,
`κ_m : L(Φ_X^m)^* ≅ L(g_X^m)^*` being
`AlgebraicGeometry.Etale.leftDerivedUpperStarGeometricFiberFrobeniusIterateIso`. -/
theorem correspondenceOperator_iterateHom_geometricFiberFrobenius
    {K : DerivedCategory (Sheaf f.geometricFiber.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (m : ℕ)
    (v : L((endIterate f.geometricGaloisFrobenius.asIso.hom m)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    correspondenceOperator Λ (iterateHom f.geometricFiberFrobenius m)
        (ProEtale.iterateHom_comp_of_comp_eq
          f.geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure m)
        ((leftDerivedUpperStarGeometricFiberFrobeniusIterateIso _ f m).hom.app K ≫
          eqToHom (by rw [endIterate_eq_iterateHom]) ≫ v) =
      globalOperator Λ (isPullback_endIterate f.isPullback_geometricGaloisFrobenius m) v := by
  have hp := FiniteField.ringChar_prime (k := k)
  have hK : (ringChar k : Γ(Spec (.of (AlgebraicClosure k)), ⊤)) = 0 :=
    isOfCharacteristic_Spec ringChar_cast_algebraicClosure
  have : IsProper (f.geometricFiber.iterateFrobenius hp f.isOfCharacteristic_geometricFiber
      (FiniteField.frobeniusExponent k * m)) := by
    rw [show f.geometricFiber.iterateFrobenius hp f.isOfCharacteristic_geometricFiber
        (FiniteField.frobeniusExponent k * m) = iterateHom f.geometricFiberFrobenius m ≫
          inv (endIterate f.geometricGaloisFrobenius.asIso.hom m) by
      rw [iterateHom_geometricFiberFrobenius_eq, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]]
    infer_instance
  have : IsProper ((Spec (.of (AlgebraicClosure k))).iterateFrobenius hp hK
      (FiniteField.frobeniusExponent k * m)) := by
    rw [← specGeometricFrobenius_pow_inv_eq_iterateFrobenius hp hK]
    infer_instance
  rw [reassoc_of% (leftDerivedUpperStarGeometricFiberFrobeniusIterateIso_hom_app_eq f m K)]
  exact correspondenceOperator_comp_eq_globalOperator Λ _ hp f.isOfCharacteristic_geometricFiber hK
    _ _ _ (iterateHom_geometricFiberFrobenius_eq f m)
    (by rw [endIterate_hom_eq_pow_hom, ← specGeometricFrobenius_pow_inv_eq_iterateFrobenius hp hK,
      Iso.inv_hom_id])
    (fun N ↦ globalSectionsTransport_hom_app_leftDerivedUpperStarComp_inv_app Λ hp hK _ _
      (by rw [endIterate_hom_eq_pow_hom, ← specGeometricFrobenius_pow_inv_eq_iterateFrobenius hp hK,
        Iso.hom_inv_id]) N) v

omit [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  [HasCompactification f.geometricFiberToAlgebraicClosure] [Finite Λ]
  [HasInvertibleExponent Λ (Spec (.of (AlgebraicClosure k)))] in
/-- At a point `x̄` fixed both by `Φ_X^m` and by `(g_X^m, σ^m)`, the stalk of the Frobenius
correspondence `κ_{m,K} ≫ v` along `Φ_X^m` is the local Frobenius operator of
`v : L(g_X^m)^* K ⟶ K`, `(κ_{m,K} ≫ v)_x̄ = F_x̄(v)` on `K_x̄`. -/
theorem frobeniusStalkMap_iterateHom_geometricFiberFrobenius
    {K : DerivedCategory (Sheaf f.geometricFiber.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (m : ℕ) {x : Spec (.of (AlgebraicClosure k)) ⟶ f.geometricFiber}
    (hx : endIterate (specGeometricFrobenius k).asIso.hom m ≫ x =
      x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m)
    (hx' : x ≫ iterateHom f.geometricFiberFrobenius m = x)
    (v : L((endIterate f.geometricGaloisFrobenius.asIso.hom m)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    frobeniusStalkMap hx'
        ((leftDerivedUpperStarGeometricFiberFrobeniusIterateIso _ f m).hom.app K ≫
          eqToHom (by rw [endIterate_eq_iterateHom]) ≫ v) =
      localOperator Λ hx v := by
  have hp := FiniteField.ringChar_prime (k := k)
  have hK : (ringChar k : Γ(Spec (.of (AlgebraicClosure k)), ⊤)) = 0 :=
    isOfCharacteristic_Spec ringChar_cast_algebraicClosure
  have hhF : endIterate (specGeometricFrobenius k).asIso.hom m ≫
      (Spec (.of (AlgebraicClosure k))).iterateFrobenius hp hK
        (FiniteField.frobeniusExponent k * m) = 𝟙 _ := by
    rw [endIterate_hom_eq_pow_hom, ← specGeometricFrobenius_pow_inv_eq_iterateFrobenius hp hK,
      Iso.hom_inv_id]
  have hFh : (Spec (.of (AlgebraicClosure k))).iterateFrobenius hp hK
        (FiniteField.frobeniusExponent k * m) ≫ endIterate (specGeometricFrobenius k).asIso.hom m =
      𝟙 _ := by
    rw [← cancel_epi (endIterate (specGeometricFrobenius k).asIso.hom m), reassoc_of% hhF,
      Category.comp_id]
  have hz : x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m =
      x ≫ iterateHom f.geometricGaloisFrobenius.asIso.hom m := by
    rw [endIterate_eq_iterateHom]
  have hyz : x = (Spec (.of (AlgebraicClosure k))).iterateFrobenius hp hK
      (FiniteField.frobeniusExponent k * m) ≫ x ≫
        endIterate f.geometricGaloisFrobenius.asIso.hom m := by
    rw [← hx, ← Category.assoc, hFh, Category.id_comp]
  have hA := leftDerivedUpperStarComp_hom_app_map_leftDerivedUpperStarIterateHomIso_hom_app
    (ModuleCat.{u + 1} Λ) hp f.isOfCharacteristic_geometricFiber hK
    (FiniteField.frobeniusExponent k)
    (iterateFrobenius_geometricFiber_comp_geometricGaloisFrobenius_hom f) m x hx'.symm hz hyz K
  have hA' := (Iso.comp_inv_eq ((leftDerivedUpperStarComp _ x
    (iterateHom f.geometricGaloisFrobenius.asIso.hom m) _ hz).app K)).mp
    ((Category.assoc _ _ _).trans hA)
  have hQ := globalSectionsTransport_hom_app_leftDerivedUpperStarComp_inv_app Λ hp hK
    (FiniteField.frobeniusExponent k * m) (endIterate (specGeometricFrobenius k).asIso.hom m) hhF
    (L((x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m)^*[ModuleCat.{u + 1} Λ]).obj K)
  have hcoh := map_leftDerivedUpperStarComp_hom_app_leftDerivedUpperStarComp_inv_app
    (ModuleCat.{u + 1} Λ) (endIterate (specGeometricFrobenius k).asIso.hom m)
    ((Spec (.of (AlgebraicClosure k))).iterateFrobenius hp hK
      (FiniteField.frobeniusExponent k * m))
    (x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m) (𝟙 _) x
    (x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m) hhF.symm hyz
    (Category.id_comp _).symm K
  have hn := (globalSectionsTransport Λ
    (endIterate (specGeometricFrobenius k).asIso.hom m)).hom.naturality
    ((leftDerivedUpperStarComp _ ((Spec (.of (AlgebraicClosure k))).iterateFrobenius hp hK
      (FiniteField.frobeniusExponent k * m)) (x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m)
      x hyz).hom.app K)
  simp only [Functor.comp_map] at hn
  have he := eqToHom_comp_leftDerivedUpperStarComp_hom_app x
    (endIterate_eq_iterateHom f.geometricGaloisFrobenius.asIso.hom m).symm rfl hz rfl K
  rw [eqToHom_refl, Category.id_comp] at he
  have step₂ : (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) _).map
      ((leftDerivedUpperStarComp _ ((Spec (.of (AlgebraicClosure k))).iterateFrobenius hp hK
        (FiniteField.frobeniusExponent k * m))
        (x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m) x hyz).hom.app K ≫
      (leftDerivedUpperStarIterateFrobeniusIso _ hp hK (FiniteField.frobeniusExponent k * m) ≪≫
        leftDerivedUpperStarId _ _).hom.app
          (L((x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m)^*[ModuleCat.{u + 1} Λ]).obj
            K)) =
      (globalSectionsTransport Λ (endIterate (specGeometricFrobenius k).asIso.hom m)).hom.app
          (L((x)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
        (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) _).map
          ((leftDerivedUpperStarComp _ (endIterate (specGeometricFrobenius k).asIso.hom m) x
            (x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m) hx.symm).inv.app K) := by
    rw [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Functor.map_comp, ← hQ]
    simp only [Category.assoc]
    rw [reassoc_of% hn, ← Functor.map_comp, ← Functor.map_comp, reassoc_of% hcoh,
      leftDerivedUpperStarComp_id_left_hom_app, Category.comp_id]
  have step₁ : (leftDerivedUpperStarComp _ x (iterateHom f.geometricFiberFrobenius m) x
      hx'.symm).hom.app K ≫ L((x)^*[ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarGeometricFiberFrobeniusIterateIso _ f m).hom.app K ≫
          eqToHom (by rw [endIterate_eq_iterateHom]) ≫ v) =
      ((leftDerivedUpperStarComp _ ((Spec (.of (AlgebraicClosure k))).iterateFrobenius hp hK
        (FiniteField.frobeniusExponent k * m))
        (x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m) x hyz).hom.app K ≫
      (leftDerivedUpperStarIterateFrobeniusIso _ hp hK (FiniteField.frobeniusExponent k * m) ≪≫
        leftDerivedUpperStarId _ _).hom.app
          (L((x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m)^*[ModuleCat.{u + 1} Λ]).obj
            K)) ≫
        (leftDerivedUpperStarComp _ x (endIterate f.geometricGaloisFrobenius.asIso.hom m)
          (x ≫ endIterate f.geometricGaloisFrobenius.asIso.hom m) rfl).hom.app K ≫
        L((x)^*[ModuleCat.{u + 1} Λ]).map v := by
    rw [Functor.map_comp, Functor.map_comp]
    erw [reassoc_of% hA', reassoc_of% he]
    simp only [Category.assoc]
  simp only [frobeniusStalkMap, localOperator, stalkPullback, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Functor.comp_map, Category.assoc]
  rw [step₁, Functor.map_comp, step₂]
  simp only [Functor.map_comp, Category.assoc]

/-- **The trace formula for Frobenius correspondences with finite coefficients**, in terms of
the geometric Galois Frobenius `g_X`: for `K ∈ Dᵇctf(X, Λ)`, an arbitrary Weil datum
`φ : Lg_X^* K ⟶ K` and `m ≥ 1`,
`tr_Λ(F_c(φ^{[m]}) ∣ RΓ_c(X, K)) = ∑_{x̄ ∈ X₀(𝔽_{q^m})} tr_Λ(F_x̄(φ^{[m]}) ∣ K_x̄)`. -/
theorem trace_globalOperator_iterateWeilDatum_eq_finsum
    {K : DerivedCategory (Sheaf f.geometricFiber.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hK : DerivedCategory.boundedConstructibleFiniteTor Λ f.geometricFiber K)
    (φ : (L((f.geometricGaloisFrobenius.asIso.hom)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K)
    {m : ℕ} (hm : m ≠ 0)
    [hΓ : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure).obj K)]
    [hx : ∀ x : geometricFixedPoint f m,
      HasRightDual ((geometricStalk Λ x.val).obj K)] :
    trace (globalOperator Λ (isPullback_endIterate f.isPullback_geometricGaloisFrobenius m)
        (iterateWeilDatum Λ _ φ m)) =
      ∑ᶠ x : geometricFixedPoint f m,
        trace (localOperator Λ x.property.2 (iterateWeilDatum Λ _ φ m)) := by
  let K' : DerivedCategoryFiniteTor (ModuleCat.{u + 1} Λ) f.geometricFiber :=
    ObjectProperty.FullSubcategory.mk K hK
  let ψ : FrobeniusCorrespondence Λ f K' :=
    (leftDerivedUpperStarGeometricFiberFrobeniusIso _ f).hom.app K ≫ φ
  have hψ : (leftDerivedUpperStarGeometricFiberFrobeniusIterateIso _ f m).hom.app K ≫
      eqToHom (by rw [endIterate_eq_iterateHom]) ≫ iterateWeilDatum Λ _ φ m =
        weilDatumIterate ψ m := by
    rw [eqToHom_comp_iterateWeilDatum]
    exact (weilDatumIterate_comp_geometricFiberFrobenius _ f φ m).symm
  let hΓ' : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure).obj ((DerivedCategoryFiniteTor.ι _ _).obj K')) := hΓ
  let hx' (y : frobeniusFixedPoint f m) :
      HasRightDual ((geometricStalk Λ y.val).obj ((DerivedCategoryFiniteTor.ι _ _).obj K')) :=
    hx ((geometricFixedPointEquiv f m).symm y)
  rw [← correspondenceOperator_iterateHom_geometricFiberFrobenius, hψ,
    ← finsum_comp_equiv (geometricFixedPointEquiv f m).symm]
  refine (trace_frobeniusCompactOperator_eq_finsum f Λ K' ψ hm).trans (finsum_congr fun y ↦ ?_)
  have hs := frobeniusStalkMap_iterateHom_geometricFiberFrobenius f Λ m
    ((geometricFixedPointEquiv f m).symm y).property.2 y.property.2 (iterateWeilDatum Λ _ φ m)
  rw [hψ] at hs
  exact congrArg
    (trace (X := (geometricStalk Λ y.val).obj ((DerivedCategoryFiniteTor.ι _ _).obj K'))) hs

/-- **The Grothendieck–Lefschetz trace formula with finite coefficients**: for a strict Weil complex
`(K, φ)` of `Dᵇctf(X, Λ)`, `Λ` finite with exponent invertible in `k̄`, and every `m ≥ 1`,
```
tr_Λ(Frob_{X,K}^m ∣ RΓ_c(X, K)) = ∑_{y ∈ X₀(𝔽_{q^m})} tr_Λ(Frob_{y,m} ∣ K_ȳ)
```
in `End (𝟙_ D(Λ)) = Λ`. -/
theorem WeilComplex.trace_globalOperator_eq_finsum
    (W : WeilComplex (ModuleCat.{u + 1} Λ) f.geometricGaloisFrobenius.asIso) {m : ℕ} (hm : m ≠ 0)
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      f.geometricFiberToAlgebraicClosure).obj
      ((DerivedCategoryFiniteTor.ι (ModuleCat.{u + 1} Λ) f.geometricFiber).obj W.obj))]
    [∀ x : geometricFixedPoint f m,
      HasRightDual ((geometricStalk Λ x.val).obj
      ((DerivedCategoryFiniteTor.ι (ModuleCat.{u + 1} Λ) f.geometricFiber).obj W.obj))] :
    trace (globalOperator Λ (isPullback_endIterate f.isPullback_geometricGaloisFrobenius m)
        (iterateWeilDatum Λ _ W.frobenius.hom.hom m)) =
      ∑ᶠ x : geometricFixedPoint f m,
        trace (localOperator Λ x.property.2 (iterateWeilDatum Λ _ W.frobenius.hom.hom m)) :=
  trace_globalOperator_iterateWeilDatum_eq_finsum f Λ
    (K := (DerivedCategoryFiniteTor.ι _ _).obj W.obj) W.obj.property _ hm

end TraceFormula

end AlgebraicGeometry.Etale
