/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.CoefficientChange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ReductionConstructible
public import WeilConjectures.SixFunctors.ProEtale.BaseChange.SmoothBaseChange

/-!

# Smooth base change for bounded constructible `𝒪_E`-complexes

For a cartesian square
```
X' --u--> X
|         |
p'        p
v         v
Y' --v--> Y
```
of separated `k`-schemes of finite type with `v` smooth, the base change map
`Lv^* Rp_* K ⟶ Rp'_* Lu^* K` on bounded constructible `𝒪_E`-complexes
(`ProEtale.CondensedRing.PadicIntegersRingObj.boundedConstructibleBaseChange`) is an isomorphism
(`ProEtale.CondensedRing.PadicIntegersRingObj.isIso_boundedConstructibleBaseChange_of_smooth`).
By derived Nakayama it suffices to check this after reduction to the residue field `𝔽_E`
(`ProEtale.CondensedRing.isIso_boundedConstructibleBaseChange_integral_app_of_reduction`), where
it is smooth base change with torsion coefficients
(`ProEtale.isIso_derivedBaseChangeMap_app_of_smooth`).
This is the integral step of the proof of
`ProEtale.CondensedRing.isIso_boundedConstructibleBaseChange_of_smooth` for `ℚ̄_ℓ`.

-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
  {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {p : X ⟶ Y} {v : Y' ⟶ Y} {p' : X' ⟶ Y'} {u : X' ⟶ X}

/-- **Smooth base change** for bounded constructible `𝒪_E`-complexes: for a cartesian square with
`v` smooth, the base change map `Lv^* Rp_* K ⟶ Rp'_* Lu^* K` is an isomorphism for every bounded
constructible `K`. -/
theorem isIso_boundedConstructibleBaseChange_of_smooth (sq : IsPullback u p' p v)
    [Smooth v.left] (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    IsIso ((boundedConstructibleBaseChange ℓ E sq.toCommSq).app K) := by
  have hsq : IsPullback u.left p'.left p.left v.left := sq.map (Over.forget _)
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := {}
  have : CompactSpace Y'.left := QuasiCompact.compactSpace_of_compactSpace Y'.hom
  have : IsLocallyNoetherian Y'.left := LocallyOfFiniteType.isLocallyNoetherian Y'.hom
  have : IsNoetherian Y'.left := {}
  have : QuasiCompact (p.left ≫ Y.hom) := by rw [Over.w p]; infer_instance
  have : QuasiSeparated (p.left ≫ Y.hom) := by rw [Over.w p]; infer_instance
  have : QuasiCompact p.left := QuasiCompact.of_comp p.left Y.hom
  have : QuasiSeparated p.left := QuasiSeparated.of_comp p.left Y.hom
  have hℓ : IsUnit (ℓ : k) := by
    refine IsUnit.mk0 _ fun h ↦ (Fact.out : ringChar k ≠ ℓ) ?_
    exact (Nat.prime_dvd_prime_iff_eq (Fact.out : (ringChar k).Prime) Fact.out).1
      ((ringChar.spec k ℓ).1 h)
  have hℓY : IsUnit (ℓ : Γ(Y.left, ⊤)) := by
    simpa using (hℓ.map (ΓSpecIso (.of k)).inv.hom).map Y.hom.appTop.hom
  refine isIso_boundedConstructibleBaseChange_integral_app_of_reduction ℓ E _ hsq K ?_
  exact ProEtale.isIso_derivedBaseChangeMap_app_of_smooth _ v.left hsq ℓ
    (Fact.out : ℓ.Prime).ne_zero (ProEtale.natCast_eq_zero_residueFieldCoeff.{u} ℓ E) hℓY _
    (ProEtale.boundedConstructible_derivedReduction_obj X.left ℓ E _ K.property)

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
