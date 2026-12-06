/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenStrictMateIdentification
public import WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenExtensionZeroExchange

/-!
# The completed open exchange is the derived limit of the strict open exchange

After scalar restriction to constant coefficients, the completed open exchange of an
open-immersion square is the derived inverse limit of the constant-coefficient strict open
unit-mate, transported to the fixed completed endpoints (`cbcDatumCompletedExchange_rlim`).

## Implementation details

`cbcDatumCompletedExchange_rlim` is not proved yet. The expected proof: represent `K` by a
flat-term K-flat complex. On its reduction tower, the ordinary inverse open exchange is the
open-unit transpose; applied at every quotient, with the transition maps, it is the
simultaneous strict exchange `cbcReductionStrictExchange`, and after scalar restriction it
becomes the constant-coefficient unit-mate `ProEtale.StrictTower.beta`
(`CompletedOpenFiniteTranspose`). The constant open/limit comparison `cbcRealizationOpenLimit`
is the constant-diagram mate of `ProEtale.StrictTower.moduleJ`, which commutes with the strict
quotient augmentations. Hence `Rlim` of the strict exchange followed by the inverse open/limit
comparison satisfies, after scalar restriction, the ordinary-to-completed unit equation which
characterizes `cbcCompletedExchange` (`cbcCompletedExchange_exists`); both endpoints are
complete, so the two maps agree.

## References

* Stacks Project, Tags 03DI, 091N, 099N
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
attribute [-instance] WeilConjectures.SemilinearSections.moduleAbelian
  WeilConjectures.SemilinearSections.hasDerived CategoryTheory.flatConstantModulesAbelian
universe u
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

variable {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
variable {U' U T' T : Scheme.{u}} {v : U' ⟶ U} {j' : U' ⟶ T'}
  {j : U ⟶ T} {g : T' ⟶ T} [IsOpenImmersion j] [IsOpenImmersion j']

/-- After scalar restriction, the completed open exchange of a complete object is, in the fixed
endpoints `cbcOpenMateCompletedA` and `cbcOpenMateCompletedB`, the derived limit of the
constant-coefficient strict open unit-mate followed by the inverse open/limit comparison. -/
theorem cbcDatumCompletedExchange_rlim (sq : OpenImmersionSquare v j' j g) [QuasiCompact j]
    (r : ℕ) (a : Fin r → A) (ha : Ideal.span (Set.range a) = d.ideal)
    (K : DerivedCategory (pbcModules U (pbcAdicCompletion U d)))
    (hK : cbcCompleteProperty d U r a ha K) :
    (cbcRealizationRes d T').mapDerivedCategory.map
        ((cbcDatumCompletedExchange d sq r a ha).app ⟨K, hK⟩) ≫
        (cbcOpenMateCompletedB d (j' := j') (v := v) K).hom =
      (cbcOpenMateCompletedA d (j := j) (g := g) K).hom ≫
        (completedRlim T' (exchangeConstantRing T' A)).map (cbcOpenMateBeta d sq K).hom ≫
        (@cbcRealizationOpenLimit _ _ d U' T' j' inferInstance (cbcOpenMateQC sq)).inv.app
          ((ProEtale.StrictTower.G A v).obj ((cbcOpenMateM d (U := U)).obj K)) := by
  sorry

end AlgebraicGeometry.Scheme
