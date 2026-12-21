/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ConjugateIsoComp
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.ShriekCompositionExtendScalars
public import WeilConjectures.SmoothPurity.EtaleReductionUpperShriekCounit
import WeilConjectures.Tactic.TransportExact

/-!
# The reduction of the composition isomorphism of `Rf^!`

Write `red_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ D(X_ét, 𝒪_E ⧸ ℓⁿ)` for the reduction modulo `ℓⁿ` read on the small
étale site, and `ζ_f : Rf^! ⋙ red_X ≅ red_Y ⋙ Rf^!` for its canonical comparison with the
exceptional inverse image (`ProEtale.CondensedRing.etaleReductionUpperShriekIso`).

For composable `f : X ⟶ Y` and `g : Y ⟶ S`, this file shows that the reduction of the composition
isomorphism `R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!` of bounded constructible `𝒪_E`-complexes
(`ProEtale.CondensedRing.boundedConstructibleUpperShriekComp_padicIntegers`) is the composition
isomorphism of étale complexes with `𝒪_E ⧸ ℓⁿ`-coefficients, the conjugate of
`Etale.rightDerivedLowerShriekCompIso`, through the comparisons `ζ`.

## Main statements

- `ProEtale.CondensedRing.etaleReduction_map_upperShriekComp_hom_app`: the reduction of the
  composition isomorphism of `Rf^!`, through `ζ_f`, `ζ_g` and `ζ_{f ≫ g}`.

## Implementation details

Both composition isomorphisms are conjugate to the composition isomorphisms of `Rf_!`, and the
comparisons `ζ` are the mates of the chosen comparisons of `Rf_!`
(`ProEtale.CondensedRing.etaleReductionLowerShriekIsoOfCompactification_eq_chosenShriekIso`),
which are compatible with composition
(`ProEtale.CondensedRing.squareCompatible_etaleReductionChosenShriekIso_comp`). The statement
follows by `CategoryTheory.mateEquiv_inv_app_comp_conjugateIsoEquiv'`.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X Y S : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]

attribute [local instance high] HasCompactification.of_over quasiCompact_left_of_over

/-- **The reduction modulo `ℓⁿ` of the composition isomorphism of `Rf^!`**: for composable `f`
and `g`, the reduction of the composition isomorphism `R(f ≫ g)^! K ≅ Rf^! Rg^! K` of bounded
constructible `𝒪_E`-complexes, read through the comparisons `ζ_f` and `ζ_g`
(`etaleReductionUpperShriekIso`), is the comparison `ζ_{f ≫ g}` followed by the composition
isomorphism of étale complexes with `𝒪_E ⧸ ℓⁿ`-coefficients, the conjugate of
`Etale.rightDerivedLowerShriekCompIso`:
```
                   red(c)                     ζ_f ≫ Rf^!(ζ_g)
  red R(f ≫ g)^! K -------> red Rf^! Rg^! K -----------------> Rf^! Rg^! red K
  ζ_{f ≫ g} ↓                                                        ‖
  R(f ≫ g)^! red K -------------------c_ét-------------------> Rf^! Rg^! red K
```
-/
theorem etaleReduction_map_upperShriekComp_hom_app (f : X ⟶ Y) (g : Y ⟶ S)
    (K : Dᵇc(S.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (etaleReduction ℓ E.val n X).map
        ((boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).hom.app K) ≫
      (etaleReductionUpperShriekIso ℓ E.val n f).hom.app
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj K) ≫
      (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n) f.left).map
        ((etaleReductionUpperShriekIso ℓ E.val n g).hom.app K) =
    (etaleReductionUpperShriekIso ℓ E.val n (f ≫ g)).hom.app K ≫
      (conjugateIsoEquiv
        ((Etale.rightDerivedUpperShriekAdjunction (integersModPowCoeff.{u} ℓ E.val n) f.left).comp
          (Etale.rightDerivedUpperShriekAdjunction (integersModPowCoeff.{u} ℓ E.val n) g.left))
        (Etale.rightDerivedUpperShriekAdjunction (integersModPowCoeff.{u} ℓ E.val n)
          (f.left ≫ g.left))
        (Etale.rightDerivedLowerShriekCompIso (integersModPowCoeff.{u} ℓ E.val n) f.left
          g.left)).inv.app ((etaleReduction ℓ E.val n S).obj K) := by
  have hc := squareCompatible_etaleReductionChosenShriekIso_comp ℓ E n f g
  rw [← etaleReductionLowerShriekIsoOfCompactification_eq_chosenShriekIso ℓ E n
      (compactificationOverField f),
    ← etaleReductionLowerShriekIsoOfCompactification_eq_chosenShriekIso ℓ E n
      (compactificationOverField g),
    ← etaleReductionLowerShriekIsoOfCompactification_eq_chosenShriekIso ℓ E n
      (compactificationOverField (f ≫ g))] at hc
  -- the étale composition isomorphism, conjugate to `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!`
  have hU : (conjugateIsoEquiv
      ((Etale.rightDerivedUpperShriekAdjunction (integersModPowCoeff.{u} ℓ E.val n) f.left).comp
        (Etale.rightDerivedUpperShriekAdjunction (integersModPowCoeff.{u} ℓ E.val n) g.left))
      (Etale.rightDerivedUpperShriekAdjunction (integersModPowCoeff.{u} ℓ E.val n)
        (f.left ≫ g.left))
      (Etale.rightDerivedLowerShriekCompIso (integersModPowCoeff.{u} ℓ E.val n) f.left
        g.left)).symm =
      conjugateIsoEquiv
        (Etale.rightDerivedUpperShriekAdjunction (integersModPowCoeff.{u} ℓ E.val n)
          (f.left ≫ g.left))
        ((Etale.rightDerivedUpperShriekAdjunction (integersModPowCoeff.{u} ℓ E.val n) f.left).comp
          (Etale.rightDerivedUpperShriekAdjunction (integersModPowCoeff.{u} ℓ E.val n) g.left))
        (Etale.rightDerivedLowerShriekCompIsoOfEq (integersModPowCoeff.{u} ℓ E.val n) f.left
          g.left (f ≫ g).left rfl).symm := by
    ext1
    simp [Etale.rightDerivedLowerShriekCompIsoOfEq]
  have key := mateEquiv_inv_app_comp_conjugateIsoEquiv'
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val g)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val (f ≫ g))
    (Etale.rightDerivedUpperShriekAdjunction _ f.left)
    (Etale.rightDerivedUpperShriekAdjunction _ g.left)
    (Etale.rightDerivedUpperShriekAdjunction _ (f ≫ g).left) _ _ _ _ _ hc
    (etaleReductionUpperShriekIso_hom ℓ E.val n f) (etaleReductionUpperShriekIso_hom ℓ E.val n g)
    (etaleReductionUpperShriekIso_hom ℓ E.val n (f ≫ g)) rfl hU K
  transport_exact key

end AlgebraicGeometry.ProEtale.CondensedRing
