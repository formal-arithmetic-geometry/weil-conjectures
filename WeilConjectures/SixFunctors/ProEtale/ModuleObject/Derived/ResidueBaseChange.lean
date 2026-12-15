/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Reduction
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing
public import WeilConjectures.AlgebraicGeometry.ChosenCartesianSquare
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldTransportDerivedBaseChange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ResidueExchangeApplication
import WeilConjectures.Tactic.TransportExact

/-!
# The first derived reduction of the integral base change map

For a cartesian square `g' ≫ p = p' ≫ g` and a complex `K` of `𝒪_E`-module objects, the first
derived reduction of the base change morphism `Lg^* Rp_* K ⟶ Rp'_* Lg'^* K` is an isomorphism as
soon as the pro-étale base change map with coefficients `𝔽_E` is an isomorphism at the first
derived reduction of `K`
(`ProEtale.CondensedRing.isIso_derivedReduction_map_baseChangeMap_of_isIso_derivedBaseChangeMap`).

## Implementation details

The proof passes through the normalized scalar exchange rectangle for the residue map
`𝒪_E ⟶ 𝔽_E` (`ProEtale.CondensedRing.ResidueProjection`), whose statements use local
instances on `𝒪̲_E`; the module imports it privately, so that these do not reach the users.
-/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E]
  [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

/-- For a cartesian square `g' ≫ p = p' ≫ g` and a complex `K` of `𝒪_E`-module objects, the
first derived reduction of the base change morphism `Lg^* Rp_* K ⟶ Rp'_* Lg'^* K` is an
isomorphism if the pro-étale base change map with coefficients `𝔽_E` is an isomorphism at the
first derived reduction of `K`. -/
theorem isIso_derivedReduction_map_baseChangeMap_of_isIso_derivedBaseChangeMap
    {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {g : Y' ⟶ Y}
    (hsq : IsPullback g' p' p g)
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X)))
    (h : IsIso ((ProEtale.derivedBaseChangeMap
      (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E)) hsq.toCommSq).app
        ((derivedReduction X ℓ E).obj K))) :
    IsIso ((derivedReduction Y' ℓ E).map
      ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E) hsq.toCommSq).app K)) := by
  have sq : ChosenCartesianSquare g' p' p g :=
    { toCommSq := hsq.toCommSq
      isoPullback := hsq.isoPullback
      hom_fst := hsq.isoPullback_hom_fst
      hom_snd := hsq.isoPullback_hom_snd }
  have hfin := isIso_scalarAmbientExchange_residueField_of_derivedBaseChangeMap sq
    ((QuotientChange.D (Profinite.padicIntegersRingObjToResidueField ℓ E) X).obj K) (by
      unfold QuotientChange.D
      exact h)
  -- the statements of `ResidueProjection` use local instances on `𝒪̲_E`
  have key := ResidueProjection.isIso_derivedReduction_map_baseChangeMap_of_finiteExchange ℓ E
    sq K (by transport_exact hfin)
  transport_exact key

end AlgebraicGeometry.ProEtale.CondensedRing
