/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperComplete
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProperLowerStarEllAdicFiniteness
import WeilConjectures.Tactic.ExactModProofs
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedAdicCompleteConstructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStar
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ReductionConstructible

/-!
# Ambient proper base change for integral coefficients

For finite type schemes over a field, proper base change on a bounded constructible integral
complex is the ambient base-change map. Proper pushforward and inverse image preserve bounded
constructibility, hence the two inverse images in the base-change map are derived complete.
-/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ)
  {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {p : X ⟶ Y} {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X}

omit [Fact (ringChar k).Prime] [IsSeparated X.hom] [IsSeparated Y.hom]
  [IsSeparated X'.hom] [IsSeparated Y'.hom] in
/-- Proper base change for the ambient integral map at a bounded constructible complex. -/
theorem isIso_baseChangeMap_app_padicIntegers_of_isProper_of_finiteType
    [IsProper p.left] (sq : IsPullback g' p' p g)
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X.left)))
    (hK : boundedConstructible
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X.left) K) :
    IsIso ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E.val)
      ((Over.forget _).map_commSq sq.toCommSq)).app K) := by
  have : IsNoetherian X.left := isNoetherian_of_locallyOfFiniteType X.hom
  have : IsNoetherian Y.left := isNoetherian_of_locallyOfFiniteType Y.hom
  have : IsNoetherian X'.left := isNoetherian_of_locallyOfFiniteType X'.hom
  have : IsNoetherian Y'.left := isNoetherian_of_locallyOfFiniteType Y'.hom
  have hpush :=
    boundedConstructible_rightDerivedLowerStar_of_isProper_padicIntegersRingObj_of_finiteType
      ℓ p.left Y.hom E.val K hK
  have hpull := boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ g.left _ hpush
  have hpull' := boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ g'.left K hK
  have hcomplete := ProEtale.isDerivedAdicComplete_of_boundedConstructible
    Y'.left ℓ E _ hpull
  have hcomplete' := ProEtale.isDerivedAdicComplete_of_boundedConstructible
    X'.left ℓ E _ hpull'
  have : K.IsGE hK.1.1.choose := hK.1.1.choose_spec
  have : IsProper ((Over.forget (Spec (.of k))).map p) := ‹IsProper p.left›
  exact_mod_proofs isIso_baseChangeMap_app_of_isProper_of_isDerivedAdicComplete_upperStar ℓ E
    (sq.map (Over.forget _)) K hK.1.1.choose
    (boundedConstructible_derivedReduction_obj X.left ℓ E.val K hK).plusEtaleOrigin
    hcomplete hcomplete'

end AlgebraicGeometry.ProEtale.CondensedRing
