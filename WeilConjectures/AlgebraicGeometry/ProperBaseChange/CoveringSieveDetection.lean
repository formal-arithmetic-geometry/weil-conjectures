/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.StratumSieveDetection
public import WeilConjectures.ConstructibleSheaf.OpenClosed

/-!
# Detection by a pro-étale covering sieve

Morphisms of derived module objects on the small pro-étale site of a scheme are detected by
exact derived inverse images to the members of a covering sieve of the final object.

## Implementation details

This is the case of the trivial stratification in `isIso_of_stratum_sieves`.
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

/-- Morphisms of derived module objects are detected by exact derived inverse images to the
members of a covering sieve of the final object of the small pro-étale site. -/
theorem isIso_of_covering_sieve {Y : Scheme.{u}}
    (R : Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
    (T : Sieve (⊤_ Y.ProEt)) (hT : T ∈ ProEt.topology Y (⊤_ Y.ProEt))
    {K L : DerivedCategory (pbcModules Y R)} (φ : K ⟶ L)
    (hφ : ∀ (V : Y.ProEt) (f : V ⟶ ⊤_ Y.ProEt), T f →
      IsIso ((adicTowerPullback V.hom R).map φ)) : IsIso φ := by
  refine isIso_of_stratum_sieves (Stratification.trivial Y) R (fun _ ↦ T) (fun _ ↦ hT) φ
    fun _ V f hf ↦ ?_
  have h := hφ V f hf
  rwa [← Category.comp_id V.hom] at h

end AlgebraicGeometry.Scheme
