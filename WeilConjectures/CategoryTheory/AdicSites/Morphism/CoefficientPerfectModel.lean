/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientTensor
public import WeilConjectures.CategoryTheory.CommutativeSiteDerivedConstantModuleFunctor
public import WeilConjectures.Algebra.Homology.BoundedFlatIndependentCoefficients

/-!
# Constant models of perfect quotient coefficients

Source: Stacks Project, Tags 0657 and 093J.

If `A/I^(n+1)` is a perfect `A`-module, it has a bounded resolution `P` by finitely generated
projective `A`-modules. The constant sheaf functor is exact, so on every site the constant
complex of `P` is a bounded resolution of the constant quotient sheaf `A/I^(n+1)` whose terms
are direct summands of finite free modules. Such complexes are K-flat, also after inverse
image along a morphism of sites.

## Main statements

- `Site.exists_perfectQuotientModel`: a bounded complex with terms direct summands of finite
  free modules, quasi-isomorphic to the quotient `A/I^(n+1)`.
- `Site.isKFlat_of_retract_free`: such bounded complexes are K-flat.
- `Morphism.pull_retract_free`: inverse image preserves direct summands of finite free modules.
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.AdicSites

/-- A perfect quotient `A/I^(n+1)` has a constant bounded model whose terms are direct
summands of finite free modules. -/
theorem Site.exists_perfectQuotientModel (T : Site.{u}) (A : Type u) [CommRing A]
    (I : Ideal A) (hperfect : PerfectQuotients A I) (n : ℕ) :
    ∃ (N : CochainComplex (T.modules A) ℤ) (a b : ℤ), N.IsStrictlyGE a ∧ N.IsStrictlyLE b ∧
      (∀ q : ℤ, ∃ m : ℕ, Nonempty (Retract (N.X q)
        (∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (T.ring A))))) ∧
      ∃ aug : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n),
        QuasiIso aug := by
  sorry

/-- A bounded above complex whose terms are direct summands of finite free modules is
K-flat. -/
theorem Site.isKFlat_of_retract_free (T : Site.{u}) (A : Type u) [CommRing A]
    (N : CochainComplex (T.modules A) ℤ) (b : ℤ) [N.IsStrictlyLE b]
    (hN : ∀ q : ℤ, ∃ m : ℕ, Nonempty (Retract (N.X q)
      (∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (T.ring A))))) :
    N.IsKFlatIndependentCoefficients := by
  sorry

/-- Inverse image preserves direct summands of finite free modules. -/
theorem Morphism.pull_retract_free {V U : Site.{u}} (f : Morphism V U) (A : Type u)
    [CommRing A] (M : V.modules A) (m : ℕ)
    (r : Retract M (∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (V.ring A)))) :
    Nonempty (Retract ((f.modulePull A).obj M)
      (∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (U.ring A)))) := by
  sorry

end CategoryTheory.AdicSites
