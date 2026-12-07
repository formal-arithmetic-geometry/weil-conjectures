/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFunctor
public import WeilConjectures.AlgebraicGeometry.Sites.GaFrobenius
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.TopologicalInvariance

/-!
# Zariski cohomology of `𝒪` and étale cohomology of `𝔾ₐ`

For a scheme `T`, the Zariski cohomology `Hᵠ(T, 𝒪_T)` (the `Ext`-group from the constant sheaf
`ℤ` to the underlying abelian sheaf of `𝒪_T`) maps to the étale cohomology `Hᵠ(T_ét, 𝔾ₐ)`: push
an `Ext`-class forward along the exact functor `ε⁻¹` from abelian Zariski sheaves to abelian
étale sheaves (after lifting the universe of coefficients), and compose with `ε⁻¹ 𝒪_T ⟶ 𝔾ₐ`.
This map is bijective (Stacks 03DW), linear over `Γ(T, 𝒪)`, and natural along étale morphisms.

## Main definitions

- `AlgebraicGeometry.Scheme.unitCohomologyToGaCohomology`: the comparison map.

## Main statements

- `AlgebraicGeometry.Scheme.unitCohomologyToGaCohomology_bijective`: it is bijective.
- `AlgebraicGeometry.Scheme.unitCohomologyToGaCohomology_smul`: it is `Γ(T, 𝒪)`-linear.
- `AlgebraicGeometry.Scheme.unitCohomologyToGaCohomology_naturality`: it is natural along étale
  morphisms.

## References

* Stacks Project, Tag 03DW
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- The comparison `Hᵠ(T, 𝒪_T) ⟶ Hᵠ(T_ét, 𝔾ₐ)` between the Zariski cohomology of the structure
sheaf and the étale cohomology of `𝔾ₐ`. -/
noncomputable def unitCohomologyToGaCohomology (T : Scheme.{u}) (q : ℕ) :
    Modules.H (X := T) (SheafOfModules.unit T.ringCatSheaf) q →+ Sheaf.H T.gaSheaf q :=
  sorry

/-- **Étale and Zariski cohomology of the structure sheaf agree** (Stacks 03DW). -/
theorem unitCohomologyToGaCohomology_bijective (T : Scheme.{u}) (q : ℕ) :
    Function.Bijective (unitCohomologyToGaCohomology T q) :=
  sorry

/-- The comparison is linear over `Γ(T, 𝒪)`: it sends multiplication by `a` on Zariski
cohomology to the map induced by multiplication by `a` on `𝔾ₐ`. -/
theorem unitCohomologyToGaCohomology_smul (T : Scheme.{u}) (q : ℕ) (a : Γ(T, ⊤))
    (x : Modules.H (X := T) (SheafOfModules.unit T.ringCatSheaf) q) :
    unitCohomologyToGaCohomology T q (a • x) =
      Sheaf.H.map (gaMul a) q (unitCohomologyToGaCohomology T q x) :=
  sorry

/-- The comparison is natural along étale morphisms `t : T' ⟶ T`: it intertwines the pullback
on Zariski cohomology of `𝒪` with the pullback on étale cohomology followed by `t^* 𝔾ₐ ≅ 𝔾ₐ`. -/
theorem unitCohomologyToGaCohomology_naturality {T T' : Scheme.{u}} (t : T' ⟶ T) [Etale t]
    (q : ℕ) (x : Modules.H (X := T) (SheafOfModules.unit T.ringCatSheaf) q) :
    unitCohomologyToGaCohomology T' q (Modules.unitCohomologyPullback t q x) =
      Sheaf.H.map (upperStarGaSheafToGaSheaf t) q
        (Etale.cohomologyMap t T.gaSheaf q (unitCohomologyToGaCohomology T q x)) :=
  sorry

end AlgebraicGeometry.Scheme
