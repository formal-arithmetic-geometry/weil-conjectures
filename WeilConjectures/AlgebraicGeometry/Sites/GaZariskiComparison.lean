/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFunctor
public import WeilConjectures.AlgebraicGeometry.Sites.GaFrobenius
public import WeilConjectures.AlgebraicGeometry.Sites.GaGmLowerStar
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.TopologicalInvariance
public import WeilConjectures.AlgebraicGeometry.Sites.GaZariskiComparisonBijective
public import WeilConjectures.AlgebraicGeometry.Sites.GaZariskiComparisonNaturality

/-!
# Zariski cohomology of `𝒪` and étale cohomology of `𝔾ₐ`

For a scheme `T`, the canonical map `Hᵠ(T_Zar, 𝒪_T) ⟶ Hᵠ(T_ét, 𝔾ₐ)` is bijective, linear over
`Γ(T, 𝒪)` and natural along morphisms of schemes (Stacks, Tag 03DW).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

attribute [local instance] Modules.cohomologyHasSheafify Modules.cohomologyHasExt

/-- The canonical comparison `Hᵠ(T_Zar, 𝒪_T) ⟶ Hᵠ(T_ét, 𝔾ₐ)`. -/
noncomputable def unitCohomologyToGaCohomology (T : Scheme.{u}) (q : ℕ) :
    Modules.H (X := T) (SheafOfModules.unit T.ringCatSheaf) q →+ Sheaf.H T.gaSheaf q :=
  gaComparison T q

theorem unitCohomologyToGaCohomology_bijective (T : Scheme.{u}) (q : ℕ) :
    Function.Bijective (unitCohomologyToGaCohomology T q) :=
  gaComparison_bijective T q

theorem unitCohomologyToGaCohomology_smul (T : Scheme.{u}) (q : ℕ) (a : Γ(T, ⊤))
    (x : Modules.H (X := T) (SheafOfModules.unit T.ringCatSheaf) q) :
    unitCohomologyToGaCohomology T q (a • x) =
      Sheaf.H.map (gaMul a) q (unitCohomologyToGaCohomology T q x) :=
  gaComparison_map_smulHom T a q x

theorem unitCohomologyToGaCohomology_naturality {T T' : Scheme.{u}} (t : T' ⟶ T) (q : ℕ)
    (x : Modules.H (X := T) (SheafOfModules.unit T.ringCatSheaf) q) :
    unitCohomologyToGaCohomology T' q (Modules.unitCohomologyPullback t q x) =
      Sheaf.H.map (upperStarGaSheafToGaSheaf t) q
        (Etale.cohomologyMap t T.gaSheaf q (unitCohomologyToGaCohomology T q x)) :=
  gaComparison_naturality t q x

end AlgebraicGeometry.Scheme
