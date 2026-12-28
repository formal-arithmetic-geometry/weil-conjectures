/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import WeilConjectures.AlgebraicGeometry.Sites.EtaleGrothendieckAbelian

/-!
# Instances for étale sheaves of modules and of abelian groups

For a scheme `X` and a commutative ring `Λ`, sheaves of `Λ`-modules and abelian sheaves on the
small étale site of `X` admit sheafification, form Grothendieck abelian categories and have
`Ext` groups in the universe `u + 1`. All of this follows from the general instances for
coefficients in a Grothendieck abelian category; it is restated here for these two coefficient
categories.

## Implementation details

The general instances produce proof terms such as
`CategoryTheory.GrothendieckTopology.hasSheafify_smallEtaleTopology (ModuleCat Λ) …`, whose
arguments are not variables. When such a proof occurs inside data (the abelian structure
`CategoryTheory.sheafIsAbelian`, the derived category, `Ext` groups), the elaborator moves it into
an auxiliary lemma `_proof_n` in the value of a definition, but leaves it as it is in the type,
and the kernel then has to compare the two. The lemmas of this file are applied only to
variables, so their applications stay in place. Files working with derived categories of étale
sheaves can make them local instances of high priority.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] (X : Scheme.{u})

/-- Sheaves of `Λ`-modules on the small étale site of `X` admit sheafification, for a
commutative ring `Λ`. -/
theorem hasSheafify_smallEtaleTopology_moduleCat :
    HasSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  inferInstance

/-- Sheaves of `Λ`-modules on the small étale site of `X` form a Grothendieck abelian category,
for a commutative ring `Λ`. -/
theorem isGrothendieckAbelian_sheaf_smallEtaleTopology_moduleCat_of_commRing :
    IsGrothendieckAbelian.{u + 1} (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  inferInstance

/-- Sheaves of `Λ`-modules on the small étale site of `X` have `Ext` groups in the universe
`u + 1`, for a commutative ring `Λ`. -/
theorem hasExt_sheaf_smallEtaleTopology_moduleCat :
    HasExt.{u + 1} (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  inferInstance

/-- Abelian sheaves on the small étale site of `X` admit sheafification. -/
theorem hasSheafify_smallEtaleTopology_addCommGrpCat :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  inferInstance

/-- Abelian sheaves on the small étale site of `X` have `Ext` groups in the universe `u + 1`. -/
theorem hasExt_sheaf_smallEtaleTopology_addCommGrpCat :
    HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  inferInstance

end AlgebraicGeometry.Scheme
