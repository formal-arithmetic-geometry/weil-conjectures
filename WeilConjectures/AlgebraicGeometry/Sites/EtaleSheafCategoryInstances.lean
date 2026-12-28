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
coefficients in a Grothendieck abelian category; it is restated here for these categories.

## Implementation details

The general instances produce proof terms such as
`CategoryTheory.GrothendieckTopology.hasSheafify_smallEtaleTopology AddCommGrpCat …`, whose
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

namespace AlgebraicGeometry

/-- Abelian sheaves on the small étale site of `X` admit sheafification. -/
theorem Scheme.hasSheafify_smallEtaleTopology_addCommGrpCat (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  inferInstance

namespace Etale

variable (Λ : Type (u + 1)) [CommRing Λ]

section

variable (X : Scheme.{u})

/-- Sheafification of étale presheaves of `Λ`-modules, as used to build
`AlgebraicGeometry.Etale.DerivedCategoryModule`. Making it a local instance lets other files
build exactly the instance terms that appear in `DerivedCategoryModule`. -/
theorem DerivedCategoryModule.hasSheafify :
    HasSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  inferInstance

attribute [local instance 100000] DerivedCategoryModule.hasSheafify

/-- Étale sheaves of `Λ`-modules form a Grothendieck abelian category, as used to build
`AlgebraicGeometry.Etale.DerivedCategoryModule`. -/
theorem DerivedCategoryModule.isGrothendieckAbelian :
    IsGrothendieckAbelian.{u + 1} (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  inferInstance

end

/-- `HasExt` for étale sheaves of `Λ`-modules, as a lemma to be used as a local instance. -/
lemma hasExt_sheaf_moduleCat (X : Scheme.{u}) :
    HasExt.{u + 1} (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  inferInstance

/-- `HasExt` for abelian étale sheaves, as a lemma to be used as a local instance. -/
lemma hasExt_sheaf_addCommGrpCat (X : Scheme.{u}) :
    HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  inferInstance

end Etale

end AlgebraicGeometry
