/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Stability.OpenImmersion
public import WeilConjectures.SixFunctors.Etale.Derived.UnboundedCompactSupportFormalism
import all WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedEtaleCompactSupportComparisonsSupplement

/-!
# The extension by zero as a compactly supported direct image in the unbounded formalism

For a quasi-compact open immersion `j : U ⟶ X` and finite coefficients `Λ`, the identification
`Rj_! ≅ D(j_!)` (`AlgebraicGeometry.Etale.rightDerivedLowerShriekIsoOfIsOpenImmersion`) is, in the
compact support formalism of the unbounded étale derived categories, the comparison of the chosen
compactification of `j` with the trivial compactification `U ⟶[j] X ⟶[𝟙] X`, followed by the
identity isomorphism `R(𝟙)_* ≅ 𝟭` of the formalism
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekIsoOfIsOpenImmersion_eq_shriekIso`).
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- The formalism `AlgebraicGeometry.Etale.unboundedCompactSupportFormalism`. -/
local notation "𝔽" => unboundedCompactSupportFormalism Λ

omit [Finite Λ] in
/-- The identity isomorphism `R(𝟙)_* ≅ 𝟭` of the unbounded étale formalism is the identification
of `R(𝟙)_*` with `D(𝟙_*)`, followed by `D(𝟙_*) ≅ D(𝟭) ≅ 𝟭`. -/
lemma unboundedCompactSupportFormalism_pfId (X : Scheme.{u}) :
    (𝔽).pfId X =
      (lowerStar (ModuleCat.{u + 1} Λ) (𝟙 X)).rightDerivedFunctorIsoMapDerivedCategory ≪≫
        Functor.mapDerivedCategoryNatIso (lowerStarId (ModuleCat.{u + 1} Λ) X) ≪≫
          Functor.mapDerivedCategoryIdIso _ :=
  unbounded_pf_id Λ X

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [HasCompactification j]

/-- **`Rj_! ≅ D(j_!)` in the unbounded étale formalism**: the comparison of the chosen
compactification of `j` with the trivial compactification `U ⟶[j] X ⟶[𝟙] X`, followed by the
identity isomorphism `R(𝟙)_* ≅ 𝟭`. -/
lemma rightDerivedLowerShriekIsoOfIsOpenImmersion_eq_shriekIso :
    haveI : Fact (IsOpenImmersion j) := ⟨inferInstance⟩
    rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j =
      ((𝔽).shriekIso (Compactification.ofIsOpenImmersion j)
          (HasCompactification.compactification j)).symm ≪≫
        Functor.isoWhiskerLeft ((𝔽).sh j) ((𝔽).pfId X) ≪≫ Functor.rightUnitor _ := by
  rw [unboundedCompactSupportFormalism_pfId, unboundedCompactSupportFormalism_shriekIso]
  rfl

end AlgebraicGeometry.Etale
