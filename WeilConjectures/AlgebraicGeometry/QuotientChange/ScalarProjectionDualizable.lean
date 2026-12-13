/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.InternalScalarMateProjection
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapDualizable

/-!
# The scalar projection map at a dualizable coefficient

For a morphism `a : Λ ⟶ Λ'` of commutative condensed rings and `j : U ⟶ T`, the scalar projection
map `Rj_* K ⊗ᴸ B ⟶ Rj_*(K ⊗ᴸ B)` with `B = Λ'` is invertible as soon as `B` is dualizable in
`D(T, Λ)` (`AlgebraicGeometry.ProEtale.QuotientChange.isIso_scalarProjection_of_isDualizable`).
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.QuotientChange

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']

/-- The scalar projection map is invertible when the coefficient module `B` is dualizable. -/
theorem isIso_scalarProjection_of_isDualizable (a : Λ ⟶ Λ') [IsMonHom a]
    {U T : Scheme.{u}} (j : U ⟶ T) (K : DerivedCategory (Modules Λ U))
    (hB : IsDualizable (B a T)) :
    IsIso (scalarProjection a j K) := by
  obtain ⟨br⟩ := DerivedCategory.nonempty_braidedCategory (Modules Λ T)
  let := br
  have hp := Adjunction.isIso_rightAdjointProjectionMap_app_app_of_isDualizable
    (CondensedRing.derivedUpperStarLowerStarAdjunction Λ j)
    (CondensedRing.leftDerivedUpperStarTensor Λ j) (fun _ _ ↦ rfl) K hB
  unfold scalarProjection CondensedRing.moduleObjectProjectionMap
    CondensedRing.moduleObjectProjectionData
  dsimp only
  unfold F CondensedRing.moduleObjectDerivedPushforward
  apply IsIso.comp_isIso'
  · exact hp
  · have : IsIso (((CondensedRing.derivedTensor Λ U).obj K).map
        (scalarCoefficientPull a j).hom) := Functor.map_isIso _ _
    unfold L at this
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ this

end AlgebraicGeometry.ProEtale.QuotientChange
