/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.InternalScalarMateProjection
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapDualizable
public import WeilConjectures.CategoryTheory.RingedSiteModulesGrothendieckOfUniverses

/-! # The scalar projection map is invertible for a dualizable coefficient

For a morphism `a : Λ ⟶ Λ'` of commutative condensed rings and a morphism of schemes
`j : U ⟶ T`, the scalar projection map
`Rj_* K ⊗ᴸ Λ'_T ⟶ Rj_*(K ⊗ᴸ Λ'_U)` is an isomorphism as soon as `Λ'_T` is dualizable in
`D(T, Λ)` (Stacks, Tag 0B56).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonObj
open AlgebraicGeometry Scheme

universe u

namespace AlgebraicGeometry.ProEtale.QuotientChange

/-- The derived category of `Λ`-modules on the pro-étale site of `T`, as a localization in
the universe `u + 1`. -/
@[instance_reducible]
noncomputable def hasDerivedCategoryModules
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (T : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (ModuleRingedComparison.modules Λ T) :=
  @HasDerivedCategory.ofIsGrothendieckAbelian _ _ _
    (SheafOfModules.isGrothendieckAbelianOfUniverses.{u + 1, u, u + 1, 0}
      (Scheme.ProEt.topology T) _)

attribute [local instance] hasDerivedCategoryModules

/-- The scalar projection map is invertible at `K` when the projection map
`Rj_* K ⊗ᴸ Λ'_T ⟶ Rj_*(K ⊗ᴸ Lj^* Λ'_T)` of `Λ`-modules is. -/
theorem isIso_scalarProjection_of_isIso_projectionMap
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a] {U T : Scheme.{u}} (j : U ⟶ T)
    (K : DerivedCategory (Modules Λ U))
    (hp : IsIso
      ((((CondensedRing.derivedUpperStarLowerStarAdjunction Λ j).rightAdjointProjectionMap
        (CondensedRing.leftDerivedUpperStarTensor Λ j)).app K).app (B a T))) :
    IsIso (scalarProjection a j K) := by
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

/-- The scalar projection map is invertible when the target coefficient is dualizable
(Stacks, Tag 0B56). -/
theorem isIso_scalarProjection_of_isDualizable
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a] {U T : Scheme.{u}} (j : U ⟶ T)
    (K : DerivedCategory (Modules Λ U)) (hB : IsDualizable (B a T)) :
    IsIso (scalarProjection a j K) := by
  obtain ⟨br⟩ := DerivedCategory.nonempty_braidedCategory (Modules Λ T)
  let := br
  exact isIso_scalarProjection_of_isIso_projectionMap a j K
    (Adjunction.isIso_rightAdjointProjectionMap_app_app_of_isDualizable
      (CondensedRing.derivedUpperStarLowerStarAdjunction Λ j)
      (CondensedRing.leftDerivedUpperStarTensor Λ j) (fun _ _ ↦ rfl) K hB)

end AlgebraicGeometry.ProEtale.QuotientChange
