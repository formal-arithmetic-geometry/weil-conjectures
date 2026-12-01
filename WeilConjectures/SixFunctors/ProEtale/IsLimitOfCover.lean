/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.LowerShriek.Open.Conservative
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperStarMapModLimits

/-!
# Limit cones of abelian pro-étale sheaves are detected on a pro-étale cover

A cone of abelian sheaves on the small pro-étale site of a scheme `X` is a limit cone as soon as
its pullbacks along the members of a pro-étale cover of `X` are limit cones
(`AlgebraicGeometry.ProEtale.nonempty_isLimit_of_cover`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.ProEtale

/-- A cone of abelian pro-étale sheaves on `X` is a limit cone if its pullbacks along the members
of a pro-étale cover of `X` are limit cones. -/
theorem nonempty_isLimit_of_cover {X : Scheme.{u}} {J : Type*} [Category* J]
    [HasLimitsOfShape J Ab.{u + 1}] {K : J ⥤ Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}}
    (c : Cone K) (𝒰 : Scheme.Cover.{u} Scheme.proetalePrecoverage X)
    (h : ∀ i, Nonempty (IsLimit ((ProEtale.upperStar Ab.{u + 1} (𝒰.f i)).mapCone c))) :
    Nonempty (IsLimit c) := by
  have hw (i : 𝒰.I₀) : WeaklyEtale (𝒰.f i) :=
    Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ 𝒰.mem₀ (.mk i)
  have : IsIso ((limit.isLimit K).lift c) := by
    refine ProEtale.isIso_of_isIso_localizationRestriction Ab.{u + 1} _ 𝒰.f 𝒰.mem₀ fun i ↦ ?_
    refine (NatIso.isIso_map_iff
      (ProEtale.upperStarIsoLocalizationRestriction Ab.{u + 1} (𝒰.f i) inferInstance) _).1 ?_
    let α := (Cone.functoriality K (ProEtale.upperStar Ab.{u + 1} (𝒰.f i))).map
      ((limit.isLimit K).liftConeMorphism c)
    have := IsLimit.hom_isIso (h i).some
      (isLimitOfPreserves (ProEtale.upperStar Ab.{u + 1} (𝒰.f i)) (limit.isLimit K)) α
    exact (Cone.forget _).map_isIso α
  exact ⟨IsLimit.ofPointIso (limit.isLimit K)⟩

end AlgebraicGeometry.ProEtale
