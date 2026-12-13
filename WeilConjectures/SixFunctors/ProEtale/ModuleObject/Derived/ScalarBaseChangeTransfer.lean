/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarGeometricExchangeRectangle
public import WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarProjectionDualizable
public import WeilConjectures.AlgebraicGeometry.InternalScalarMateProjection
public import WeilConjectures.AlgebraicGeometry.InternalPullNormalizationExistence
public import WeilConjectures.AlgebraicGeometry.IntegralQuotient.IntegralQuotientExchangeComparison
public import WeilConjectures.CategoryTheory.RingedSiteModulesGrothendieckOfUniverses
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing
import WeilConjectures.AlgebraicGeometry.CanonicalCoefficientTensorNormalization
import WeilConjectures.CategoryTheory.Adjunction.ExchangeRightPaste
import WeilConjectures.Tactic.TransportExact
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools

/-!
# Transfer of base change along a change of coefficients

Let `φ : Λ ⟶ Λ'` be a morphism of commutative condensed rings and let `B = Λ'` regarded as a
derived `Λ`-module. For a cartesian square `g' ≫ p = p' ≫ g`, if the base change morphism
`Lg^* Rp_* K ⟶ Rp'_* Lg'^* K` with coefficients `Λ` is invertible at `K`, and the projection
maps `Rp_* K ⊗ᴸ B ⟶ Rp_*(K ⊗ᴸ Lp^* B)` and `Rp'_* Lg'^* K ⊗ᴸ B ⟶ Rp'_*(Lg'^* K ⊗ᴸ Lp'^* B)`
are invertible, then the base change morphism with coefficients `Λ'` is invertible at
`Λ' ⊗ᴸ_Λ K`
(`AlgebraicGeometry.ProEtale.QuotientChange.isIso_baseChangeMap_app_derivedExtendScalars`).

The proof runs through the normalized scalar exchange rectangle
(`AlgebraicGeometry.ProEtale.QuotientChange.scalar_geometric_exchange_rectangle_eq`): its
direct-image edges are invertible exactly when the projection maps are
(`AlgebraicGeometry.ProEtale.QuotientChange.internal_scalar_mate_projection`), in particular
when `B` is dualizable.
-/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.QuotientChange

section ExchangeIdentification

/-- The ambient exchange is the canonical module-object base change map. -/
theorem condensedAmbientExchange_eq_baseChangeMap
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c) :
    CondensedRing.condensedAmbientExchange R sq =
      CondensedRing.baseChangeMap R sq.toCommSq := by
  unfold CondensedRing.condensedAmbientExchange CondensedRing.baseChangeMap
  rw [Adjunction.exchangeRight_eq_mateEquiv]
  rfl

/-- The scalar presentation agrees with the recorded ambient exchange. -/
theorem scalarAmbientExchange_eq_integralAmbient
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c) :
    scalarAmbientExchange R sq = IntegralQuotient.ambient R sq := by
  unfold scalarAmbientExchange IntegralQuotient.ambient
  rfl

attribute [local semireducible] L F adj

/-- The recorded ambient exchange inherits invertibility from the concrete exchange. -/
theorem isIso_integralAmbient_of_condensed
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules R X))
    (h : IsIso ((CondensedRing.condensedAmbientExchange R sq).app K)) :
    IsIso ((IntegralQuotient.ambient R sq).app K) :=
  (congrArg IsIso (congrArg (fun t ↦ t.app K)
    (CondensedRing.quotient_ambient_eq R sq))).mpr h

/-- The scalar presentation inherits invertibility from the recorded ambient exchange. -/
theorem isIso_scalarAmbient_of_integral
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules R X))
    (h : IsIso ((IntegralQuotient.ambient R sq).app K)) :
    IsIso ((scalarAmbientExchange R sq).app K) :=
  (congrArg IsIso (congrArg (fun t ↦ t.app K)
    (scalarAmbientExchange_eq_integralAmbient R sq))).mpr h

/-- The scalar presentation inherits invertibility from the module-object base change map. -/
theorem isIso_scalarAmbientExchange_app_of_baseChangeMap
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules R X))
    (h : IsIso ((CondensedRing.baseChangeMap R sq.toCommSq).app K)) :
    IsIso ((scalarAmbientExchange R sq).app K) := by
  refine isIso_scalarAmbient_of_integral R sq K (isIso_integralAmbient_of_condensed R sq K ?_)
  rw [condensedAmbientExchange_eq_baseChangeMap]
  exact h

/-- The module-object base change map is invertible where the scalar presentation of the
ambient exchange is. -/
theorem isIso_baseChangeMap_app_of_scalarAmbientExchange
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules R X))
    (h : IsIso ((scalarAmbientExchange R sq).app K)) :
    IsIso ((CondensedRing.baseChangeMap R sq.toCommSq).app K) := by
  rw [scalarAmbientExchange_eq_integralAmbient, CondensedRing.quotient_ambient_eq,
    condensedAmbientExchange_eq_baseChangeMap] at h
  unfold F L at h
  exact h

end ExchangeIdentification

/-- The section derived category of module objects over a commutative condensed ring. -/
@[instance_reducible]
noncomputable def hasDerivedCategoryModules
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (T : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (ModuleRingedComparison.modules Λ T) :=
  @HasDerivedCategory.ofIsGrothendieckAbelian _ _ _
    (SheafOfModules.isGrothendieckAbelianOfUniverses.{u + 1, u, u + 1, 0}
      (Scheme.ProEt.topology T) _)

attribute [local instance] hasDerivedCategoryModules

open CondensedRing

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (φ : Λ ⟶ Λ') [IsMonHom φ]

/-- The normalized pullback comparison `Λ' ⊗ᴸ_Λ Lh^* ≅ Lh^*(Λ' ⊗ᴸ_Λ -)`. -/
noncomputable def pullComparison {U V : Scheme.{u}} (h : U ⟶ V) :
    D φ V ⋙ L Λ' h ≅ L Λ h ⋙ D φ U :=
  (internal_pull_normalization_exists φ h).choose

lemma pullComparison_normalized {U V : Scheme.{u}} (h : U ⟶ V) :
    PullNormalized φ h (pullComparison φ h) :=
  (internal_pull_normalization_exists φ h).choose_spec

/-- The direct-image edge of the scalar rectangle is invertible at `K` when the scalar
projection map is. -/
lemma isIso_rho_app_of_isIso_scalarProjection {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory (Modules Λ X)) (hK : IsIso (scalarProjection φ f K)) :
    IsIso ((rho φ f (pullComparison φ f)).app K) :=
  ((internal_scalar_mate_projection φ f _ _ (pullComparison φ f)
    ((canonicalCoefficientTensorNormalization_normalized φ).1 X)
    ((canonicalCoefficientTensorNormalization_normalized φ).1 Y)
    (pullComparison_normalized φ f)).2.2.2.2.1 K).2 hK

/-- The direct-image edge of the scalar rectangle is invertible at `K` when the projection map
`Rf_* K ⊗ᴸ B ⟶ Rf_*(K ⊗ᴸ Lf^* B)` is. -/
lemma isIso_rho_app_of_isIso_projectionMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory (Modules Λ X))
    (hK : IsIso (((projectionMap Λ f).app K).app (B φ Y))) :
    IsIso ((rho φ f (pullComparison φ f)).app K) := by
  refine isIso_rho_app_of_isIso_scalarProjection φ f K ?_
  unfold scalarProjection CondensedRing.moduleObjectProjectionMap
    CondensedRing.moduleObjectProjectionData
  dsimp only
  unfold F CondensedRing.moduleObjectDerivedPushforward
  apply IsIso.comp_isIso'
  · exact hK
  · have : IsIso (((CondensedRing.derivedTensor Λ X).obj K).map
        (scalarCoefficientPull φ f).hom) := Functor.map_isIso _ _
    unfold L at this
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ this

/-- The direct-image edge of the scalar rectangle is invertible when `B` is dualizable. -/
lemma isIso_rho_app_of_isDualizable {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory (Modules Λ X)) (hB : IsDualizable (B φ Y)) :
    IsIso ((rho φ f (pullComparison φ f)).app K) :=
  isIso_rho_app_of_isIso_scalarProjection φ f K
    (isIso_scalarProjection_of_isDualizable φ f K hB)

/-- The internal derived scalar extension is the left derived functor of the extension of
scalars. -/
lemma D_eq (X : Scheme.{u}) :
    D φ X = (Mod.extendScalars (coefficientMap φ X)).leftDerivedFunctor := by
  unfold D
  rfl

/-- In the scalar rectangle, the ambient exchange with coefficients `Λ'` is invertible at
`Λ' ⊗ᴸ_Λ K` if the one with coefficients `Λ` is invertible at `K` and the direct-image edges
are invertible. -/
theorem isIso_scalarAmbientExchange_app_derivedExtendScalars
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules Λ X))
    (hK : IsIso ((scalarAmbientExchange Λ sq).app K))
    (hf : IsIso ((rho φ f (pullComparison φ f)).app K))
    (hf' : IsIso ((rho φ f' (pullComparison φ f')).app ((L Λ a).obj K))) :
    IsIso ((scalarAmbientExchange Λ' sq).app ((D φ X).obj K)) := by
  have hright : IsIso (scalarExchangeRight φ sq (fun h ↦ pullComparison φ h) K) :=
    isIso_mateRouteRight _ _ _ _ _ inferInstance hK hf'
  have hleft : IsIso (scalarExchangeLeft φ sq (fun h ↦ pullComparison φ h) K) :=
    (scalar_geometric_exchange_rectangle_eq φ sq _
      (fun h ↦ pullComparison_normalized φ h) K) ▸ hright
  exact isIso_of_isIso_mateRouteLeft (L Λ' c) (rho φ f (pullComparison φ f))
    (scalarAmbientExchange Λ' sq) (pullComparison φ a).hom K hleft hf inferInstance

/-- **Base change along a change of coefficients.** For a cartesian square
`g' ≫ p = p' ≫ g` and `K ∈ D(X_proét, Λ)`, if the base change morphism
`Lg^* Rp_* K ⟶ Rp'_* Lg'^* K` with coefficients `Λ` is invertible at `K` and the projection
maps for `p` at `(K, Λ')` and for `p'` at `(Lg'^* K, Λ')` are invertible, then the base change
morphism with coefficients `Λ'` is invertible at `Λ' ⊗ᴸ_Λ K`. -/
theorem isIso_baseChangeMap_app_derivedExtendScalars
    {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {g : Y' ⟶ Y}
    (hsq : IsPullback g' p' p g) (K : DerivedCategory (Modules Λ X))
    (hK : IsIso ((CondensedRing.baseChangeMap Λ hsq.toCommSq).app K))
    (hp : IsIso (((projectionMap Λ p).app K).app (B φ Y)))
    (hp' : IsIso (((projectionMap Λ p').app ((g')^*⟦Λ⟧.leftDerivedFunctor.obj K)).app
      (B φ Y'))) :
    IsIso ((CondensedRing.baseChangeMap Λ' hsq.toCommSq).app
      ((Mod.extendScalars (coefficientMap φ X)).leftDerivedFunctor.obj K)) := by
  have sq : ChosenCartesianSquare g' p' p g :=
    { toCommSq := hsq.toCommSq
      isoPullback := hsq.isoPullback
      hom_fst := hsq.isoPullback_hom_fst
      hom_snd := hsq.isoPullback_hom_snd }
  have hL : (L Λ g').obj K = (g')^*⟦Λ⟧.leftDerivedFunctor.obj K := by
    unfold L CondensedRing.moduleObjectDerivedPullback
    rfl
  have hs := isIso_scalarAmbientExchange_app_derivedExtendScalars φ sq K
    (isIso_scalarAmbientExchange_app_of_baseChangeMap Λ sq K (by transport_exact hK))
    (isIso_rho_app_of_isIso_projectionMap φ p K hp)
    (isIso_rho_app_of_isIso_projectionMap φ p' _ (hL ▸ hp'))
  rw [← D_eq φ X]
  have h := isIso_baseChangeMap_app_of_scalarAmbientExchange Λ' sq _ hs
  transport_exact h

end AlgebraicGeometry.ProEtale.QuotientChange
