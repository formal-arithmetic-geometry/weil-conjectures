/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ResidueExchange
public import WeilConjectures.AlgebraicGeometry.InternalScalarMateProjection
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegersModPowProjection
import WeilConjectures.AlgebraicGeometry.CanonicalCoefficientTensorNormalization
import WeilConjectures.Tactic.TransportExact
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools
public import WeilConjectures.AlgebraicGeometry.InternalPullNormalizationExistence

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
(`AlgebraicGeometry.ProEtale.QuotientChange.internal_scalar_mate_projection`).
-/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped CategoryTheory.Obj

namespace CategoryTheory

/-- The left route in a square of mates detects invertibility of its middle map. -/
theorem isIso_of_isIso_mateRouteLeft
    {A₀ A₁ A₃ B₀ B₁ B₂ B₃ : Type*}
    [Category* A₀] [Category* A₁] [Category* A₃]
    [Category* B₀] [Category* B₁] [Category* B₂] [Category* B₃]
    {rf : A₁ ⥤ A₀} {T₀ : A₀ ⥤ B₀} {T₁ : A₁ ⥤ B₁}
    {rfb : B₁ ⥤ B₀} {ab : B₁ ⥤ B₃} {rgb : B₃ ⥤ B₂}
    {a : A₁ ⥤ A₃} {T₃ : A₃ ⥤ B₃}
    (cb : B₀ ⥤ B₂) (r : rf ⋙ T₀ ⟶ T₁ ⋙ rfb)
    (eb : rfb ⋙ cb ⟶ ab ⋙ rgb) (la : T₁ ⋙ ab ⟶ a ⋙ T₃) (J : A₁)
    (h : IsIso (mateRouteLeft cb r eb la J)) (hr : IsIso (r.app J))
    (hl : IsIso (la.app J)) : IsIso (eb.app (T₁.obj J)) := by
  unfold mateRouteLeft at h
  have h' : IsIso (eb.app (T₁.obj J) ≫ rgb.map (la.app J)) :=
    IsIso.of_isIso_comp_left (cb.map (r.app J)) _
  exact IsIso.of_isIso_comp_right _ (rgb.map (la.app J))

/-- A right route built from three invertible maps is invertible. -/
theorem isIso_mateRouteRight
    {A₀ A₁ A₂ A₃ B₀ B₂ B₃ : Type*}
    [Category* A₀] [Category* A₁] [Category* A₂] [Category* A₃]
    [Category* B₀] [Category* B₂] [Category* B₃]
    {rf : A₁ ⥤ A₀} {c : A₀ ⥤ A₂} {rg : A₃ ⥤ A₂}
    {a : A₁ ⥤ A₃} {T₀ : A₀ ⥤ B₀} {T₃ : A₃ ⥤ B₃}
    {cb : B₀ ⥤ B₂} {rgb : B₃ ⥤ B₂}
    (T₂ : A₂ ⥤ B₂) (lc : T₀ ⋙ cb ⟶ c ⋙ T₂)
    (e : rf ⋙ c ⟶ a ⋙ rg) (t : rg ⋙ T₂ ⟶ T₃ ⋙ rgb) (J : A₁)
    (hlc : IsIso (lc.app (rf.obj J))) (he : IsIso (e.app J)) (ht : IsIso (t.app (a.obj J))) :
    IsIso (mateRouteRight T₂ lc e t J) := by
  unfold mateRouteRight
  infer_instance

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.QuotientChange

open CondensedRing

attribute [local instance] CondensedRing.IntegersModPowProjection.sectionDerived

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (φ : Λ ⟶ Λ') [IsMonHom φ]

/-- The normalized pullback comparison `Λ' ⊗ᴸ_Λ Lh^* ≅ Lh^*(Λ' ⊗ᴸ_Λ -)`. -/
noncomputable def pullComparison {U V : Scheme.{u}} (h : U ⟶ V) :
    D φ V ⋙ L Λ' h ≅ L Λ h ⋙ D φ U :=
  (internal_pull_normalization_exists φ h).choose

lemma pullComparison_normalized {U V : Scheme.{u}} (h : U ⟶ V) :
    PullNormalized φ h (pullComparison φ h) :=
  (internal_pull_normalization_exists φ h).choose_spec

/-- The direct-image edge of the scalar rectangle is invertible at `K` when the projection map
`Rf_* K ⊗ᴸ B ⟶ Rf_*(K ⊗ᴸ Lf^* B)` is. -/
lemma isIso_rho_app_of_isIso_projectionMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory (Modules Λ X))
    (hK : IsIso (((projectionMap Λ f).app K).app (B φ Y))) :
    IsIso ((rho φ f (pullComparison φ f)).app K) := by
  refine ((internal_scalar_mate_projection φ f _ _ (pullComparison φ f)
    ((canonicalCoefficientTensorNormalization_normalized φ).1 X)
    ((canonicalCoefficientTensorNormalization_normalized φ).1 Y)
    (pullComparison_normalized φ f)).2.2.2.2.1 K).2 ?_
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

/-- The internal derived scalar extension is the left derived functor of the extension of
scalars. -/
lemma D_eq (X : Scheme.{u}) :
    D φ X = (Mod.extendScalars (coefficientMap φ X)).leftDerivedFunctor := by
  unfold D
  rfl

/-- In the scalar rectangle, the ambient exchange with coefficients `Λ'` is invertible at
`Λ' ⊗ᴸ_Λ K` if the one with coefficients `Λ` is invertible at `K` and the direct-image edges
are invertible. -/
theorem isIso_scalarAmbientExchange_app_of_rectangle
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (b : ∀ {U V : Scheme.{u}} (h : U ⟶ V), D φ V ⋙ L Λ' h ≅ L Λ h ⋙ D φ U)
    (K : DerivedCategory (Modules Λ X))
    (heq : scalarExchangeLeft φ sq b K = scalarExchangeRight φ sq b K)
    (hK : IsIso ((scalarAmbientExchange Λ sq).app K))
    (hf : IsIso ((rho φ f (b f)).app K))
    (hf' : IsIso ((rho φ f' (b f')).app ((L Λ a).obj K))) :
    IsIso ((scalarAmbientExchange Λ' sq).app ((D φ X).obj K)) := by
  have hright : IsIso (scalarExchangeRight φ sq b K) :=
    CategoryTheory.isIso_mateRouteRight _ _ _ _ _ inferInstance hK hf'
  have hleft : IsIso (scalarExchangeLeft φ sq b K) := heq ▸ hright
  exact CategoryTheory.isIso_of_isIso_mateRouteLeft (L Λ' c) (rho φ f (b f))
    (scalarAmbientExchange Λ' sq) (b a).hom K hleft hf inferInstance

/-- The scalar rectangle, read from the old coefficients to the new ones: the ambient exchange
with coefficients `Λ'` is invertible at `Λ' ⊗ᴸ_Λ K` if the one with coefficients `Λ` is
invertible at `K` and the two direct-image edges are invertible. -/
theorem isIso_scalarAmbientExchange_app_derivedExtendScalars
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules Λ X))
    (hK : IsIso ((scalarAmbientExchange Λ sq).app K))
    (hf : IsIso ((rho φ f (pullComparison φ f)).app K))
    (hf' : IsIso ((rho φ f' (pullComparison φ f')).app ((L Λ a).obj K))) :
    IsIso ((scalarAmbientExchange Λ' sq).app ((D φ X).obj K)) := by
  exact isIso_scalarAmbientExchange_app_of_rectangle φ sq (fun h ↦ pullComparison φ h) K
    (scalar_geometric_exchange_rectangle_eq φ sq _ (fun h ↦ pullComparison_normalized φ h) K)
    hK hf hf'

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
