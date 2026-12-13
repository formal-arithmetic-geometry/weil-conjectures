/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ScalarBaseChangeTransfer
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ResidueDualizable
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ResidueFiniteExchange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Reduction
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools
import WeilConjectures.Tactic.TransportModProofs
import WeilConjectures.Tactic.TransportExact

/-!
# Scalar reduction of the ambient geometric exchange

In the normalized scalar rectangle for `φ : Λ ⟶ Λ'`, if the base change morphism with
coefficients `Λ'` is invertible at `Λ' ⊗ᴸ_Λ K` and the direct-image edges are invertible, then
`Λ' ⊗ᴸ_Λ -` applied to the base change morphism with coefficients `Λ` at `K` is invertible
(`AlgebraicGeometry.ProEtale.QuotientChange.isIso_map_scalarAmbientExchange_of_rectangle`). For
the residue map `𝒪_E ⟶ 𝔽_E` the direct-image edges are invertible because `𝔽_E` is dualizable
over `𝒪_E` (`isIso_derivedReduction_map_baseChangeMap_of_finiteExchange`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory MonObj
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.QuotientChange

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (φ : Λ ⟶ Λ') [IsMonHom φ]

section Reverse

attribute [local semireducible] L F adj

/-- In the scalar rectangle, `Λ' ⊗ᴸ_Λ -` applied to the ambient exchange with coefficients `Λ` at
`K` is invertible if the one with coefficients `Λ'` is invertible at `Λ' ⊗ᴸ_Λ K` and the
direct-image edges are invertible. -/
theorem isIso_map_scalarAmbientExchange_of_rectangle
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (b : ∀ {U V : Scheme.{u}} (h : U ⟶ V), D φ V ⋙ L Λ' h ≅ L Λ h ⋙ D φ U)
    (K : DerivedCategory (Modules Λ X))
    (heq : scalarExchangeLeft φ sq b K = scalarExchangeRight φ sq b K)
    (hf : IsIso ((rho φ f (b f)).app K))
    (hf' : IsIso ((rho φ f' (b f')).app ((L Λ a).obj K)))
    (hn : IsIso ((scalarAmbientExchange Λ' sq).app ((D φ X).obj K))) :
    IsIso ((D φ C).map ((scalarAmbientExchange Λ sq).app K)) := by
  have hleft : IsIso (scalarExchangeLeft φ sq b K) := by
    change IsIso (mateRouteLeft (L Λ' c)
      (rho φ f (b f)) (scalarAmbientExchange Λ' sq) (b a).hom K)
    exact isIso_mateRouteLeft _ _ _ _ _ hf hn (by infer_instance)
  have hright : IsIso (scalarExchangeRight φ sq b K) := heq ▸ hleft
  exact isIso_of_isIso_mateRouteRight (D φ C) (b c).hom
    (scalarAmbientExchange Λ sq) (rho φ f' (b f')) K hright inferInstance hf'

end Reverse

/-- `Λ' ⊗ᴸ_Λ -` applied to the module-object base change map is invertible where it is
invertible on the scalar presentation of the ambient exchange. -/
theorem isIso_map_baseChangeMap_app_of_isIso_map_scalarAmbientExchange
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules Λ X))
    (h : IsIso ((D φ C).map ((scalarAmbientExchange Λ sq).app K))) :
    IsIso ((D φ C).map ((CondensedRing.baseChangeMap Λ sq.toCommSq).app K)) := by
  rw [scalarAmbientExchange_eq_integralAmbient, CondensedRing.quotient_ambient_eq,
    condensedAmbientExchange_eq_baseChangeMap] at h
  unfold F L at h
  exact h

end AlgebraicGeometry.ProEtale.QuotientChange

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl QuotientChange

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E]
  [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

/-- Finite exchange and the normalized scalar mates detect the reduced integral exchange. -/
theorem isIso_map_scalarAmbientExchange_residue
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules (Profinite.padicIntegersRingObj ℓ E) X))
    (hfin : IsIso ((scalarAmbientExchange
      (Profinite.continuousMapRingObj (integersResidueField ℓ E)) sq).app
        ((D (Profinite.padicIntegersRingObjToResidueField ℓ E) X).obj K))) :
    IsIso ((D (Profinite.padicIntegersRingObjToResidueField ℓ E) C).map
      ((scalarAmbientExchange (Profinite.padicIntegersRingObj ℓ E) sq).app K)) := by
  -- the generic lemmas are elaborated with other `EssentiallySmall Profinite` instances
  have h := QuotientChange.isIso_map_scalarAmbientExchange_of_rectangle _ sq
    (fun h ↦ pullComparison _ h) K
    (scalar_geometric_exchange_rectangle_eq _ sq _ (fun h ↦ pullComparison_normalized _ h) K)
    (isIso_rho_app_of_isDualizable _ f K (isDualizable_residueReduction ℓ E Y))
    (isIso_rho_app_of_isDualizable _ f' _ (isDualizable_residueReduction ℓ E C))
    (by transport_exact hfin)
  transport_exact h

/-- The normalized scalar exchange identifies the reduced module-object base change map. -/
theorem isIso_derivedReduction_map_baseChangeMap_of_finiteExchange
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules (Profinite.padicIntegersRingObj ℓ E) X))
    (hfin : IsIso ((scalarAmbientExchange
      (Profinite.continuousMapRingObj (integersResidueField ℓ E)) sq).app
        ((D (Profinite.padicIntegersRingObjToResidueField ℓ E) X).obj K))) :
    IsIso ((derivedReduction C ℓ E).map
      ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E) sq.toCommSq).app K)) := by
  have hred : IsIso ((D (Profinite.padicIntegersRingObjToResidueField ℓ E) C).map
      ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E) sq.toCommSq).app K)) := by
    transport_exact (isIso_map_baseChangeMap_app_of_isIso_map_scalarAmbientExchange
      (Profinite.padicIntegersRingObjToResidueField ℓ E) sq K
      (by transport_exact (isIso_map_scalarAmbientExchange_residue ℓ E sq K hfin)))
  have hmap : IsIso ((residueFieldModuleSheaf C ℓ E).mapDerivedCategory.map
      ((D (Profinite.padicIntegersRingObjToResidueField ℓ E) C).map
        ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E) sq.toCommSq).app K))) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ hred
  unfold D at hmap
  unfold derivedReduction
  exact hmap

end AlgebraicGeometry.ProEtale.CondensedRing

namespace AlgebraicGeometry.ProEtale

open Scheme CondensedRing PadicAlgCl

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

/-- The scalar ambient exchange with coefficients `𝔽_E` is invertible at `M` if the derived base
change map of pro-étale sheaves of `𝔽_E`-modules is invertible at `D(G_X) M`. -/
theorem isIso_scalarAmbientExchange_residueField_of_derivedBaseChangeMap
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (M : DerivedCategory (QuotientChange.Modules
      (Profinite.continuousMapRingObj (integersResidueField ℓ E)) X))
    (h : IsIso ((ProEtale.derivedBaseChangeMap
      (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E)) sq.toCommSq).app
        ((residueFieldModuleSheaf X ℓ E).mapDerivedCategory.obj M))) :
    IsIso ((QuotientChange.scalarAmbientExchange
      (Profinite.continuousMapRingObj (integersResidueField ℓ E)) sq).app M) := by
  -- the two elaborations of `𝔽̲_E` differ by proofs, so we transport rather than unify
  have h₁ := isIso_exchangeRight_residueField_of_derivedBaseChangeMap sq.toCommSq M h
  have h₂ : IsIso ((CondensedRing.baseChangeMap
      (Profinite.continuousMapRingObj (integersResidueField ℓ E)) sq.toCommSq).app M) := by
    unfold CondensedRing.baseChangeMap
    transport_mod_proofs h₁
  have h₃ := QuotientChange.isIso_scalarAmbientExchange_app_of_baseChangeMap
    (Profinite.continuousMapRingObj (integersResidueField ℓ E)) sq M h₂
  transport_mod_proofs h₃

end AlgebraicGeometry.ProEtale
