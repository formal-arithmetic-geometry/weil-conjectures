/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ResidueExchange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Reduction
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ResidueDualizable
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools
import WeilConjectures.Tactic.TransportExact
import WeilConjectures.Tactic.TransportModProofs

/-! # Scalar reduction of the ambient geometric exchange -/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory MonObj
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.ResidueProjection

open Scheme PadicAlgCl QuotientChange

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E]
  [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

attribute [local instance] residueIntegralMonObj residueMonObj integralComm residueComm
  residueLaxBraidedF residueMonoidalF siteIntegralMonObj siteResidueMonObj
  siteResidueMapMonHom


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
  exact QuotientChange.isIso_map_scalarAmbientExchange
    (Profinite.padicIntegersRingObjToResidueField ℓ E) sq
    (fun h ↦ pullComparison ℓ E h)
    (fun h ↦ pullComparison_normalized ℓ E h) K
    (rho_isIso ℓ E f K)
    (rho_isIso ℓ E f' ((L (Profinite.padicIntegersRingObj ℓ E) a).obj K)) hfin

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
  have hred := isIso_map_scalarAmbientExchange_residue ℓ E sq K hfin
  rw [scalarAmbientExchange_eq_integralAmbient,
    CondensedRing.quotient_ambient_eq,
    condensedAmbientExchange_eq_baseChangeMap] at hred
  unfold F L at hred
  have hmap : IsIso ((residueFieldModuleSheaf C ℓ E).mapDerivedCategory.map
      ((D (Profinite.padicIntegersRingObjToResidueField ℓ E) C).map
        ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E) sq.toCommSq).app K))) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ hred
  unfold D at hmap
  unfold derivedReduction
  exact hmap

end AlgebraicGeometry.ProEtale.CondensedRing.ResidueProjection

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

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E]
  [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

/-- For a cartesian square `g' ≫ p = p' ≫ g` and a complex `K` of `𝒪_E`-module objects, the
first derived reduction of the base change morphism `Lg^* Rp_* K ⟶ Rp'_* Lg'^* K` is an
isomorphism if the pro-étale base change map with coefficients `𝔽_E` is an isomorphism at the
first derived reduction of `K`. -/
theorem isIso_derivedReduction_map_baseChangeMap_of_isIso_derivedBaseChangeMap
    {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {g : Y' ⟶ Y}
    (hsq : IsPullback g' p' p g)
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X)))
    (h : IsIso ((ProEtale.derivedBaseChangeMap
      (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E)) hsq.toCommSq).app
        ((derivedReduction X ℓ E).obj K))) :
    IsIso ((derivedReduction Y' ℓ E).map
      ((baseChangeMap (Profinite.padicIntegersRingObj ℓ E) hsq.toCommSq).app K)) := by
  have sq : ChosenCartesianSquare g' p' p g :=
    { toCommSq := hsq.toCommSq
      isoPullback := hsq.isoPullback
      hom_fst := hsq.isoPullback_hom_fst
      hom_snd := hsq.isoPullback_hom_snd }
  have hfin := isIso_scalarAmbientExchange_residueField_of_derivedBaseChangeMap sq
    ((QuotientChange.D (Profinite.padicIntegersRingObjToResidueField ℓ E) X).obj K) (by
      unfold QuotientChange.D
      exact h)
  -- the statements of `ResidueProjection` use local instances on `𝒪̲_E`
  have key := ResidueProjection.isIso_derivedReduction_map_baseChangeMap_of_finiteExchange ℓ E
    sq K (by transport_exact hfin)
  transport_exact key

end AlgebraicGeometry.ProEtale.CondensedRing
