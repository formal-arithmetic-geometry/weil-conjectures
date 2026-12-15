/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsEllAdic
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsFinite

/-!
# Composite coefficient maps through a finite ring

The coefficient maps of the change-of-coefficients formalism are the `ℓ`-adic ones
(`ProEtale.CondensedRing.ellAdicCoefficientChange`), the maps of finite discrete rings and the
continuous maps `𝒪_E → A` to finite discrete rings. In a finite composite of such maps, a finite
ring can only be reached from some `𝒪_F`, and only maps of finite rings follow it. A composite
of maps of finite rings is a map of finite rings, and a continuous map `𝒪_F → A` followed by a
map of finite rings is again continuous. So a composite which involves a finite ring is either a
map of finite rings (`isIso_derivedUpperStarExtendScalarsPushHom_app_finiteCoefficient`) or a
composite `Λ ⟶ 𝒪̲_F` of `ℓ`-adic coefficient changes followed by a map `𝒪̲_F ⟶ A̲` induced by a
continuous ring homomorphism. This file proves (Push) and (Shriek) in the second case:

* `isIso_derivedUpperStarExtendScalarsPushHom_app_ellAdicComp_padicIntegersToFinite`
* `isIso_derivedLowerShriekHomOfCompactification_app_ellAdicComp_padicIntegersToFinite`

The `ℓ`-adic part preserves bounded constructible complexes
(`ellAdicCoefficientChangeComposite.boundedConstructible_extendScalars`), so the two
comparisons compose (`isIso_derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable {ℓ : ℕ} [Fact ℓ.Prime] {Λ : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})}
  {F : PadicAlgCl.FiniteIntermediateField ℓ}
  (a : Λ ⟶ CommMon.mk (Profinite.padicIntegersRingObj.{u} ℓ F.val))
  {A : Type} [TopologicalSpace A] [CommRing A] [IsTopologicalRing A] [DiscreteTopology A]
  [Finite A] (n : ℕ) [NeZero n] (ψ : PadicAlgCl.integersModPow ℓ F.val n →+* A)
  (b : Profinite.padicIntegersRingObj.{u} ℓ F.val ⟶ Profinite.continuousMapRingObj A)
  [IsMonHom b]
  (hb : (Profinite.padicIntegersRingObjToIntegersModPow.{u} ℓ F.val n :
      Profinite.padicIntegersRingObj ℓ F.val ⟶
        Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ F.val n)) ≫
      Profinite.continuousMapRingObjMap ψ continuous_of_discreteTopology = b)
  (c : Λ.X ⟶ Profinite.continuousMapRingObj A) [IsMonHom c] (hc : ofCommMonHom a ≫ b = c)

include hb hc in
/-- **(Push) for a composite coefficient map through a finite ring.** Let `f : X ⟶ Y` be a
morphism of schemes of finite type over a field `k`, `a : Λ ⟶ 𝒪̲_F` a composite of `ℓ`-adic
coefficient changes and `b : 𝒪̲_F ⟶ A̲` a morphism to a finite discrete ring factoring as the
reduction `𝒪̲_F ⟶ (𝒪_F ⧸ ℓⁿ)̲` followed by the map induced by `ψ : 𝒪_F ⧸ ℓⁿ →+* A`. For every
bounded constructible `K`, the comparison `(Rf_* K)_A ⟶ Rf_*(K_A)` for `c = a ≫ b` is an
isomorphism. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app_ellAdicComp_padicIntegersToFinite
    (ha : ellAdicCoefficientChangeComposite ℓ a) {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (aX : X ⟶ Spec (.of k)) (aY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType aX]
    [QuasiCompact aX] [LocallyOfFiniteType aY] [QuasiCompact aY] (hf : f ≫ aY = aX)
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ.X X))}
    (hK : boundedConstructible _ K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom c f).app K) := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType aX
  have : QuasiSeparated f := QuasiSeparated.of_quasiSeparatedSpace f
  have := ha.isIso_derivedUpperStarExtendScalarsPushHom_app f K hK
  have := isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegersToFinite f aX aY hf n ψ b hb
    (ha.boundedConstructible_extendScalars K hK)
  exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp _ b c f hc K

include hb hc in
/-- **(Shriek) for a composite coefficient map through a finite ring.** Let `Y` be a scheme of
finite type over a field `k`, `c` a compactification `X ⟶[i] Z ⟶[g] Y` of `f : X ⟶ Y`,
`a : Λ ⟶ 𝒪̲_F` a composite of `ℓ`-adic coefficient changes and `b : 𝒪̲_F ⟶ A̲` a morphism to a
finite discrete ring factoring as the reduction `𝒪̲_F ⟶ (𝒪_F ⧸ ℓⁿ)̲` followed by the map induced by
`ψ : 𝒪_F ⧸ ℓⁿ →+* A`. For every bounded constructible `K`, the comparison
`(Rf_! K)_A ⟶ Rf_!(K_A)` for `a ≫ b` is an isomorphism: it is (Push) for `g` at `i_! K`. -/
theorem isIso_derivedLowerShriekHomOfCompactification_app_ellAdicComp_padicIntegersToFinite
    (ha : ellAdicCoefficientChangeComposite ℓ a) {k : Type u} [Field k] {X Y : Scheme.{u}}
    {f : X ⟶ Y} (e : Compactification f) (aY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType aY]
    [QuasiCompact aY]
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ.X X))}
    (hK : boundedConstructible _ K) :
    IsIso ((derivedLowerShriekHomOfCompactification c e).app K) := by
  have : IsNoetherian e.Z := isNoetherian_of_locallyOfFiniteType (e.g ≫ aY)
  have h := isIso_derivedUpperStarExtendScalarsPushHom_app_ellAdicComp_padicIntegersToFinite a n ψ
    b hb c hc ha e.g (e.g ≫ aY) aY rfl
    (boundedConstructible_openImmersionLowerShriek_obj_of_noetherianSpace _ e.i hK)
  simp only [derivedLowerShriekHomOfCompactification, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id]
  exact IsIso.comp_isIso' h inferInstance

end AlgebraicGeometry.ProEtale.CondensedRing
