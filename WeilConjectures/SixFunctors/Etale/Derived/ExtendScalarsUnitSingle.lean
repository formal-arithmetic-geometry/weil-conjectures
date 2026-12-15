/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.DerivedAdjunctionSingleFlat
public import WeilConjectures.SixFunctors.Etale.Derived.ReductionHom

/-!
# The unit of the derived extension of scalars on a flat sheaf placed in degree zero

Let `ρ : Λ →+* Λ'` be a surjective morphism of commutative rings with principal kernel and
`Ψ = - ⊗ᴸ_Λ Λ' ⊣ Res` the derived extension and restriction of scalars of étale sheaves. On a flat
sheaf `F` placed in degree zero, the unit `F[0] ⟶ Res Ψ(F[0])` is the unit `F ⟶ Res(Λ' ⊗_Λ F)`
of sheaves placed in degree zero, through `Ψ(F[0]) ≅ (Λ' ⊗_Λ F)[0]`
(`CategoryTheory.Functor.leftDerivedFunctorSingleFunctorIsoOfFlat`)
(`AlgebraicGeometry.Etale.derivedExtendScalarsAdjunction_unit_app_singleFunctor`).

## Implementation details

The essential smallness of the small étale site and the countable coproducts of its sheaves of
modules are recorded as local instances: instance search does not find the former in the presence
of the imports of this file, and times out on the latter.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Etale

/-- The small étale site of a scheme is essentially small. -/
local instance instEssentiallySmallEtale_extendScalarsUnitSingle
    (X : Scheme.{u}) : EssentiallySmall.{u + 1} X.Etale :=
  have : LocallySmall.{u + 1} X.Etale :=
    @locallySmall_of_univLE X.Etale _ (@univLE_of_max.{u, u + 1} UnivLE.self)
  essentiallySmall_of_small_of_locallySmall _

/-- Sheaves of modules on the small étale site have countable coproducts. -/
local instance instHasCountableCoproductsSheaf_extendScalarsUnitSingle
    (X : Scheme.{u}) (Λ : Type (u + 1)) [CommRing Λ] :
    HasCountableCoproducts (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  ⟨fun _ _ ↦ (inferInstance : HasColimitsOfSize.{0, 0} (Sheaf X.smallEtaleTopology
    (ModuleCat.{u + 1} Λ))).has_colimits_of_shape _⟩

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'}
  (hρ : Function.Surjective ρ) {a : Λ} (ha : RingHom.ker ρ = Ideal.span {a}) (X : Scheme.{u})

/-- **The unit of `Ψ ⊣ Res` on a flat sheaf placed in degree zero** is the unit
`F ⟶ Res(Λ' ⊗_Λ F)` of sheaves placed in degree zero. -/
lemma derivedExtendScalarsAdjunction_unit_app_singleFunctor
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (hF : ObjectProperty.flat F) :
    haveI := preservesKFlatQuasiIso_extendScalars hρ ha X
    (derivedExtendScalarsAdjunction hρ ha X).unit.app ((DerivedCategory.singleFunctor _ 0).obj F) ≫
      (Sheaf.derivedRestrictScalars X.smallEtaleTopology ρ).map
        ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
          hF).hom ≫
      ((Sheaf.restrictScalars X.smallEtaleTopology ρ).mapDerivedCategorySingleFunctor 0).hom.app
        ((Sheaf.extendScalars X.smallEtaleTopology ρ).obj F) =
    (DerivedCategory.singleFunctor _ 0).map
      ((Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).unit.app F) :=
  haveI := preservesKFlatQuasiIso_extendScalars hρ ha X
  Adjunction.derivedAdjunction_ofNatIsoRight_unit_app_singleFunctor
    (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ) hF

end AlgebraicGeometry.Etale
