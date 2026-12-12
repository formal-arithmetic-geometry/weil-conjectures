/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateShiftData
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeShift
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientShift

/-!
# The commutation of the reduction of coefficients with the derived pullback commutes with shifts

Let `ρ : Λ →+* Λ'` be a surjective morphism of commutative rings with principal kernel and
`Ψ = - ⊗ᴸ_Λ Λ'` the derived extension of scalars of étale sheaves
(`AlgebraicGeometry.Etale.derivedExtendScalars`), with the shift structure inherited, as a left
adjoint, from the derived restriction of scalars. Its commutation `Le^* ⋙ Ψ ⟶ Ψ ⋙ Le^*` with
the derived pullback (`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackMap`) commutes with
the shifts (`AlgebraicGeometry.Etale.commShift_derivedExtendScalarsPullbackMap`): it is the mate
of the commutation `Res ⋙ Le^* ≅ Le^* ⋙ Res`, which is induced by an isomorphism of exact
functors on sheaves.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ')

/-- The commutation `Res ⋙ Le^* ≅ Le^* ⋙ Res` of the derived restriction of scalars with the
derived pullback commutes with the shifts. -/
instance commShift_leftDerivedUpperStarRestrictScalarsIso_hom {U X : Scheme.{u}} (e : U ⟶ X) :
    NatTrans.CommShift (leftDerivedUpperStarRestrictScalarsIso ρ e).hom ℤ := by
  have : NatTrans.CommShift
      (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ') e).symm.hom ℤ :=
    NatTrans.CommShift.of_iso_inv _ ℤ
  dsimp only [leftDerivedUpperStarRestrictScalarsIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.mapDerivedCategorySquareIso]
  infer_instance

variable {ρ} (hρ : Function.Surjective ρ) {a : Λ} (ha : RingHom.ker ρ = Ideal.span {a})

attribute [local instance] derivedExtendScalarsCommShift

/-- **The commutation `Le^* ⋙ Ψ ⟶ Ψ ⋙ Le^*` of the reduction of coefficients with the derived
pullback commutes with the shifts**: it is the mate of `Res ⋙ Le^* ≅ Le^* ⋙ Res`, and the
adjunctions `Ψ ⊣ Res` commute with the shifts. -/
instance commShift_derivedExtendScalarsPullbackMap {U X : Scheme.{u}} (e : U ⟶ X) :
    NatTrans.CommShift (derivedExtendScalarsPullbackMap hρ ha e) ℤ :=
  NatTrans.CommShift.mateEquiv_symm _ _ _

end Etale

end AlgebraicGeometry
