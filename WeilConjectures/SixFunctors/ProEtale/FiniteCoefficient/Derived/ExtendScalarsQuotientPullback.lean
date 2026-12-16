/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotient
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.RestrictScalars

/-!
# The derived extension of scalars of pro-étale sheaves and the derived pullback

Let `φ : Λ →+* Λ'` be a surjective morphism of rings with principal kernel and `Ψ` the derived
extension of scalars of pro-étale sheaves along `φ`, left adjoint to the restriction of scalars
`Res`. For a morphism of schemes `g : Z ⟶ Y`, the comparison `Ψ(Lg^* K) ⟶ Lg^*(Ψ K)`
(`AlgebraicGeometry.ProEtale.derivedExtendScalarsPullbackMap`) is the transpose, under `Ψ ⊣ Res`,
of the commutation `Res ⋙ Lg^* ≅ Lg^* ⋙ Res`
(`AlgebraicGeometry.ProEtale.leftDerivedUpperStarRestrictScalarsIso`).

This is the pro-étale counterpart of `AlgebraicGeometry.Etale.derivedExtendScalarsPullbackMap`.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {φ : Λ →+* Λ'}
  (hφ : Function.Surjective φ) {a : Λ} (ha : RingHom.ker φ = Ideal.span {a})
  {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- The comparison `Ψ_Z(Lg^* K) ⟶ Lg^*(Ψ_Y K)` of the derived extension of scalars of pro-étale
sheaves with the derived pullback: the transpose, under `Ψ ⊣ Res`, of the commutation
`Res ⋙ Lg^* ≅ Lg^* ⋙ Res` (`AlgebraicGeometry.ProEtale.leftDerivedUpperStarRestrictScalarsIso`).
-/
noncomputable def derivedExtendScalarsPullbackMap :
    L(upperStar (ModuleCat.{u + 1} Λ) g) ⋙ derivedExtendScalars hφ ha Z ⟶
      derivedExtendScalars hφ ha Y ⋙ L(upperStar (ModuleCat.{u + 1} Λ') g) :=
  (mateEquiv (derivedExtendScalarsAdjunction hφ ha Y)
    (derivedExtendScalarsAdjunction hφ ha Z)).symm
      (leftDerivedUpperStarRestrictScalarsIso φ g).hom

/-- The defining property of `derivedExtendScalarsPullbackMap`: its transpose is
`Lg^*(K ⟶ Res Ψ K) ≫ (Lg^* Res ≅ Res Lg^*)`. -/
@[reassoc]
lemma unit_app_comp_map_derivedExtendScalarsPullbackMap_app
    (K : DerivedCategory (Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} Λ))) :
    (derivedExtendScalarsAdjunction hφ ha Z).unit.app
        ((L(upperStar (ModuleCat.{u + 1} Λ) g)).obj K) ≫
      (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology Z) φ).map
        ((derivedExtendScalarsPullbackMap hφ ha g).app K) =
    (L(upperStar (ModuleCat.{u + 1} Λ) g)).map
        ((derivedExtendScalarsAdjunction hφ ha Y).unit.app K) ≫
      (leftDerivedUpperStarRestrictScalarsIso φ g).hom.app _ :=
  (unit_mateEquiv_symm (derivedExtendScalarsAdjunction hφ ha Y)
    (derivedExtendScalarsAdjunction hφ ha Z) (leftDerivedUpperStarRestrictScalarsIso φ g).hom
    K).symm

end AlgebraicGeometry.ProEtale
