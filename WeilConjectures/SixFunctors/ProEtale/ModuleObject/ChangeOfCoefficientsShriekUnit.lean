/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsLowerShriek
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsUpperShriek
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UnitTransportExtendScalars

/-!
# The unit of `Rf_! ⊣ f^!` and change of coefficients

For a coefficient change `Λ ⟶ Λ'` with extensions of scalars `T`, write
`c_! : Rf_! ⋙ T ≅ T ⋙ Rf_!` for the comparison of compactly supported direct images and
`c^! : f^! ⋙ T ⟶ T ⋙ f^!` for the mate of `c_!⁻¹` under the adjunctions `Rf_! ⊣ f^!`. Then
scalar extension of the unit of `Rf_! ⊣ f^!` is the unit over `Λ'`:
`f'^!(c_!(K)) ∘ c^!(Rf_! K) ∘ T(η_K) = η'_{T K}`
(`CategoryTheory.map_unit_comp_mateEquiv_app_comp`). This file records it for

* the comparison `ProEtale.CondensedRing.derivedLowerShriekHomOfCompactification` along an
  arbitrary coefficient change and `ProEtale.CondensedRing.derivedLowerShriekHom` along a flat
  one, on unbounded derived categories, given right adjoints of `Rf_!` and assuming the
  comparison invertible;
* the reduction `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` (read on the étale site) and the coefficient changes
  `𝒪_E ⟶ E`, `E ⟶ F`, `E ⟶ ℚ̄_ℓ` and `𝒪_E ⟶ ℚ̄_ℓ` on bounded constructible complexes, where the
  exchanges for `f^!` are these mates by definition.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

section Unbounded

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] {X Y : Scheme.{u}}
  {UΛ : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) ⥤
    DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))}
  {UΛ' : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ' Y)) ⥤
    DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ' X))}

/-- **Scalar extension of the unit of `Rf_!(c) ⊣ f^!` is the unit**, for a coefficient change
which need not be flat: if the change-of-coefficients map `c_!` for `Rf_!(c)` is an isomorphism
and `c^!` is the mate of its inverse, then `f'^!(c_!(K)) ∘ c^!(Rf_! K) ∘ T(η_K) = η'_{T K}`. -/
theorem map_unit_comp_derivedLowerShriekHomOfCompactification {f : X ⟶ Y}
    (cf : Compactification f) (adj : Rf_!(cf)⟦Λ⟧ ⊣ UΛ) (adj' : Rf_!(cf)⟦Λ'⟧ ⊣ UΛ')
    [IsIso (derivedLowerShriekHomOfCompactification a cf)]
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))) :
    L(Mod.extendScalars (coefficientMap a X)).map (adj.unit.app K) ≫
        (mateEquiv adj adj' (TwoSquare.mk _ _ _ _
          (inv (derivedLowerShriekHomOfCompactification a cf)))).app (Rf_!(cf)⟦Λ⟧.obj K) ≫
        UΛ'.map ((derivedLowerShriekHomOfCompactification a cf).app K) =
      adj'.unit.app (L(Mod.extendScalars (coefficientMap a X)).obj K) :=
  map_unit_comp_mateEquiv_app_comp adj adj' (asIso (derivedLowerShriekHomOfCompactification a cf))
    K

/-- **Scalar extension of the unit of `Rf_! ⊣ f^!` is the unit**, for a flat coefficient change:
if the comparison `c_! : Rf_! ⋙ T ⟶ T ⋙ Rf_!` is an isomorphism and `c^!` is the mate of its
inverse, then `f'^!(c_!(K)) ∘ c^!(Rf_! K) ∘ T(η_K) = η'_{T K}`. -/
theorem map_unit_comp_derivedLowerShriekHom
    [∀ X : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a X))]
    (f : X ⟶ Y) [HasCompactification f] (adj : R(f)_!⟦Λ⟧ ⊣ UΛ) (adj' : R(f)_!⟦Λ'⟧ ⊣ UΛ')
    [IsIso (derivedLowerShriekHom a f)]
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))) :
    L(Mod.extendScalars (coefficientMap a X)).map (adj.unit.app K) ≫
        (mateEquiv adj adj' (TwoSquare.mk _ _ _ _
          (inv (derivedLowerShriekHom a f)))).app (R(f)_!⟦Λ⟧.obj K) ≫
        UΛ'.map ((derivedLowerShriekHom a f).app K) =
      adj'.unit.app (L(Mod.extendScalars (coefficientMap a X)).obj K) :=
  map_unit_comp_mateEquiv_app_comp adj adj' (asIso (derivedLowerShriekHom a f)) K

end Unbounded

section BoundedConstructible

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] (f : X ⟶ Y)

/-- **Scalar extension of the unit of `Rf_! ⊣ f^!` is the unit**, for the reduction
`𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` read on the étale site: `f'^!(c_!(K)) ∘ β(Rf_! K) ∘ red(η_K) = η'_{red K}`, where
`c_!` is the canonical comparison for `Rf_!` and `β` (`etaleReductionUpperShriekIso`) the mate of
`c_!⁻¹`. -/
theorem map_unit_comp_etaleReductionUpperShriekIso (E : Type) [Field E]
    [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
    [FiniteDimensional ℚ_[ℓ] E] (n : ℕ) (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    have := HasCompactification.of_over f
    (etaleReduction ℓ E n X).map
        ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f).unit.app K) ≫
        (mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
          (Etale.rightDerivedUpperShriekAdjunction _ f.left) (TwoSquare.mk _ _ _ _
            (etaleReductionLowerShriekIsoOfCompactification ℓ E n
              (compactificationOverField f)).inv)).app
          ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E f).obj K) ≫
        (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E n) f.left).map
          ((etaleReductionLowerShriekIsoOfCompactification ℓ E n
            (compactificationOverField f)).hom.app K) =
      (Etale.rightDerivedUpperShriekAdjunction _ f.left).unit.app
        ((etaleReduction ℓ E n X).obj K) :=
  have := HasCompactification.of_over f
  map_unit_comp_mateEquiv_app_comp
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
    (Etale.rightDerivedUpperShriekAdjunction _ f.left)
    (etaleReductionLowerShriekIsoOfCompactification ℓ E n (compactificationOverField f)) K

variable (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- **Scalar extension of the unit of `Rf_! ⊣ f^!` is the unit**, for `𝒪_E ⟶ E` on bounded
constructible complexes: `f'^!(c_!(K)) ∘ β(Rf_! K) ∘ T(η_K) = η'_{T K}`, where `c_!` is the
(Shriek) comparison and `β` (`boundedConstructibleUpperShriekExtendScalars`) the mate of
`c_!⁻¹`. -/
theorem map_unit_comp_boundedConstructibleUpperShriekExtendScalars
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalars X.left ℓ E).map
        ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f).unit.app K) ≫
        (mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
          (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
          (TwoSquare.mk _ _ _ _ (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f).inv)).app
          ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val f).obj K) ≫
        (ContinuousMapRingObj.boundedConstructibleUpperShriek ℓ E f).map
          ((boundedConstructibleLowerShriekExtendScalarsIso ℓ E f).hom.app K) =
      (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f).unit.app
        ((boundedConstructibleExtendScalars X.left ℓ E).obj K) :=
  map_unit_comp_mateEquiv_app_comp
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
    (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f) K

/-- **Scalar extension of the unit of `Rf_! ⊣ f^!` is the unit**, for finite subextensions
`E ≤ F` on bounded constructible complexes: `f'^!(c_!(K)) ∘ β(Rf_! K) ∘ T(η_K) = η'_{T K}`, where
`β` (`boundedConstructibleUpperShriekExtendScalarsSubfield`) is the mate of `c_!⁻¹`. -/
theorem map_unit_comp_boundedConstructibleUpperShriekExtendScalarsSubfield
    {F : PadicAlgCl.FiniteIntermediateField ℓ} (h : E ≤ F)
    (K : Dᵇc(X.left)⟦Profinite.continuousMapRingObj E.val⟧) :
    (boundedConstructibleExtendScalarsSubfield X.left ℓ h).map
        ((ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f).unit.app K) ≫
        (mateEquiv (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
          (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ F f)
          (TwoSquare.mk _ _ _ _
            (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h f).inv)).app
          ((ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E f).obj K) ≫
        (ContinuousMapRingObj.boundedConstructibleUpperShriek ℓ F f).map
          ((boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h f).hom.app K) =
      (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ F f).unit.app
        ((boundedConstructibleExtendScalarsSubfield X.left ℓ h).obj K) :=
  map_unit_comp_mateEquiv_app_comp
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ F f)
    (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h f) K

/-- **Scalar extension of the unit of `Rf_! ⊣ f^!` is the unit**, for `E ⟶ ℚ̄_ℓ` on bounded
constructible complexes: `f'^!(c_!(K)) ∘ β(Rf_! K) ∘ T(η_K) = η'_{T K}`, where `β`
(`boundedConstructibleUpperShriekToPadicAlgCl`) is the mate of `c_!⁻¹`. -/
theorem map_unit_comp_boundedConstructibleUpperShriekToPadicAlgCl
    (K : Dᵇc(X.left)⟦Profinite.continuousMapRingObj E.val⟧) :
    (boundedConstructibleToPadicAlgCl X.left ℓ E).map
        ((ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f).unit.app K) ≫
        (mateEquiv (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
          (boundedConstructibleUpperShriekAdjunction ℓ f)
          (TwoSquare.mk _ _ _ _ (boundedConstructibleLowerShriekToPadicAlgClIso ℓ E f).inv)).app
          ((ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E f).obj K) ≫
        (boundedConstructibleUpperShriek ℓ f).map
          ((boundedConstructibleLowerShriekToPadicAlgClIso ℓ E f).hom.app K) =
      (boundedConstructibleUpperShriekAdjunction ℓ f).unit.app
        ((boundedConstructibleToPadicAlgCl X.left ℓ E).obj K) :=
  map_unit_comp_mateEquiv_app_comp
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
    (boundedConstructibleUpperShriekAdjunction ℓ f)
    (boundedConstructibleLowerShriekToPadicAlgClIso ℓ E f) K

/-- **Scalar extension of the unit of `Rf_! ⊣ f^!` is the unit**, for the composite
`𝒪_E ⟶ E ⟶ ℚ̄_ℓ` on bounded constructible complexes: `f'^!(c_!(K)) ∘ β(Rf_! K) ∘ T(η_K) = η'_{T K}`,
where `c_!` is the inverse of `boundedConstructibleLowerShriekIntegersToPadicAlgClIso` and `β`
(`boundedConstructibleUpperShriekIntegersToPadicAlgCl`) the mate of `c_!⁻¹`. -/
theorem map_unit_comp_boundedConstructibleUpperShriekIntegersToPadicAlgCl
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalars X.left ℓ E ⋙
        boundedConstructibleToPadicAlgCl X.left ℓ E).map
        ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f).unit.app K) ≫
        (mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
          (boundedConstructibleUpperShriekAdjunction ℓ f) (TwoSquare.mk _ _ _ _
            (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E f).hom)).app
          ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val f).obj K) ≫
        (boundedConstructibleUpperShriek ℓ f).map
          ((boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E f).inv.app K) =
      (boundedConstructibleUpperShriekAdjunction ℓ f).unit.app
        ((boundedConstructibleExtendScalars X.left ℓ E ⋙
          boundedConstructibleToPadicAlgCl X.left ℓ E).obj K) :=
  map_unit_comp_mateEquiv_app_comp
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (boundedConstructibleUpperShriekAdjunction ℓ f)
    (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E f).symm K

end BoundedConstructible

end AlgebraicGeometry.ProEtale.CondensedRing
