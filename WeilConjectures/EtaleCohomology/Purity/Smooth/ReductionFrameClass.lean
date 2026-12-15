/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistZero
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionLocalizationBoundary
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionMonoidalSupported
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistDerivedPullback

/-!
# The frame classes under the reduction of coefficients

Let `ρ : Λ →+* Λ'` be a surjective morphism of finite coefficient rings of characteristics
`n = n' d` and `n'` with principal kernel (the reduction `𝒪_E/ℓⁿ⁺² → 𝒪_E/ℓⁿ⁺¹`, `d = ℓ`), `Ψ`
the derived extension of scalars as a change of coefficients with supports with Tate shift
datum `τ` (`AlgebraicGeometry.Etale.reductionSupportedCoefficientChange`), and `Λ(1)` the Tate
twist `μₙ ⊗ Λ`.

The Kummer boundaries `∂κ(f) ∈ H²_{V(f)}(U, Λ(1))` are carried to the Kummer boundaries over
`Λ'`
(`AlgebraicGeometry.Etale.reductionSupportedCoefficientChange_mapSupportedClass_kummerBoundary`)
as soon as the degree-one component of `τ` is `Ψ(Λ_U(1)[2]) ≅ (Ψ Λ_U(1))[2] ≅ Λ'_U(1)[2]` for
the identification `Ψ Λ_U(1) ≅ Λ'_U(1)` of the Tate twists
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`). The identification `Ψ Λ_X ≅ Λ'_X`
of `Ψ` is the unit comparison of the monoidal functor `Ψ`
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexIso_eq`), which is the transpose of
the change of coefficients `Λ ⊗ ℤ ⟶ Λ' ⊗ ℤ`
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexKummerMap_eq`).

If moreover `Ψ` carries the unit class and the cup products with supports to those over `Λ'`,
it preserves the Kummer boundaries
(`AlgebraicGeometry.Etale.reductionSupportedCoefficientChange_preservesKummerBoundaries`), hence
the frame classes
(`SupportedCoefficientChange.PreservesKummerBoundaries.mapSupportedClass_frameClass`). For the
Tate shift datum `AlgebraicGeometry.Etale.reductionTateShiftData` only the compatibility with the
cup products with supports remains
(`reductionSupportedCoefficientChange_reductionTateShiftData_preservesKummerBoundaries`).

## Implementation details

`Ψ` carries the Kummer classes to the Kummer classes through the transposes of the
`d`-th power map `μₙ ⟶ μ_{n'}` (`AlgebraicGeometry.Etale.derivedExtendScalars_map_kummerClassOf`),
which is the identification of the Tate twists
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateTwistObjectOneKummerMap_eq`), and it commutes
with the localization boundaries
(`Etale.reductionSupportedCoefficientChange_mapSupportedClass_localizationBoundaryClass`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

attribute [local instance] derivedExtendScalarsCommShift HasInvertibleExponent.opens

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] [Finite Λ] [Finite Λ'] {ρ : Λ →+* Λ'}
  {a : Λ} (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a})
  [NeZero (ringChar Λ)] [NeZero (ringChar Λ')]
  (τ : DerivedExtendScalarsTateShiftData Λ Λ' hρ ha)

/-- **The reduction of coefficients carries the Kummer classes to the Kummer classes**, through
the identifications `Ψ Λ_X ≅ Λ'_X` and `Ψ(Λ_X(1)[1]) ≅ (Ψ Λ_X(1))[1] ≅ Λ'_X(1)[1]`. -/
theorem reductionSupportedCoefficientChange_map_kummerClass (X : Scheme.{u})
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X]
    (v : Γ(X, ⊤)ˣ) :
    ((reductionSupportedCoefficientChange hρ ha τ).functor X).map (kummerClass Λ v) ≫
        (((derivedExtendScalars hρ ha X).commShiftIso (1 : ℤ)).app _ ≪≫
          (shiftFunctor _ (1 : ℤ)).mapIso (derivedExtendScalarsTateObjectIso hρ ha X 1)).hom =
      ((reductionSupportedCoefficientChange hρ ha τ).constantComplexIso X).hom ≫
        kummerClass Λ' v := by
  have h := derivedExtendScalars_map_kummerClassOf hρ ha X (ringChar_eq_mul_div_of_ringHom ρ) v
  rw [derivedExtendScalarsTateTwistObjectOneKummerMap_eq,
    derivedExtendScalarsConstantComplexKummerMap_eq,
    ← derivedExtendScalarsConstantComplexIso_eq] at h
  exact h

/-- **The reduction of coefficients carries the Kummer boundaries to the Kummer boundaries**
`∂κ(f) ∈ H²_{V(f)}(U, Λ(1))`, provided the degree-one component of the Tate shift datum `τ` at
`U` is `Ψ(Λ_U(1)[2]) ≅ (Ψ Λ_U(1))[2] ≅ Λ'_U(1)[2]`. -/
theorem reductionSupportedCoefficientChange_mapSupportedClass_kummerBoundary
    {U : Scheme.{u}} [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] (f : Γ(U, ⊤))
    (hτ : (τ.iso U 1).hom =
      ((derivedExtendScalars hρ ha U).commShiftIso (2 * 1 : ℤ)).hom.app _ ≫
        (derivedExtendScalarsTateObjectIso hρ ha U 1).hom⟦(2 * 1 : ℤ)⟧') :
    (reductionSupportedCoefficientChange hρ ha τ).mapSupportedClass _
        ((reductionSupportedCoefficientChange hρ ha τ).tateShiftIso U 1)
        (shiftSupportedClass Λ _ 2 (kummerBoundary Λ f)) =
      shiftSupportedClass Λ' _ 2 (kummerBoundary Λ' f) :=
  (reductionSupportedCoefficientChange hρ ha τ).mapSupportedClass_kummerBoundary
    (fun X _ _ ↦ ((derivedExtendScalars hρ ha X).commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (derivedExtendScalarsTateObjectIso hρ ha X 1))
    (fun X _ _ v ↦ reductionSupportedCoefficientChange_map_kummerClass hρ ha τ X v) f
    (reductionSupportedCoefficientChange_mapSupportedClass_localizationBoundaryClass hρ ha f τ
      (fun X _ _ ↦ derivedExtendScalarsTateObjectIso hρ ha X 1) hτ
      (derivedExtendScalarsTateObjectIso_one_hom_pullback hρ ha (U.basicOpen f).ι))

/-- **The reduction of coefficients carries the unit class to the unit class**
`Λ_U ≅ Λ_U(0)[0]`, provided the weight-zero component of its Tate shift datum `τ` is
`Ψ(Λ_U(0)[0]) ≅ (Ψ Λ_U(0))[0] ≅ Λ'_U(0)[0]`. -/
theorem reductionSupportedCoefficientChange_map_unitClass (U : Scheme.{u})
    [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U]
    (hτ : (τ.iso U 0).hom =
      ((derivedExtendScalars hρ ha U).commShiftIso (2 * 0 : ℤ)).hom.app _ ≫
        (derivedExtendScalarsTateObjectIso hρ ha U 0).hom⟦(2 * 0 : ℤ)⟧') :
    ((reductionSupportedCoefficientChange hρ ha τ).functor U).map
        ((HasTateTwist.twistObjectZeroIso (Λ := Λ) U).inv ≫
          (shiftFunctorZero' _ (2 * (0 : ℤ)) (by simp)).inv.app _) ≫
        ((reductionSupportedCoefficientChange hρ ha τ).tateShiftIso U 0).hom =
      ((reductionSupportedCoefficientChange hρ ha τ).constantComplexIso U).hom ≫
        (HasTateTwist.twistObjectZeroIso (Λ := Λ') U).inv ≫
          (shiftFunctorZero' _ (2 * (0 : ℤ)) (by simp)).inv.app _ := by
  have hz := Functor.commShiftIso_zero' (derivedExtendScalars hρ ha U) ℤ (2 * 0 : ℤ) (by simp)
  have hT := derivedExtendScalarsTateObjectIso_zero_hom U hρ ha
  have hn := (shiftFunctorZero' (DerivedCategory (Sheaf U.smallEtaleTopology
    (ModuleCat.{u + 1} Λ'))) (2 * (0 : ℤ)) (by simp)).inv.naturality
      (derivedExtendScalarsTateObjectIso hρ ha U 0).hom
  change (derivedExtendScalars hρ ha U).map _ ≫ (τ.iso U 0).hom =
    (derivedExtendScalarsConstantComplexIso hρ ha U).hom ≫ _
  rw [hτ, hz, derivedExtendScalarsConstantComplexIso_eq]
  simp only [Functor.id_map] at hn
  simp only [Functor.CommShift.isoZero'_hom_app, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (derivedExtendScalars hρ ha U)
      ((shiftFunctorZero' _ (2 * (0 : ℤ)) _).inv.app _)]
  erw [Iso.inv_hom_id_app]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← hn]
  rw [hT]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- **The reduction of coefficients preserves the Kummer boundaries**, hence carries frame classes
to frame classes
(`SupportedCoefficientChange.PreservesKummerBoundaries.mapSupportedClass_frameClass`), provided
* `hτ`: its Tate shift datum `τ` is `Ψ(Λ_U(m)[2m]) ≅ (Ψ Λ_U(m))[2m] ≅ Λ'_U(m)[2m]`
  (`AlgebraicGeometry.Etale.derivedExtendScalarsTateShiftIso`) in weights `0` and `1`;
* `hcup`: it commutes with the cup products with supports. -/
theorem reductionSupportedCoefficientChange_preservesKummerBoundaries
    (hτ : ∀ (U : Scheme.{u}) [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] (m : ℤ)
      (_ : m = 0 ∨ m = 1), (τ.iso U m).hom =
        ((derivedExtendScalars hρ ha U).commShiftIso (2 * m)).hom.app _ ≫
          (derivedExtendScalarsTateObjectIso hρ ha U m).hom⟦2 * m⟧')
    (hcup : ∀ {U Z₁ Z₂ Z : Scheme.{u}} [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U]
      (i₁ : Z₁ ⟶ U) (i₂ : Z₂ ⟶ U) (i : Z ⟶ U) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
      [IsClosedImmersion i] (h : Set.range i.base = Set.range i₁.base ∩ Set.range i₂.base)
      (m m' : ℤ)
      (α : constantComplex Λ U ⟶ (R(i₁)_![ModuleCat.{u + 1} Λ]).obj
        ((R(i₁)^![Λ]).obj ((tateObject Λ U m)⟦2 * m⟧)))
      (β : constantComplex Λ U ⟶ (R(i₂)_![ModuleCat.{u + 1} Λ]).obj
        ((R(i₂)^![Λ]).obj ((tateObject Λ U m')⟦2 * m'⟧))),
      (reductionSupportedCoefficientChange hρ ha τ).mapSupportedClass i
          ((reductionSupportedCoefficientChange hρ ha τ).tateShiftIso U (m + m'))
          (cupWithSupportsTateObject Λ i₁ i₂ i h α β) =
        cupWithSupportsTateObject Λ' i₁ i₂ i h
          ((reductionSupportedCoefficientChange hρ ha τ).mapSupportedClass i₁
            ((reductionSupportedCoefficientChange hρ ha τ).tateShiftIso U m) α)
          ((reductionSupportedCoefficientChange hρ ha τ).mapSupportedClass i₂
            ((reductionSupportedCoefficientChange hρ ha τ).tateShiftIso U m') β)) :
    (reductionSupportedCoefficientChange hρ ha τ).PreservesKummerBoundaries where
  map_unitClass U _ _ :=
    reductionSupportedCoefficientChange_map_unitClass hρ ha τ U (hτ U 0 (.inl rfl))
  mapSupportedClass_kummerBoundary {U} _ _ f :=
    reductionSupportedCoefficientChange_mapSupportedClass_kummerBoundary hρ ha τ f
      (hτ U 1 (.inr rfl))
  mapSupportedClass_cupWithSupportsTateObject i₁ i₂ i _ _ _ h m m' α β :=
    hcup i₁ i₂ i h m m' α β

/-- **The reduction of coefficients with its Tate shift datum pulled back from `Spec ℤ[1/n]`
(`AlgebraicGeometry.Etale.reductionTateShiftData`) preserves the Kummer boundaries** as soon as
it commutes with the cup products with supports. -/
theorem reductionSupportedCoefficientChange_reductionTateShiftData_preservesKummerBoundaries
    (hcup : ∀ {U Z₁ Z₂ Z : Scheme.{u}} [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U]
      (i₁ : Z₁ ⟶ U) (i₂ : Z₂ ⟶ U) (i : Z ⟶ U) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
      [IsClosedImmersion i] (h : Set.range i.base = Set.range i₁.base ∩ Set.range i₂.base)
      (m m' : ℤ)
      (α : constantComplex Λ U ⟶ (R(i₁)_![ModuleCat.{u + 1} Λ]).obj
        ((R(i₁)^![Λ]).obj ((tateObject Λ U m)⟦2 * m⟧)))
      (β : constantComplex Λ U ⟶ (R(i₂)_![ModuleCat.{u + 1} Λ]).obj
        ((R(i₂)^![Λ]).obj ((tateObject Λ U m')⟦2 * m'⟧))),
      (reductionSupportedCoefficientChange hρ ha (reductionTateShiftData hρ ha)).mapSupportedClass
          i ((reductionSupportedCoefficientChange hρ ha
            (reductionTateShiftData hρ ha)).tateShiftIso U (m + m'))
          (cupWithSupportsTateObject Λ i₁ i₂ i h α β) =
        cupWithSupportsTateObject Λ' i₁ i₂ i h
          ((reductionSupportedCoefficientChange hρ ha
            (reductionTateShiftData hρ ha)).mapSupportedClass i₁
            ((reductionSupportedCoefficientChange hρ ha
              (reductionTateShiftData hρ ha)).tateShiftIso U m) α)
          ((reductionSupportedCoefficientChange hρ ha
            (reductionTateShiftData hρ ha)).mapSupportedClass i₂
            ((reductionSupportedCoefficientChange hρ ha
              (reductionTateShiftData hρ ha)).tateShiftIso U m') β)) :
    (reductionSupportedCoefficientChange hρ ha
      (reductionTateShiftData hρ ha)).PreservesKummerBoundaries :=
  reductionSupportedCoefficientChange_preservesKummerBoundaries hρ ha _
    (fun U _ _ m _ ↦ reductionTateShiftData_iso_hom_eq hρ ha U m) hcup

end AlgebraicGeometry.Etale
