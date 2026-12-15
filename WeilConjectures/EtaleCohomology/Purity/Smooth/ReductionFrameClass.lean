/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistZero
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionLocalizationBoundary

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
as soon as
* the identification `Ψ Λ_X ≅ Λ'_X` of `Ψ` is the unit comparison of the monoidal functor `Ψ`
  (`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexEtaIso`), which is the transpose
  of the change of coefficients `Λ ⊗ ℤ ⟶ Λ' ⊗ ℤ`
  (`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexKummerMap_eq`);
* the degree-one component of `τ` is `Ψ(Λ_U(1)[2]) ≅ (Ψ Λ_U(1))[2] ≅ Λ'_U(1)[2]` for the
  identification `Ψ Λ_U(1) ≅ Λ'_U(1)` of the Tate twists
  (`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`), and the latter is compatible
  with the restriction to `U_f`.

If moreover `Ψ` carries the unit class and the cup products with supports to those over `Λ'`,
it preserves the Kummer boundaries
(`AlgebraicGeometry.Etale.reductionSupportedCoefficientChange_preservesKummerBoundaries`), hence
the frame classes
(`SupportedCoefficientChange.PreservesKummerBoundaries.mapSupportedClass_frameClass`).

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
the identifications `Ψ Λ_X ≅ Λ'_X` and `Ψ(Λ_X(1)[1]) ≅ (Ψ Λ_X(1))[1] ≅ Λ'_X(1)[1]`, provided the
former is the unit comparison of the monoidal functor `Ψ`. -/
theorem reductionSupportedCoefficientChange_map_kummerClass (X : Scheme.{u})
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X]
    (hc : derivedExtendScalarsConstantComplexIso hρ ha X =
      derivedExtendScalarsConstantComplexEtaIso hρ ha X) (v : Γ(X, ⊤)ˣ) :
    ((reductionSupportedCoefficientChange hρ ha τ).functor X).map (kummerClass Λ v) ≫
        (((derivedExtendScalars hρ ha X).commShiftIso (1 : ℤ)).app _ ≪≫
          (shiftFunctor _ (1 : ℤ)).mapIso (derivedExtendScalarsTateObjectIso hρ ha X 1)).hom =
      ((reductionSupportedCoefficientChange hρ ha τ).constantComplexIso X).hom ≫
        kummerClass Λ' v := by
  have h := derivedExtendScalars_map_kummerClassOf hρ ha X (ringChar_eq_mul_div_of_ringHom ρ) v
  rw [derivedExtendScalarsTateTwistObjectOneKummerMap_eq,
    derivedExtendScalarsConstantComplexKummerMap_eq, ← hc] at h
  exact h

/-- **The reduction of coefficients carries the Kummer boundaries to the Kummer boundaries**
`∂κ(f) ∈ H²_{V(f)}(U, Λ(1))`, provided
* `hc`: its identifications `Ψ Λ_X ≅ Λ'_X` are the unit comparisons of the monoidal functor `Ψ`;
* `hτ`: the degree-one component of the Tate shift datum `τ` at `U` is
  `Ψ(Λ_U(1)[2]) ≅ (Ψ Λ_U(1))[2] ≅ Λ'_U(1)[2]`;
* `hσ`: the identification `Ψ Λ_U(1) ≅ Λ'_U(1)` is compatible with the restriction to `U_f`. -/
theorem reductionSupportedCoefficientChange_mapSupportedClass_kummerBoundary
    (hc : ∀ (X : Scheme.{u}) [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X],
      derivedExtendScalarsConstantComplexIso hρ ha X =
        derivedExtendScalarsConstantComplexEtaIso hρ ha X)
    {U : Scheme.{u}} [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] (f : Γ(U, ⊤))
    (hτ : (τ.iso U 1).hom =
      ((derivedExtendScalars hρ ha U).commShiftIso (2 * 1 : ℤ)).hom.app _ ≫
        (derivedExtendScalarsTateObjectIso hρ ha U 1).hom⟦(2 * 1 : ℤ)⟧')
    (hσ : (derivedExtendScalars hρ ha (U.basicOpen f)).map
        (leftDerivedUpperStarTateObjectIso (Λ := Λ) (U.basicOpen f).ι 1).hom ≫
          (derivedExtendScalarsTateObjectIso hρ ha (U.basicOpen f) 1).hom =
      (derivedExtendScalarsPullbackIso hρ ha (U.basicOpen f).ι).hom.app _ ≫
        (L(((U.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ'])).map
          (derivedExtendScalarsTateObjectIso hρ ha U 1).hom ≫
          (leftDerivedUpperStarTateObjectIso (Λ := Λ') (U.basicOpen f).ι 1).hom) :
    (reductionSupportedCoefficientChange hρ ha τ).mapSupportedClass _
        ((reductionSupportedCoefficientChange hρ ha τ).tateShiftIso U 1)
        (shiftSupportedClass Λ _ 2 (kummerBoundary Λ f)) =
      shiftSupportedClass Λ' _ 2 (kummerBoundary Λ' f) :=
  (reductionSupportedCoefficientChange hρ ha τ).mapSupportedClass_kummerBoundary
    (fun X _ _ ↦ ((derivedExtendScalars hρ ha X).commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (derivedExtendScalarsTateObjectIso hρ ha X 1))
    (fun X _ _ v ↦ reductionSupportedCoefficientChange_map_kummerClass hρ ha τ X (hc X) v) f
    (reductionSupportedCoefficientChange_mapSupportedClass_localizationBoundaryClass hρ ha f τ
      (fun X _ _ ↦ derivedExtendScalarsTateObjectIso hρ ha X 1) hτ hσ)


/-- **The reduction of coefficients carries the unit class to the unit class**
`Λ_U ≅ Λ_U(0)[0]`, provided its identification `Ψ Λ_U ≅ Λ'_U` is the unit comparison of the
monoidal functor `Ψ` and the weight-zero component of its Tate shift datum `τ` is
`Ψ(Λ_U(0)[0]) ≅ (Ψ Λ_U(0))[0] ≅ Λ'_U(0)[0]`. -/
theorem reductionSupportedCoefficientChange_map_unitClass (U : Scheme.{u})
    [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U]
    (hc : derivedExtendScalarsConstantComplexIso hρ ha U =
      derivedExtendScalarsConstantComplexEtaIso hρ ha U)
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
  rw [hτ, hz, hc]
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
* `hc`: its identifications `Ψ Λ_X ≅ Λ'_X` are the unit comparisons of the monoidal functor `Ψ`;
* `hτ`: its Tate shift datum `τ` is `Ψ(Λ_U(m)[2m]) ≅ (Ψ Λ_U(m))[2m] ≅ Λ'_U(m)[2m]`
  (`AlgebraicGeometry.Etale.derivedExtendScalarsTateShiftIso`), at least in weights `0` and `1`;
* `hσ`: the identifications `Ψ Λ_U(1) ≅ Λ'_U(1)` are compatible with the restrictions to the
  basic opens `U_f`;
* `hcup`: it commutes with the cup products with supports. -/
theorem reductionSupportedCoefficientChange_preservesKummerBoundaries
    (hc : ∀ (X : Scheme.{u}) [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X],
      derivedExtendScalarsConstantComplexIso hρ ha X =
        derivedExtendScalarsConstantComplexEtaIso hρ ha X)
    (hτ : ∀ (U : Scheme.{u}) [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] (m : ℤ),
      (τ.iso U m).hom =
        ((derivedExtendScalars hρ ha U).commShiftIso (2 * m)).hom.app _ ≫
          (derivedExtendScalarsTateObjectIso hρ ha U m).hom⟦2 * m⟧')
    (hσ : ∀ (U : Scheme.{u}) [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U]
      (f : Γ(U, ⊤)), (derivedExtendScalars hρ ha (U.basicOpen f)).map
          (leftDerivedUpperStarTateObjectIso (Λ := Λ) (U.basicOpen f).ι 1).hom ≫
            (derivedExtendScalarsTateObjectIso hρ ha (U.basicOpen f) 1).hom =
        (derivedExtendScalarsPullbackIso hρ ha (U.basicOpen f).ι).hom.app _ ≫
          (L(((U.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ'])).map
            (derivedExtendScalarsTateObjectIso hρ ha U 1).hom ≫
            (leftDerivedUpperStarTateObjectIso (Λ := Λ') (U.basicOpen f).ι 1).hom)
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
  map_unitClass U _ _ := reductionSupportedCoefficientChange_map_unitClass hρ ha τ U (hc U) (hτ U 0)
  mapSupportedClass_kummerBoundary {U} _ _ f :=
    reductionSupportedCoefficientChange_mapSupportedClass_kummerBoundary hρ ha τ hc f (hτ U 1)
      (hσ U f)
  mapSupportedClass_cupWithSupportsTateObject i₁ i₂ i _ _ _ h m m' α β :=
    hcup i₁ i₂ i h m m' α β

section OfPullback

variable [HasTateTwist Λ] [HasTateTwist Λ'] {S : Scheme.{u}} [HasInvertibleExponent Λ S]
  [HasInvertibleExponent Λ' S]

omit [Finite Λ] [Finite Λ'] [NeZero (ringChar Λ)] [NeZero (ringChar Λ')] in
/-- **The Tate shift datum pulled back from a base, in terms of unshifted identifications.** Let
`σ_S : Ψ Λ_S(m) ≅ Λ'_S(m)` and `σ_X : Ψ Λ_X(m) ≅ Λ'_X(m)` be compatible with the derived pullback
along `t : X ⟶ S`. If `c_m : Ψ(Λ_S(m)[2m]) ≅ Λ'_S(m)[2m]` is
`Ψ(Λ_S(m)[2m]) ≅ (Ψ Λ_S(m))[2m] ≅ Λ'_S(m)[2m]`, then its pullback along `t`
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateShiftIsoOfPullback`) is
`Ψ(Λ_X(m)[2m]) ≅ (Ψ Λ_X(m))[2m] ≅ Λ'_X(m)[2m]`. -/
lemma derivedExtendScalarsTateShiftIsoOfPullback_hom_eq
    (c : ∀ m : ℤ, (derivedExtendScalars hρ ha S).obj ((tateObject Λ S m)⟦2 * m⟧) ≅
      (tateObject Λ' S m)⟦2 * m⟧)
    {X : Scheme.{u}} [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X] (t : X ⟶ S)
    (m : ℤ) (σS : (derivedExtendScalars hρ ha S).obj (tateObject Λ S m) ≅ tateObject Λ' S m)
    (σX : (derivedExtendScalars hρ ha X).obj (tateObject Λ X m) ≅ tateObject Λ' X m)
    (hc : (c m).hom = ((derivedExtendScalars hρ ha S).commShiftIso (2 * m)).hom.app _ ≫
      σS.hom⟦2 * m⟧')
    (hσ : (derivedExtendScalars hρ ha X).map (leftDerivedUpperStarTateObjectIso (Λ := Λ) t m).hom ≫
        σX.hom =
      (derivedExtendScalarsPullbackIso hρ ha t).hom.app _ ≫
        (L((t)^*[ModuleCat.{u + 1} Λ'])).map σS.hom ≫
          (leftDerivedUpperStarTateObjectIso (Λ := Λ') t m).hom) :
    (derivedExtendScalarsTateShiftIsoOfPullback hρ ha c t m).hom =
      ((derivedExtendScalars hρ ha X).commShiftIso (2 * m)).hom.app _ ≫ σX.hom⟦2 * m⟧' := by
  have hs := NatTrans.shift_app_comm (derivedExtendScalarsPullbackMap hρ ha t) (2 * m)
    (tateObject Λ S m)
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at hs
  have hn₁ := ((derivedExtendScalars hρ ha X).commShiftIso (2 * m)).hom.naturality
    (leftDerivedUpperStarTateObjectIso (Λ := Λ) t m).hom
  have hn₂ := ((L((t)^*[ModuleCat.{u + 1} Λ'])).commShiftIso (2 * m)).hom.naturality σS.hom
  simp only [Functor.comp_map] at hn₁ hn₂
  rw [← cancel_epi ((derivedExtendScalars hρ ha X).map
    (leftDerivedUpperStarTateShiftIso Λ t m).hom)]
  simp only [derivedExtendScalarsTateShiftIsoOfPullback, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    hc, leftDerivedUpperStarTateShiftIso, leftDerivedUpperStarTateShiftIso]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn₁, ← Functor.map_comp, hσ, Functor.map_comp, Functor.map_comp,
    reassoc_of% hn₂, derivedExtendScalarsPullbackIso_hom,
    ← reassoc_of% hs]


end OfPullback

omit [Finite Λ] [Finite Λ'] in
/-- **The Tate shift datum of the reduction in terms of the Tate twists**: its component in degree
`m` at `X` (`AlgebraicGeometry.Etale.reductionTateShiftData`) is
`Ψ(Λ_X(m)[2m]) ≅ (Ψ Λ_X(m))[2m] ≅ Λ'_X(m)[2m]`
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`), as soon as the latter is compatible
with the derived pullback along `X ⟶ Spec ℤ[1/n]`. -/
lemma reductionTateShiftData_iso_hom (X : Scheme.{u}) [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] (m : ℤ)
    (hP : haveI := HasInvertibleExponent.of_ringHom ρ (invertibleExponentBase.{u} Λ)
      (derivedExtendScalars hρ ha X).map
          (leftDerivedUpperStarTateObjectIso (Λ := Λ) (toInvertibleExponentBase (Λ := Λ) X) m).hom ≫
        (derivedExtendScalarsTateObjectIso hρ ha X m).hom =
      (derivedExtendScalarsPullbackIso hρ ha (toInvertibleExponentBase (Λ := Λ) X)).hom.app _ ≫
        (L((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ'])).map
          (derivedExtendScalarsTateObjectIso hρ ha (invertibleExponentBase.{u} Λ) m).hom ≫
          (leftDerivedUpperStarTateObjectIso (Λ := Λ') (toInvertibleExponentBase (Λ := Λ) X)
            m).hom) :
    ((reductionTateShiftData hρ ha).iso X m).hom =
      ((derivedExtendScalars hρ ha X).commShiftIso (2 * m)).hom.app _ ≫
        (derivedExtendScalarsTateObjectIso hρ ha X m).hom⟦2 * m⟧' :=
  haveI := HasInvertibleExponent.of_ringHom ρ (invertibleExponentBase.{u} Λ)
  derivedExtendScalarsTateShiftIsoOfPullback_hom_eq hρ ha _ _ m _ _ rfl hP

end AlgebraicGeometry.Etale
