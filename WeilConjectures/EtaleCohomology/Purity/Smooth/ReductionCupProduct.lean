/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionFrameClass
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionMonoidalSupported
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.TensorShiftIso

/-!
# The cup products with supports under the reduction of coefficients

A monoidal change of coefficients `Ψ`
(`AlgebraicGeometry.Etale.MonoidalSupportedCoefficientChange`) commutes with the cup products
with supports (`MonoidalSupportedCoefficientChange.mapSupportedClass_cupWithSupportsTateObject`) as
soon as it is compatible with the diagonal `Λ_U ⟶ Λ_U ⊗ᴸ Λ_U` (`hΔ`) and with the products
`Λ(m)[2m] ⊗ᴸ Λ(m')[2m'] ≅ Λ(m + m')[2(m + m')]` of the shifted Tate twists (`hμ`).

* The diagonal is the inverse of the left unitor
  (`AlgebraicGeometry.Etale.constantComplexDiagonal_eq_inv`), so `hΔ` holds for every monoidal
  change of coefficients
  (`MonoidalSupportedCoefficientChange.map_constantComplexDiagonal_comp_tensorMap`).
* If `Ψ` commutes with the shifts, its Tate shift datum is
  `Ψ(Λ_U(m)[2m]) ≅ (Ψ Λ_U(m))[2m] ≅ Λ'_U(m)[2m]` for identifications `σ_m : Ψ Λ_U(m) ≅ Λ'_U(m)`,
  and its tensor comparison commutes with the shifts, then `hμ` reduces to the compatibility of
  the `σ_m` with the products `Λ_U(m) ⊗ᴸ Λ_U(m') ≅ Λ_U(m + m')`
  (`MonoidalSupportedCoefficientChange.map_shiftTateObjectAddIso_hom_comp_tateShiftIso`).

For the reduction of coefficients `Ψ = - ⊗ᴸ_Λ Λ'`
(`AlgebraicGeometry.Etale.reductionMonoidalSupportedCoefficientChange`) this gives the hypothesis
`hcup` of `AlgebraicGeometry.Etale.reductionSupportedCoefficientChange_preservesKummerBoundaries`
(`Etale.reductionSupportedCoefficientChange_mapSupportedClass_cupWithSupportsTateObject`), given
the shift compatibility of `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` and the compatibility of `Ψ Λ_U(m) ≅ Λ'_U(m)`
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`) with the products of the Tate
twists. Together with `hc`, which is
`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexIso_eq`, this reduces the preservation
of the Kummer boundaries to these two compatibilities and to `hτ`, `hσ`
(`Etale.reductionSupportedCoefficientChange_preservesKummerBoundaries_of_tensorIsoCommShift`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

-- Search the braiding of `ModuleCat Λ` through its symmetric structure, as in the definitions of
-- the derived tensor product and of `AlgebraicGeometry.Etale.MonoidalSupportedCoefficientChange`.
attribute [local instance high] SymmetricCategory.toBraidedCategory

namespace AlgebraicGeometry.Etale

open Scheme

set_option hygiene false in
/-- The derived category `D(X_ét, Λ)` of étale sheaves of `Λ`-modules on `X`. -/
local notation "𝐃(" X ", " Λ ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))

section Diagonal

variable (Λ : Type (u + 1)) [CommRing Λ] [HasKummerClass Λ] (U : Scheme.{u})
  [HasInvertibleExponent Λ U]

/-- The diagonal `Λ_U ⟶ Λ_U ⊗ᴸ Λ_U` (`AlgebraicGeometry.Etale.constantComplexDiagonal`) is the
inverse of the left unitor. -/
lemma constantComplexDiagonal_eq_inv :
    constantComplexDiagonal Λ U = (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) U _).inv :=
  (Iso.comp_hom_eq_id _).1 (constantComplexDiagonal_comp_derivedTensorLeftUnitor_hom Λ U)

end Diagonal

namespace MonoidalSupportedCoefficientChange

section Diagonal

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [Finite Λ] [CommRing Λ'] [Finite Λ']
  [HasKummerClass Λ] [HasKummerClass Λ'] (Φ : MonoidalSupportedCoefficientChange Λ Λ')

/-- **A monoidal change of coefficients is compatible with the diagonal** `Λ_U ⟶ Λ_U ⊗ᴸ Λ_U`,
through `Ψ Λ_U ≅ Λ'_U`: the diagonal is the inverse of the left unitor. This is the hypothesis
`hΔ` of `MonoidalSupportedCoefficientChange.mapSupportedClass_cupWithSupportsTateObject`. -/
lemma map_constantComplexDiagonal_comp_tensorMap (U : Scheme.{u}) [HasInvertibleExponent Λ U]
    [HasInvertibleExponent Λ' U] :
    (Φ.functor U).map (constantComplexDiagonal Λ U) ≫
        Φ.tensorMap (Φ.constantComplexIso U).hom (Φ.constantComplexIso U).hom =
      (Φ.constantComplexIso U).hom ≫ constantComplexDiagonal Λ' U := by
  rw [constantComplexDiagonal_eq_inv, constantComplexDiagonal_eq_inv]
  exact Φ.map_derivedTensorLeftUnitor_inv_comp _

end Diagonal

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [Finite Λ] [CommRing Λ'] [Finite Λ']
  [HasTateTwist Λ] [HasTateTwist Λ'] (Φ : MonoidalSupportedCoefficientChange Λ Λ')

/-- The comparison `Ψ(P ⊗ᴸ A) ⟶ P' ⊗ᴸ A'` is the tensor comparison followed by the tensor product
of `Ψ P ⟶ P'` and `Ψ A ⟶ A'`. -/
lemma tensorMap_eq {X : Scheme.{u}} {P A : 𝐃(X, Λ)} {P' A' : 𝐃(X, Λ')}
    (vP : (Φ.functor X).obj P ⟶ P') (vA : (Φ.functor X).obj A ⟶ A') :
    Φ.tensorMap vP vA = (Φ.tensorIso X P A).hom ≫ derivedTensorHom (ModuleCat.{u + 1} Λ') vP vA :=
  rfl

section Shift

variable (U : Scheme.{u}) [(Φ.functor U).CommShift ℤ]

/-- The tensor comparison `Ψ(K ⊗ᴸ M) ≅ Ψ K ⊗ᴸ Ψ M` of a monoidal change of coefficients commuting
with the shifts *commutes with the shifts* if it is compatible with
`K⟦a⟧ ⊗ᴸ M⟦b⟧ ≅ (K ⊗ᴸ M)⟦a + b⟧` (`AlgebraicGeometry.Etale.derivedTensorShiftIso`):
```
Ψ(K⟦a⟧ ⊗ᴸ M⟦b⟧) ──────≅──────▶ Ψ((K ⊗ᴸ M)⟦a + b⟧) ───≅───▶ Ψ(K ⊗ᴸ M)⟦a + b⟧
       │                                                           │
       ▼                                                           ▼
(Ψ K)⟦a⟧ ⊗ᴸ (Ψ M)⟦b⟧ ──────────────────≅─────────────────▶ (Ψ K ⊗ᴸ Ψ M)⟦a + b⟧
``` -/
def TensorIsoCommShift : Prop :=
  ∀ (K M : 𝐃(U, Λ)) (a b : ℤ),
    (Φ.functor U).map (derivedTensorShiftIso _ K M a b).hom ≫
        ((Φ.functor U).commShiftIso (a + b)).hom.app _ ≫ (Φ.tensorIso U K M).hom⟦a + b⟧' =
      Φ.tensorMap (((Φ.functor U).commShiftIso a).hom.app K)
          (((Φ.functor U).commShiftIso b).hom.app M) ≫
        (derivedTensorShiftIso _ ((Φ.functor U).obj K) ((Φ.functor U).obj M) a b).hom

private lemma map_eqToHom_comp_commShiftIso {A : 𝐃(U, Λ)} {A' : 𝐃(U, Λ')}
    (g : (Φ.functor U).obj A ⟶ A') {n n' : ℤ} (h : n = n') (e : A⟦n⟧ = A⟦n'⟧) :
    (Φ.functor U).map (eqToHom e) ≫ ((Φ.functor U).commShiftIso n').hom.app A ≫ g⟦n'⟧' =
      ((Φ.functor U).commShiftIso n).hom.app A ≫ g⟦n⟧' ≫ eqToHom (by rw [h]) := by
  subst h
  simp

variable [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U]

/-- **A monoidal change of coefficients is compatible with the products of the shifted Tate
twists** `Λ(m)[2m] ⊗ᴸ Λ(m')[2m'] ≅ Λ(m + m')[2(m + m')]`
(`AlgebraicGeometry.Etale.shiftTateObjectAddIso`), through its Tate shift datum, provided
* `hτ`: `Ψ` commutes with the shifts and its Tate shift datum is
  `Ψ(Λ_U(m)[2m]) ≅ (Ψ Λ_U(m))[2m] ≅ Λ'_U(m)[2m]` for identifications `σ_m : Ψ Λ_U(m) ≅ Λ'_U(m)`;
* `hshift`: the tensor comparison of `Ψ` commutes with the shifts;
* `hadd`: the `σ_m` are compatible with the products `Λ_U(m) ⊗ᴸ Λ_U(m') ≅ Λ_U(m + m')`.

This is the hypothesis `hμ` of
`MonoidalSupportedCoefficientChange.mapSupportedClass_cupWithSupportsTateObject`. -/
lemma map_shiftTateObjectAddIso_hom_comp_tateShiftIso
    (σ : ∀ m : ℤ, (Φ.functor U).obj (tateObject Λ U m) ≅ tateObject Λ' U m)
    (hτ : ∀ m : ℤ, (Φ.tateShiftIso U m).hom =
      ((Φ.functor U).commShiftIso (2 * m)).hom.app _ ≫ (σ m).hom⟦2 * m⟧')
    (hshift : Φ.TensorIsoCommShift U) (m m' : ℤ)
    (hadd : (Φ.functor U).map (HasTateTwist.twistObjectAddIso (Λ := Λ) U m m').hom ≫
        (σ (m + m')).hom =
      Φ.tensorMap (σ m).hom (σ m').hom ≫ (HasTateTwist.twistObjectAddIso (Λ := Λ') U m m').hom) :
    (Φ.functor U).map (shiftTateObjectAddIso Λ U m m').hom ≫ (Φ.tateShiftIso U (m + m')).hom =
      Φ.tensorMap (Φ.tateShiftIso U m).hom (Φ.tateShiftIso U m').hom ≫
        (shiftTateObjectAddIso Λ' U m m').hom := by
  rw [hτ, hτ, hτ, ← tensorMap_comp_derivedTensorHom]
  simp only [shiftTateObjectAddIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
    Functor.map_comp, Category.assoc]
  erw [map_eqToHom_comp_commShiftIso Φ U _ (show 2 * m + 2 * m' = 2 * (m + m') by ring)]
  rw [Functor.commShiftIso_hom_naturality_assoc, ← Functor.map_comp_assoc (shiftFunctor _ _), hadd,
    tensorMap_eq]
  simp only [Functor.map_comp (shiftFunctor 𝐃(U, Λ') (2 * m + 2 * m')), Category.assoc]
  rw [reassoc_of% (hshift _ _ (2 * m) (2 * m')),
    derivedTensorHom_shift_comp_derivedTensorShiftIso_hom_assoc]

end Shift

end MonoidalSupportedCoefficientChange

section Reduction

attribute [local instance] derivedExtendScalarsCommShift HasInvertibleExponent.opens

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] [Finite Λ] [Finite Λ'] {ρ : Λ →+* Λ'}
  {a : Λ} (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a})
  [NeZero (ringChar Λ)] [NeZero (ringChar Λ')]
  (τ : DerivedExtendScalarsTateShiftData Λ Λ' hρ ha)

/-- **The reduction of coefficients commutes with the cup products with supports**
(`AlgebraicGeometry.Etale.cupWithSupportsTateObject`), provided
* `hτ`: its Tate shift datum `τ` is `Ψ(Λ_U(m)[2m]) ≅ (Ψ Λ_U(m))[2m] ≅ Λ'_U(m)[2m]`
  (`AlgebraicGeometry.Etale.derivedExtendScalarsTateShiftIso`);
* `hshift`: `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` commutes with the shifts;
* `hadd`: `Ψ Λ_U(m) ≅ Λ'_U(m)` (`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`) is
  compatible with the products `Λ_U(m) ⊗ᴸ Λ_U(m') ≅ Λ_U(m + m')`.

This is the hypothesis `hcup` of
`AlgebraicGeometry.Etale.reductionSupportedCoefficientChange_preservesKummerBoundaries`. -/
theorem reductionSupportedCoefficientChange_mapSupportedClass_cupWithSupportsTateObject
    (hτ : ∀ (U : Scheme.{u}) [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] (m : ℤ),
      (τ.iso U m).hom =
        ((derivedExtendScalars hρ ha U).commShiftIso (2 * m)).hom.app _ ≫
          (derivedExtendScalarsTateObjectIso hρ ha U m).hom⟦2 * m⟧')
    (hshift : ∀ U : Scheme.{u},
      letI : ((reductionMonoidalSupportedCoefficientChange hρ ha τ).functor U).CommShift ℤ :=
        derivedExtendScalarsCommShift hρ ha U
      (reductionMonoidalSupportedCoefficientChange hρ ha τ).TensorIsoCommShift U)
    (hadd : ∀ (U : Scheme.{u}) [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U]
      (m m' : ℤ),
      (derivedExtendScalars hρ ha U).map (HasTateTwist.twistObjectAddIso (Λ := Λ) U m m').hom ≫
          (derivedExtendScalarsTateObjectIso hρ ha U (m + m')).hom =
        (reductionMonoidalSupportedCoefficientChange hρ ha τ).tensorMap
            (derivedExtendScalarsTateObjectIso hρ ha U m).hom
            (derivedExtendScalarsTateObjectIso hρ ha U m').hom ≫
          (HasTateTwist.twistObjectAddIso (Λ := Λ') U m m').hom)
    {U Z₁ Z₂ Z : Scheme.{u}} [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U]
    (i₁ : Z₁ ⟶ U) (i₂ : Z₂ ⟶ U) (i : Z ⟶ U) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    [IsClosedImmersion i] (h : Set.range i.base = Set.range i₁.base ∩ Set.range i₂.base)
    (m m' : ℤ)
    (α : constantComplex Λ U ⟶ (R(i₁)_![ModuleCat.{u + 1} Λ]).obj
      ((R(i₁)^![Λ]).obj ((tateObject Λ U m)⟦2 * m⟧)))
    (β : constantComplex Λ U ⟶ (R(i₂)_![ModuleCat.{u + 1} Λ]).obj
      ((R(i₂)^![Λ]).obj ((tateObject Λ U m')⟦2 * m'⟧))) :
    (reductionSupportedCoefficientChange hρ ha τ).mapSupportedClass i
        ((reductionSupportedCoefficientChange hρ ha τ).tateShiftIso U (m + m'))
        (cupWithSupportsTateObject Λ i₁ i₂ i h α β) =
      cupWithSupportsTateObject Λ' i₁ i₂ i h
        ((reductionSupportedCoefficientChange hρ ha τ).mapSupportedClass i₁
          ((reductionSupportedCoefficientChange hρ ha τ).tateShiftIso U m) α)
        ((reductionSupportedCoefficientChange hρ ha τ).mapSupportedClass i₂
          ((reductionSupportedCoefficientChange hρ ha τ).tateShiftIso U m') β) := by
  let Φ := reductionMonoidalSupportedCoefficientChange hρ ha τ
  let : (Φ.functor U).CommShift ℤ := derivedExtendScalarsCommShift hρ ha U
  exact Φ.mapSupportedClass_cupWithSupportsTateObject i₁ i₂ i h
    (Φ.map_constantComplexDiagonal_comp_tensorMap U) m m'
    (Φ.map_shiftTateObjectAddIso_hom_comp_tateShiftIso U (derivedExtendScalarsTateObjectIso hρ ha U)
      (hτ U) (hshift U) m m' (hadd U m m')) α β

/-- **The reduction of coefficients preserves the Kummer boundaries**, hence carries frame classes
to frame classes, provided
* `hτ`: its Tate shift datum `τ` is `Ψ(Λ_U(m)[2m]) ≅ (Ψ Λ_U(m))[2m] ≅ Λ'_U(m)[2m]`;
* `hσ`: the identifications `Ψ Λ_U(1) ≅ Λ'_U(1)` are compatible with the restrictions to the
  basic opens `U_f`;
* `hshift`: `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` commutes with the shifts;
* `hadd`: the identifications `Ψ Λ_U(m) ≅ Λ'_U(m)` are compatible with the products of the Tate
  twists. -/
theorem reductionSupportedCoefficientChange_preservesKummerBoundaries_of_tensorIsoCommShift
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
    (hshift : ∀ U : Scheme.{u},
      letI : ((reductionMonoidalSupportedCoefficientChange hρ ha τ).functor U).CommShift ℤ :=
        derivedExtendScalarsCommShift hρ ha U
      (reductionMonoidalSupportedCoefficientChange hρ ha τ).TensorIsoCommShift U)
    (hadd : ∀ (U : Scheme.{u}) [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U]
      (m m' : ℤ),
      (derivedExtendScalars hρ ha U).map (HasTateTwist.twistObjectAddIso (Λ := Λ) U m m').hom ≫
          (derivedExtendScalarsTateObjectIso hρ ha U (m + m')).hom =
        (reductionMonoidalSupportedCoefficientChange hρ ha τ).tensorMap
            (derivedExtendScalarsTateObjectIso hρ ha U m).hom
            (derivedExtendScalarsTateObjectIso hρ ha U m').hom ≫
          (HasTateTwist.twistObjectAddIso (Λ := Λ') U m m').hom) :
    (reductionSupportedCoefficientChange hρ ha τ).PreservesKummerBoundaries :=
  reductionSupportedCoefficientChange_preservesKummerBoundaries hρ ha τ
    (fun X _ _ ↦ derivedExtendScalarsConstantComplexIso_eq hρ ha X) hτ hσ
    (reductionSupportedCoefficientChange_mapSupportedClass_cupWithSupportsTateObject hρ ha τ hτ
      hshift hadd)

end Reduction

end AlgebraicGeometry.Etale
