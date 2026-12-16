/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationCoefficientsFrame
public import WeilConjectures.EtaleCohomology.Purity.Smooth.KummerProductAppend
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.TensorShiftIso

/-!
# The cup products with supports under a monoidal change of coefficients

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

For the reduction of coefficients `Ψ = - ⊗ᴸ_Λ Λ'` the shift compatibility of the tensor
comparison is proved in `WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTensorShift`,
which deduces the hypothesis `hcup` of
`AlgebraicGeometry.Etale.reductionSupportedCoefficientChange_preservesKummerBoundaries`.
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

end AlgebraicGeometry.Etale
