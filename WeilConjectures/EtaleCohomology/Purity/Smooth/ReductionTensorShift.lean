/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Right.RightExactTensorShiftCancellation
public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationCoefficientsCup
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionFrameClass
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionMonoidalSupportedOfTensorMap
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistProduct
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistDerivedPullback
public import WeilConjectures.Tactic.ExactModProofs

/-!
# The tensor comparison of the reduction of coefficients commutes with the shifts

Let `Ψ = - ⊗ᴸ_Λ Λ'` be the derived extension of scalars along a surjection `ρ : Λ →+* Λ'` with
principal kernel, with the shift structure of a left adjoint
(`AlgebraicGeometry.Etale.derivedExtendScalarsCommShift`). Its tensor comparison
`Ψ(K ⊗ᴸ M) ≅ Ψ K ⊗ᴸ Ψ M` (`AlgebraicGeometry.Etale.derivedExtendScalarsDerivedTensorIso`) is
compatible with `K⟦a⟧ ⊗ᴸ M⟦b⟧ ≅ (K ⊗ᴸ M)⟦a + b⟧`
(`Etale.reductionMonoidalSupportedCoefficientChangeOfTensorMap_tensorIsoCommShift`): the
counit of `Ψ` as a left derived functor commutes with the shifts
(`CategoryTheory.Functor.commShift_leftDerivedFunctorCounit_of_adjunction`), hence so does its
tensor comparison in each variable
(`CategoryTheory.Functor.commShift_leftDerivedTensorComparisonLeft`).

The identifications `Ψ Λ_U(m) ≅ Λ'_U(m)` are compatible with the products of the Tate twists
(`Etale.map_twistObjectAddIso_hom_comp_derivedExtendScalarsTateObjectIso_hom`), by
`AlgebraicGeometry.Etale.leftDerived_map_tateTwistObjectAddIso_hom_comp`. Hence, as soon as `Ψ`
commutes with the tensor maps of closed immersions
(`AlgebraicGeometry.Etale.DerivedExtendScalarsPreservesUpperShriekTensorMap`), the reduction
commutes with the cup products with supports if its Tate shift datum is given by these
identifications
(`Etale.reductionSupportedCoefficientChange_mapSupportedClass_cupWithSupportsTateObject`), and it
preserves the Kummer boundaries if moreover they are compatible with the restrictions to basic opens
(`Etale.reductionSupportedCoefficientChange_preservesKummerBoundaries_of_tateObjectIso`). Both
hold for the Tate shift datum `AlgebraicGeometry.Etale.reductionTateShiftData`
(`Etale.reductionSupportedCoefficientChange_reductionTateShiftData_preservesKummerBoundaries`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory
attribute [local instance] CategoryTheory.Functor.postcompose_left_commShift
  CategoryTheory.Functor.postcompose_right_commShift
  CategoryTheory.Functor.precompose_left_commShift
  CategoryTheory.Functor.precompose_right_commShift

namespace AlgebraicGeometry.Etale

open Scheme

set_option hygiene false in
/-- The derived category `D(X_ét, Λ)` of étale sheaves of `Λ`-modules on `X`. -/
local notation "𝐃(" X ", " Λ ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'} {a : Λ}
  (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a})

attribute [local instance] derivedExtendScalarsCommShift

/-- The counit `Qh ⋙ Ψ ⟶ (Λ' ⊗_Λ -) ⋙ Qh` of the derived extension of scalars commutes with the
shifts. -/
instance commShift_derivedExtendScalarsCounit (X : Scheme.{u}) :
    NatTrans.CommShift (derivedExtendScalarsCounit hρ ha X) ℤ :=
  have := preservesKFlatQuasiIso_extendScalars hρ ha X
  Functor.commShift_leftDerivedFunctorCounit_of_adjunction _ _
    (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ)


open Functor.OplaxMonoidal in
/-- The comonoidal structure of `Ψ` is the tensor comparison of the left derived functor of the
extension of scalars. Stating it for `Ψ` with the monoidal structure of the left derived functor
keeps the kernel from unfolding the monoidal structure. -/
lemma δ_derivedExtendScalars (X : Scheme.{u}) (M N : 𝐃(X, Λ)) :
    have := preservesKFlatQuasiIso_extendScalars hρ ha X
    letI : (derivedExtendScalars hρ ha X).Monoidal :=
      (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorMonoidal
    δ (derivedExtendScalars hρ ha X) M N =
      ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedTensorComparison.app M).app N :=
  have := preservesKFlatQuasiIso_extendScalars hρ ha X
  (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorMonoidal_δ M N

/-- `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` is the tensor comparison of the left derived functor of the extension
of scalars. -/
lemma derivedExtendScalarsDerivedTensorIso_hom_eq_leftDerivedTensorComparison (X : Scheme.{u})
    (M N : 𝐃(X, Λ)) :
    have := preservesKFlatQuasiIso_extendScalars hρ ha X
    (derivedExtendScalarsDerivedTensorIso hρ ha X M N).hom =
      ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedTensorComparison.app M).app N := by
  rw [derivedExtendScalarsDerivedTensorIso_hom, derivedExtendScalarsMonoidal_eq]
  exact δ_derivedExtendScalars hρ ha X M N

section TateTwist

variable [NeZero (ringChar Λ)] [NeZero (ringChar Λ')] (X : Scheme.{u})
  [HasInvertibleExponent Λ X]
  [HasInvertibleExponent Λ' X]

/-- **The reduction of the Tate twists is compatible with their products**: `Ψ Λ_X(n) ≅ Λ'_X(n)`
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`) carries
`Λ_X(m) ⊗ᴸ Λ_X(m') ≅ Λ_X(m + m')` to `Λ'_X(m) ⊗ᴸ Λ'_X(m') ≅ Λ'_X(m + m')`, along
`Ψ(K ⊗ᴸ M) ≅ Ψ K ⊗ᴸ Ψ M`. -/
theorem map_tateTwistObjectAddIso_hom_comp_derivedExtendScalarsTateObjectIso_hom (m m' : ℤ) :
    (derivedExtendScalars hρ ha X).map (tateTwistObjectAddIso Λ X m m').hom ≫
        (derivedExtendScalarsTateObjectIso hρ ha X (m + m')).hom =
      (derivedExtendScalarsDerivedTensorIso hρ ha X (tateTwistObject Λ X m)
          (tateTwistObject Λ X m')).hom ≫
        ((derivedExtendScalarsTateObjectIso hρ ha X m).hom ⊗ₘ
          (derivedExtendScalarsTateObjectIso hρ ha X m').hom) ≫
        (tateTwistObjectAddIso Λ' X m m').hom := by
  have key := derivedExtendScalarsDerivedTensorIso_hom_eq_leftDerivedTensorComparison hρ ha X
    (tateTwistObject Λ X m) (tateTwistObject Λ X m')
  dsimp only at key
  rw [key]
  exact_mod_proofs leftDerived_map_tateTwistObjectAddIso_hom_comp hρ ha X m m'

end TateTwist

section Monoidal

variable [Finite Λ] [Finite Λ'] [HasTateTwist Λ] [HasTateTwist Λ']

/-- **The tensor comparison of the reduction of coefficients commutes with the shifts**:
`Ψ(K ⊗ᴸ M) ≅ Ψ K ⊗ᴸ Ψ M` is compatible with `K⟦a⟧ ⊗ᴸ M⟦b⟧ ≅ (K ⊗ᴸ M)⟦a + b⟧`. -/
theorem reductionMonoidalSupportedCoefficientChangeOfTensorMap_tensorIsoCommShift
    (τ : DerivedExtendScalarsTateShiftData Λ Λ' hρ ha)
    (hT : DerivedExtendScalarsPreservesUpperShriekTensorMap hρ ha) (U : Scheme.{u}) :
    letI : ((reductionMonoidalSupportedCoefficientChangeOfTensorMap hρ ha τ hT).functor U).CommShift
        ℤ :=
      derivedExtendScalarsCommShift hρ ha U
    (reductionMonoidalSupportedCoefficientChangeOfTensorMap hρ ha τ hT).TensorIsoCommShift U := by
  intro K M b c
  have := preservesKFlatQuasiIso_extendScalars hρ ha U
  let : (Sheaf.extendScalars U.smallEtaleTopology ρ).leftDerivedFunctor.CommShift ℤ :=
    derivedExtendScalarsCommShift hρ ha U
  have : NatTrans.CommShift (Sheaf.extendScalars U.smallEtaleTopology ρ).leftDerivedFunctorCounit
      ℤ :=
    commShift_derivedExtendScalarsCounit hρ ha U
  have hl := Functor.commShift_leftDerivedTensorComparisonLeft
    (Sheaf.extendScalars U.smallEtaleTopology ρ)
  have hr := Functor.commShift_leftDerivedTensorComparisonRight
    (Sheaf.extendScalars U.smallEtaleTopology ρ)
  have h := Functor.comparison_tensorShift _ _ _
    (Sheaf.extendScalars U.smallEtaleTopology ρ).leftDerivedTensorComparison hl hr K M b c
  simp only [MonoidalSupportedCoefficientChange.tensorMap_eq, derivedTensorShiftIso, Iso.trans_hom,
    Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, derivedTensorHom, Category.assoc]
  erw [derivedExtendScalarsDerivedTensorIso_hom_eq_leftDerivedTensorComparison,
    derivedExtendScalarsDerivedTensorIso_hom_eq_leftDerivedTensorComparison]
  exact h

end Monoidal

section Reduction

attribute [local instance] HasInvertibleExponent.opens

variable [Finite Λ] [Finite Λ'] [NeZero (ringChar Λ)] [NeZero (ringChar Λ')]
  (τ : DerivedExtendScalarsTateShiftData Λ Λ' hρ ha)

/-- **The identifications `Ψ Λ_U(m) ≅ Λ'_U(m)` are compatible with the products of the Tate
twists** `Λ_U(m) ⊗ᴸ Λ_U(m') ≅ Λ_U(m + m')`, along `Ψ(K ⊗ᴸ M) ≅ Ψ K ⊗ᴸ Ψ M`: this is the
hypothesis `hadd` of
`MonoidalSupportedCoefficientChange.map_shiftTateObjectAddIso_hom_comp_tateShiftIso` for the
reduction of coefficients. -/
theorem map_twistObjectAddIso_hom_comp_derivedExtendScalarsTateObjectIso_hom
    (hT : DerivedExtendScalarsPreservesUpperShriekTensorMap hρ ha) (U : Scheme.{u})
    [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] (m m' : ℤ) :
    (derivedExtendScalars hρ ha U).map (HasTateTwist.twistObjectAddIso (Λ := Λ) U m m').hom ≫
        (derivedExtendScalarsTateObjectIso hρ ha U (m + m')).hom =
      (reductionMonoidalSupportedCoefficientChangeOfTensorMap hρ ha τ hT).tensorMap
          (derivedExtendScalarsTateObjectIso hρ ha U m).hom
          (derivedExtendScalarsTateObjectIso hρ ha U m').hom ≫
        (HasTateTwist.twistObjectAddIso (Λ := Λ') U m m').hom := by
  have h := map_tateTwistObjectAddIso_hom_comp_derivedExtendScalarsTateObjectIso_hom hρ ha U m m'
  have hD : ∀ {K K₁ M M₁ : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ'))}
      (f : K ⟶ K₁) (g : M ⟶ M₁), derivedTensorHom (ModuleCat.{u + 1} Λ') f g = f ⊗ₘ g :=
    fun f g ↦ (tensorHom_def f g).symm
  simp only [MonoidalSupportedCoefficientChange.tensorMap_eq, hD, Category.assoc]
  exact_mod_proofs h

/-- **The reduction of coefficients commutes with the cup products with supports**
(`AlgebraicGeometry.Etale.cupWithSupportsTateObject`), provided its Tate shift datum `τ` is
`Ψ(Λ_U(m)[2m]) ≅ (Ψ Λ_U(m))[2m] ≅ Λ'_U(m)[2m]`
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateShiftIso`):
and it commutes with the tensor maps of closed immersions (`hT`): the identifications
`Ψ Λ_U(m) ≅ Λ'_U(m)` are compatible with the products of the Tate twists
(`AlgebraicGeometry.Etale.map_twistObjectAddIso_hom_comp_derivedExtendScalarsTateObjectIso_hom`).

This is the hypothesis `hcup` of
`AlgebraicGeometry.Etale.reductionSupportedCoefficientChange_preservesKummerBoundaries`. -/
theorem reductionSupportedCoefficientChange_mapSupportedClass_cupWithSupportsTateObject
    (hT : DerivedExtendScalarsPreservesUpperShriekTensorMap hρ ha)
    (hτ : ∀ (U : Scheme.{u}) [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] (m : ℤ),
      (τ.iso U m).hom =
        ((derivedExtendScalars hρ ha U).commShiftIso (2 * m)).hom.app _ ≫
          (derivedExtendScalarsTateObjectIso hρ ha U m).hom⟦2 * m⟧')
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
  let Φ := reductionMonoidalSupportedCoefficientChangeOfTensorMap hρ ha τ hT
  let : (Φ.functor U).CommShift ℤ := derivedExtendScalarsCommShift hρ ha U
  exact Φ.mapSupportedClass_cupWithSupportsTateObject i₁ i₂ i h
    (Φ.map_constantComplexDiagonal_comp_tensorMap U) m m'
    (Φ.map_shiftTateObjectAddIso_hom_comp_tateShiftIso U (derivedExtendScalarsTateObjectIso hρ ha U)
      (hτ U)
      (reductionMonoidalSupportedCoefficientChangeOfTensorMap_tensorIsoCommShift hρ ha τ hT U) m m'
      (map_twistObjectAddIso_hom_comp_derivedExtendScalarsTateObjectIso_hom hρ ha τ hT U m m')) α β

/-- **The reduction of coefficients preserves the Kummer boundaries**, hence carries frame classes
to frame classes, provided
* `hτ`: its Tate shift datum `τ` is `Ψ(Λ_U(m)[2m]) ≅ (Ψ Λ_U(m))[2m] ≅ Λ'_U(m)[2m]`;
* `hσ`: the identifications `Ψ Λ_U(1) ≅ Λ'_U(1)` are compatible with the restrictions to the
  basic opens `U_f`;
* `hT`: it commutes with the tensor maps of closed immersions. -/
theorem reductionSupportedCoefficientChange_preservesKummerBoundaries_of_tateObjectIso
    (hT : DerivedExtendScalarsPreservesUpperShriekTensorMap hρ ha)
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
            (leftDerivedUpperStarTateObjectIso (Λ := Λ') (U.basicOpen f).ι 1).hom) :
    (reductionSupportedCoefficientChange hρ ha τ).PreservesKummerBoundaries :=
  reductionSupportedCoefficientChange_preservesKummerBoundaries hρ ha τ
    (fun U _ _ m _ ↦ hτ U m) hσ
    (reductionSupportedCoefficientChange_mapSupportedClass_cupWithSupportsTateObject hρ ha τ hT hτ)

/-- **The reduction of coefficients with its Tate shift datum preserves the Kummer boundaries**
(`AlgebraicGeometry.Etale.reductionTateShiftData`), hence carries frame classes to frame classes,
as soon as it commutes with the tensor maps of closed immersions: the Tate shift datum is
`Ψ(Λ_U(m)[2m]) ≅ (Ψ Λ_U(m))[2m] ≅ Λ'_U(m)[2m]` in every weight
(`AlgebraicGeometry.Etale.reductionTateShiftData_iso_hom_eq`) and `Ψ Λ_U(1) ≅ Λ'_U(1)` is
compatible with the derived pullbacks
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso_one_hom_pullback`). -/
theorem reductionSupportedCoefficientChange_reductionTateShiftData_preservesKummerBoundaries
    (hT : DerivedExtendScalarsPreservesUpperShriekTensorMap hρ ha) :
    (reductionSupportedCoefficientChange hρ ha
      (reductionTateShiftData hρ ha)).PreservesKummerBoundaries :=
  reductionSupportedCoefficientChange_preservesKummerBoundaries_of_tateObjectIso hρ ha _ hT
    (fun U _ _ m ↦ reductionTateShiftData_iso_hom_eq hρ ha U m)
    (fun U _ _ f ↦ derivedExtendScalarsTateObjectIso_one_hom_pullback hρ ha (U.basicOpen f).ι)

end Reduction

end AlgebraicGeometry.Etale
