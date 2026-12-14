/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Abelian.CokernelEndPowTowerIsLimit
public import WeilConjectures.CategoryTheory.RingObjects.Condensed.ContinuousMapMulLeft
public import WeilConjectures.NumberTheory.Padics.Exponential
public import WeilConjectures.SixFunctors.ProEtale.Adic.IntegersSheafElemPowReduction
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldTransportSection
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UniformizerReduction

/-!
# The regular `𝒪_{E,X}`-module is the limit of its reductions modulo `ϖⁿ`

Let `ℓ` be a prime, `E ⊆ ℚ̄_ℓ` a finite extension of `ℚ_ℓ` with ring of integers `𝒪_E` and
uniformiser `ϖ`, and `X` a scheme. The cone of the projections `𝒪_{E,X} ⟶ 𝒪_{E,X}/ϖⁿ` of the
regular `𝒪_{E,X}`-module is a limit cone
(`AlgebraicGeometry.ProEtale.isLimitCokernelEndPowTowerConeGlobalSmulRegular`).

Under the comparison `ψ_X : 𝒪_{E,X} ≅ C(-, 𝒪_E)`
(`AlgebraicGeometry.ProEtale.continuousMapComparison`), the action of the constant global section
`ϖ` is the multiplication by `ϖ`
(`AlgebraicGeometry.ProEtale.globalSmul_continuousMapCoefficientSectionRingHom_const_comp`), and
`C(-, 𝒪_E)` is the limit of the sheaves `C(-, 𝒪_E ⧸ ϖⁿ) = C(-, 𝒪_E) / ϖⁿ`
(`AlgebraicGeometry.ProEtale.isLimitPadicIntegersElemPowSheafCone`).
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open Scheme PadicAlgCl

section ContinuousMap

variable (X : Scheme.{u}) {T : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]

/-- The multiplication by a product `ab` on `U ↦ C(U, T)` is the composite of the multiplications
by `b` and by `a`. -/
lemma continuousMapAbSheafMul_mul (a b : T) :
    continuousMapAbSheafMul X T (a * b) =
      continuousMapAbSheafMul X T b ≫ continuousMapAbSheafMul X T a := by
  ext U f
  exact congrArg ULift.up (ContinuousMap.ext fun x ↦ mul_assoc a b (f.down x))

/-- The powers of the multiplication by `a` on `U ↦ C(U, T)` are the multiplications by the powers
of `a`. -/
lemma pow_asHom_continuousMapAbSheafMul (a : T) (n : ℕ) :
    (End.of (continuousMapAbSheafMul X T a) ^ n).asHom = continuousMapAbSheafMul X T (a ^ n) := by
  induction n with
  | zero =>
    ext U f
    exact congrArg ULift.up (ContinuousMap.ext fun x ↦
      ((congrArg (· * f.down x) (pow_zero a)).trans (one_mul _)).symm)
  | succ n ih => rw [pow_succ, End.mul_asHom, ih, pow_succ, continuousMapAbSheafMul_mul]

/-- The comparison `ψ_X : p_X^* T̲ ⟶ C(-, T)_X` carries the multiplication by a constant `t` to
the multiplication by `t`. -/
lemma upperStarFromPoint_map_continuousMapRingObjMulLeft_comp_continuousMapComparison (t : T) :
    (upperStarFromPoint X).map (Profinite.continuousMapRingObjMulLeft T t) ≫
        continuousMapComparison X T =
      continuousMapComparison X T ≫ continuousMapAbSheafMul X T t := by
  rw [continuousMapComparison, ← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_right_symm]
  congr 1

variable [T2Space T] [TotallyDisconnectedSpace T]

/-- Under the comparison `ψ_X : T_X ≅ C(-, T)_X`, the action of the constant global section `t`
on the regular `T_X`-module is the multiplication by `t`. -/
lemma globalSmul_continuousMapCoefficientSectionRingHom_const_comp (t : T) :
    Mod.globalSmul (continuousMapCoefficientSectionRingHom X T (ContinuousMap.const X t)).hom
        (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u} T) X)) ≫
        continuousMapComparison X T =
      continuousMapComparison X T ≫ continuousMapAbSheafMul X T t := by
  rw [continuousMapCoefficientSectionRingHom_const_hom]
  erw [Mod.globalSmul_regular_obj (upperStarFromPoint X)]
  rw [Profinite.globalSmul_continuousMapConstRingHom,
    upperStarFromPoint_map_continuousMapRingObjMulLeft_comp_continuousMapComparison]

end ContinuousMap

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : FiniteIntermediateField ℓ}

/-- **The regular `𝒪_{E,X}`-module is the limit of its reductions modulo the powers of a
uniformiser**: for a generator `ϖ` of the maximal ideal of `𝒪_E`, the cone of the projections
`𝒪_{E,X} ⟶ 𝒪_{E,X}/ϖⁿ` is a limit cone of abelian sheaves on `X_proét`. -/
noncomputable def isLimitCokernelEndPowTowerConeGlobalSmulRegular (X : Scheme.{u})
    (ϖ : integers ℓ E.val) (hϖ : IsLocalRing.maximalIdeal (integers ℓ E.val) = Ideal.span {ϖ}) :
    IsLimit (cokernelEndPowTowerCone (End.of (Mod.globalSmul
      (padicIntegersConstSectionRingHom ℓ E X ϖ).hom
      (Mod.regular (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X))))) := by
  letI := normedFieldOfAlgebra ℓ E.val
  have hne : ϖ ≠ 0 := fun h ↦ maximalIdeal_integers_ne_bot ℓ E.val (by
    rw [hϖ, h, Ideal.span_singleton_eq_bot])
  have hlt := norm_lt_one_of_mem_maximalIdeal ℓ E.val (hϖ ▸ Ideal.mem_span_singleton_self ϖ)
  refine isLimitCokernelEndPowTowerConeOfIso
    (asIso (continuousMapComparison X (integers ℓ E.val))).symm
    (End.of (continuousMapAbSheafMul X _ ϖ)) _ ?_ ?_
  · rw [Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact (globalSmul_continuousMapCoefficientSectionRingHom_const_comp X ϖ).symm
  · have w (n : ℕ) : (End.of (continuousMapAbSheafMul X _ ϖ) ^ n).asHom ≫
        continuousMapAbSheafMap X (integersModElemPowMk ℓ E.val ϖ n)
          (continuous_integersModElemPowMk ℓ E.val hne n) = 0 := by
      rw [pow_asHom_continuousMapAbSheafMul]
      exact (continuousMapReductionShortComplex X (ϖ ^ n) _ _
        (integersModElemPowMk_pow ℓ E.val ϖ n)).zero
    exact isLimitCokernelEndPowTowerConeOfIsColimit _ _ w
      (fun n ↦ isColimitCokernelCoforkOfEq (pow_asHom_continuousMapAbSheafMul X ϖ n).symm _ _
        (shortExact_padicIntegersElemPowReductionShortComplex X ℓ E.val hne n).gIsCokernel)
      (isLimitPadicIntegersElemPowSheafCone X ℓ E.val hne hlt)

end AlgebraicGeometry.ProEtale
