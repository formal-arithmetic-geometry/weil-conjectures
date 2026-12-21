/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Field.ULift
public import WeilConjectures.AlgebraicGeometry.Condensed.CondensedConstantConstructibilitySupplement
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Integral.IntegralDerivedCoefficientData
public import WeilConjectures.NumberTheory.Padics.FiniteCoefficientFields
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic
public import WeilConjectures.CategoryTheory.ModuleObjects.MapModMonoidal
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Comparing the two integral coefficient presentations
-/

@[expose] public section

set_option autoImplicit false
set_option linter.privateModule false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

section

/-- The spectral absolute value of `ULift E` is the norm of `ℚ̄_ℓ`, for a finite extension
`E` of `ℚ_ℓ` embedded in `ℚ̄_ℓ`. -/
theorem coefficientExtensionAbsoluteValue_ulift_eq_norm
    (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
    [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
    [FiniteDimensional ℚ_[ℓ] (ULift.{u} E)] (x : ULift.{u} E) :
    Padic.coefficientExtensionAbsoluteValue ℓ (ULift.{u} E) x =
      ‖algebraMap E (PadicAlgCl ℓ) x.down‖ := by
  let f : ULift.{u} E →+* PadicAlgCl ℓ :=
    (algebraMap E (PadicAlgCl ℓ)).comp ULift.ringEquiv.toRingHom
  let a : AbsoluteValue (ULift.{u} E) ℝ :=
    { toFun := fun x ↦ ‖f x‖
      map_mul' := fun x y ↦ by rw [map_mul, norm_mul]
      nonneg' := fun x ↦ norm_nonneg _
      eq_zero' := fun x ↦ by simp only [norm_eq_zero, map_eq_zero_iff f f.injective]
      add_le' := fun x y ↦ by rw [map_add]; exact norm_add_le _ _ }
  have ha : ∀ y : ℚ_[ℓ], a (algebraMap ℚ_[ℓ] (ULift.{u} E) y) = ‖y‖ := by
    intro y
    change ‖algebraMap E (PadicAlgCl ℓ) (algebraMap ℚ_[ℓ] E y)‖ = ‖y‖
    rw [← IsScalarTower.algebraMap_apply ℚ_[ℓ] E (PadicAlgCl ℓ)]
    exact PadicAlgCl.norm_extends ℓ y
  exact (spectralNorm_unique_field_norm_ext ha x).symm

/-- An element of `ULift E` is integral for the spectral absolute value iff it lies in the
integers of `E`, for a finite extension `E` of `ℚ_ℓ` embedded in `ℚ̄_ℓ`. -/
theorem mem_coefficientExtensionIntegers_ulift_iff
    (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
    [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
    [FiniteDimensional ℚ_[ℓ] (ULift.{u} E)] (x : ULift.{u} E) :
    x ∈ Padic.coefficientExtensionIntegers ℓ (ULift.{u} E) ↔
      x.down ∈ PadicAlgCl.integers ℓ E := by
  change Padic.coefficientExtensionAbsoluteValue ℓ (ULift.{u} E) x ≤ 1 ↔ _
  rw [coefficientExtensionAbsoluteValue_ulift_eq_norm ℓ E x, PadicAlgCl.mem_integers_iff,
    ← NNReal.coe_le_coe]
  rfl

/-- The ring of integers of a finite subextension `E ⊆ ℚ̄_ℓ` is the ring of integers of the lifted
field `ULift E` (for its spectral absolute value). -/
noncomputable def integerLiftEquiv
    (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Padic.FiniteCoefficientFields ℓ (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] (ULift.{u} E.val)] :
    PadicAlgCl.integers ℓ E.val ≃+*
      Padic.coefficientExtensionIntegers ℓ (ULift.{u} E.val) where
  toFun x :=
    ⟨ULift.up x.val, (mem_coefficientExtensionIntegers_ulift_iff ℓ E.val _).2 x.property⟩
  invFun x :=
    ⟨x.val.down, (mem_coefficientExtensionIntegers_ulift_iff ℓ E.val _).1 x.property⟩
  left_inv _x := rfl
  right_inv _x := rfl
  map_mul' _x _y := rfl
  map_add' _x _y := rfl
/-- `integerLiftEquiv` is a homeomorphism for the topologies of the two absolute values. -/
noncomputable def integerLiftHomeo
    (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Padic.FiniteCoefficientFields ℓ (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] (ULift.{u} E.val)] :
    letI := PadicAlgCl.normedFieldOfAlgebra ℓ E.val
    letI nf := (Padic.coefficientExtensionAbsoluteValue ℓ (ULift.{u} E.val)).toNormedField
    letI : TopologicalSpace (ULift.{u} E.val) :=
      nf.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    PadicAlgCl.integers ℓ E.val ≃ₜ
      Padic.coefficientExtensionIntegers ℓ (ULift.{u} E.val) := by
  letI src := PadicAlgCl.normedFieldOfAlgebra ℓ E.val
  letI tgt := (Padic.coefficientExtensionAbsoluteValue ℓ (ULift.{u} E.val)).toNormedField
  letI : TopologicalSpace (ULift.{u} E.val) :=
    tgt.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let e := integerLiftEquiv ℓ E
  let sm : MetricSpace (PadicAlgCl.integers ℓ E.val) :=
    @Subtype.metricSpace E.val _ src.toMetricSpace
  let tm : MetricSpace (Padic.coefficientExtensionIntegers ℓ (ULift.{u} E.val)) :=
    @Subtype.metricSpace (ULift.{u} E.val) _ tgt.toMetricSpace
  letI : PseudoEMetricSpace (PadicAlgCl.integers ℓ E.val) :=
    sm.toPseudoMetricSpace.toPseudoEMetricSpace
  letI : PseudoEMetricSpace
      (Padic.coefficientExtensionIntegers ℓ (ULift.{u} E.val)) :=
    tm.toPseudoMetricSpace.toPseudoEMetricSpace
  have hi : @Isometry _ _ sm.toPseudoMetricSpace.toPseudoEMetricSpace
      tm.toPseudoMetricSpace.toPseudoEMetricSpace e := by
    apply @Isometry.of_dist_eq _ _ sm.toPseudoMetricSpace tm.toPseudoMetricSpace
    intro x y
    change Padic.coefficientExtensionAbsoluteValue ℓ (ULift.{u} E.val)
      (-ULift.up x.val + ULift.up y.val) = dist
        (algebraMap E.val (PadicAlgCl ℓ) x.val)
        (algebraMap E.val (PadicAlgCl ℓ) y.val)
    rw [coefficientExtensionAbsoluteValue_ulift_eq_norm ℓ E.val]
    change ‖-(x.val : PadicAlgCl ℓ) + (y.val : PadicAlgCl ℓ)‖ =
      dist (x.val : PadicAlgCl ℓ) (y.val : PadicAlgCl ℓ)
    exact (dist_eq_norm_neg_add _ _).symm
  exact { e.toEquiv with
    continuous_toFun := hi.continuous
    continuous_invFun := (hi.right_inv e.right_inv).continuous }

open CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj
/-- The condensed ring `𝒪̲_E` of continuous maps into the integers of `E ⊆ ℚ̄_ℓ` is the condensed
ring of continuous maps into the integers of `ULift E`. -/
noncomputable def integerRingSheafIso
    (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Padic.FiniteCoefficientFields ℓ (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] (ULift.{u} E.val)] :
    Profinite.padicIntegersCondensedRing.{u} ℓ E.val ≅
      DerivedNakayama.integerRingSheaf ℓ (ULift.{u} E.val) := by
  letI := PadicAlgCl.normedFieldOfAlgebra ℓ E.val
  letI nf := (Padic.coefficientExtensionAbsoluteValue ℓ (ULift.{u} E.val)).toNormedField
  letI : Norm (ULift.{u} E.val) := nf.toNorm
  letI : MetricSpace (ULift.{u} E.val) := nf.toMetricSpace
  letI : TopologicalSpace (ULift.{u} E.val) :=
    nf.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let e := integerLiftEquiv ℓ E
  let h := integerLiftHomeo ℓ E
  let forward (S : Profinite.{u}ᵒᵖ) :
      ULift.{u + 1} C(S.unop, PadicAlgCl.integers ℓ E.val) →+*
        ULift.{u + 1} C(S.unop, Padic.coefficientExtensionIntegers ℓ (ULift.{u} E.val)) :=
    ULift.ringEquiv.symm.toRingHom.comp
      ((e.toRingHom.compLeftContinuous _ h.continuous_toFun).comp ULift.ringEquiv.toRingHom)
  let backward (S : Profinite.{u}ᵒᵖ) :
      ULift.{u + 1} C(S.unop, Padic.coefficientExtensionIntegers ℓ (ULift.{u} E.val)) →+*
        ULift.{u + 1} C(S.unop, PadicAlgCl.integers ℓ E.val) :=
    ULift.ringEquiv.symm.toRingHom.comp
      ((e.symm.toRingHom.compLeftContinuous _ h.continuous_invFun).comp
        ULift.ringEquiv.toRingHom)
  refine
    { hom := ⟨{ app := fun S ↦ RingCat.ofHom (forward S)
                naturality := by intros; ext x; rfl }⟩
      inv := ⟨{ app := fun S ↦ RingCat.ofHom (backward S)
                naturality := by intros; ext x; rfl }⟩
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · ext S x
    apply ULift.ext
    ext t
    rfl
  · ext S x
    apply ULift.ext
    ext t
    rfl

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
  (e : Λ ≅ Λ') [IsMonHom e.hom]
omit [IsCommMonObj Λ] [IsCommMonObj Λ'] in
open CategoryTheory.Limits
variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
  (e : Λ ≅ Λ') [IsMonHom e.hom]
end

end AlgebraicGeometry.ProEtale
