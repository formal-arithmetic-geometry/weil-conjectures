/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.SymmetricAlgebraSheaf.CanonicalSymmetricGradedAlgebra
public import WeilConjectures.AlgebraicGeometry.RelativeProj.RelativeProjTwistChartDescent
import WeilConjectures.AlgebraicGeometry.RelativeProj.RelativeProjChartScalar
import WeilConjectures.AlgebraicGeometry.ProjectiveSpectrum.Twist.TensorObj

/-! # Linearity of the affine symmetric degree-one section

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01OB, 01NR
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.SymmetricProjTautologicalCharts

attribute [local irreducible] Scheme.GradedAlgebraData.relProj
  Scheme.GradedAlgebraData.relProjHom Scheme.GradedAlgebraData.relProjι

private noncomputable def affineFraction {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (𝒜 : ℕ → Submodule R B) [GradedAlgebra 𝒜]
    (W : (Proj 𝒜).Opens) (a : 𝒜 1) : Γ(Proj.twist 𝒜 1, W) :=
  (Proj.unitToTwist a.property).app W (1 : Γ(Proj 𝒜, W))

private theorem affineFraction_val {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (𝒜 : ℕ → Submodule R B) [GradedAlgebra 𝒜]
    (W : (Proj 𝒜).Opens) (a : 𝒜 1) (x : W) :
    ((affineFraction 𝒜 W a).val x : Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal) =
      Localization.mk (a : B) 1 := by
  exact (Proj.val_unitToTwist_app_apply (𝒜 := 𝒜) a.property
    (1 : Γ(Proj 𝒜, W)) x).trans (by simp)

private theorem affineFraction_add {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (𝒜 : ℕ → Submodule R B) [GradedAlgebra 𝒜]
    (W : (Proj 𝒜).Opens) (a b : 𝒜 1) :
    affineFraction 𝒜 W (a + b) = affineFraction 𝒜 W a + affineFraction 𝒜 W b := by
  refine Subtype.ext (funext fun x ↦ Subtype.ext ?_)
  change ((affineFraction 𝒜 W (a + b)).val x :
    Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal) =
      ((affineFraction 𝒜 W a).val x : Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal) +
        (affineFraction 𝒜 W b).val x
  rw [affineFraction_val, affineFraction_val, affineFraction_val]
  simp [Localization.add_mk, add_comm]

private theorem affineFraction_smul {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (𝒜 : ℕ → Submodule R B) [GradedAlgebra 𝒜]
    (W : (Proj 𝒜).Opens) (r : R) (a : 𝒜 1) (c : Γ(Proj 𝒜, W))
    (hc : ∀ x : W, (c.val x).val = Localization.mk (algebraMap R B r) 1) :
    affineFraction 𝒜 W (r • a) = c • affineFraction 𝒜 W a := by
  refine Subtype.ext (funext fun x ↦ Subtype.ext ?_)
  change ((affineFraction 𝒜 W (r • a)).val x :
    Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal) =
      ((c • affineFraction 𝒜 W a).val x : Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal)
  rw [Proj.coe_twist_smul_apply, affineFraction_val, affineFraction_val, hc]
  simp [Algebra.smul_def, Localization.mk_mul]

/-- The section `m ↦ iota(m)/1` is linear over the affine base ring. This assertion
is entirely on the absolute affine Proj chart and constructs no descended sheaf. -/
theorem exists_affine_generator_linear
    (S : Scheme.{u}) (E : S.Modules) [E.IsQuasicoherent] (U : S.affineOpens) :
    ∃ t : E.val.obj (op U.val) →ₗ[Γ(S, U.val)]
      ((Scheme.Modules.pushforward (SymmetricAlgebraSheaf.gradedAlgebraData E).relProjHom).obj
        ((Scheme.Modules.pushforward
          ((SymmetricAlgebraSheaf.gradedAlgebraData E).relProjι U)).obj
          (Proj.twist ((SymmetricAlgebraSheaf.gradedAlgebraData E).grading U) 1))).val.obj
        (op U.val),
      ∀ (m : E.val.obj (op U.val))
        (hm : SymmetricAlgebra.ι Γ(S, U.val) (E.val.obj (op U.val)) m ∈
          (SymmetricAlgebraSheaf.gradedAlgebraData E).grading U 1),
        t m = (SymmetricAlgebraSheaf.gradedAlgebraData E).twistChartFraction U
          ⟨SymmetricAlgebra.ι Γ(S, U.val) (E.val.obj (op U.val)) m, hm⟩ := by
  let A := SymmetricAlgebraSheaf.gradedAlgebraData E
  let : GradedAlgebra (A.grading U) := A.gradedAlgebra U
  have hι (m : E.val.obj (op U.val)) :
      SymmetricAlgebra.ι Γ(S, U.val) (E.val.obj (op U.val)) m ∈ A.grading U 1 := by
    change _ ∈ _ ^ 1
    rw [pow_one]
    exact LinearMap.mem_range_self _ m
  let t (m : E.val.obj (op U.val)) : Γ(Proj.twist (A.grading U) 1, A.twistChartOpen U) :=
    A.twistChartFraction U
    ⟨SymmetricAlgebra.ι Γ(S, U.val) (E.val.obj (op U.val)) m, hι m⟩
  refine ⟨{ toFun := t, map_add' := ?_, map_smul' := ?_ }, fun _ _ ↦ rfl⟩
  · intro m n
    have he : (⟨SymmetricAlgebra.ι Γ(S, U.val) (E.val.obj (op U.val)) (m + n),
        hι (m + n)⟩ : A.grading U 1) =
        ⟨SymmetricAlgebra.ι Γ(S, U.val) (E.val.obj (op U.val)) m, hι m⟩ +
          ⟨SymmetricAlgebra.ι Γ(S, U.val) (E.val.obj (op U.val)) n, hι n⟩ :=
      Subtype.ext (map_add _ m n)
    change affineFraction (A.grading U) (A.twistChartOpen U) _ =
      affineFraction (A.grading U) (A.twistChartOpen U) _ +
        affineFraction (A.grading U) (A.twistChartOpen U) _
    rw [he]
    exact affineFraction_add _ _ _ _
  · intro r m
    have he : (⟨SymmetricAlgebra.ι Γ(S, U.val) (E.val.obj (op U.val)) (r • m),
        hι (r • m)⟩ : A.grading U 1) =
        r • ⟨SymmetricAlgebra.ι Γ(S, U.val) (E.val.obj (op U.val)) m, hι m⟩ :=
      Subtype.ext ((SymmetricAlgebra.ι Γ(S, U.val) (E.val.obj (op U.val))).map_smul r m)
    let c : Γ(Proj (A.grading U), A.twistChartOpen U) :=
      (A.relProjι U).app (A.relProjHom ⁻¹ᵁ U.val) (A.relProjHom.app U.val r)
    change affineFraction (A.grading U) (A.twistChartOpen U) _ =
      c • affineFraction (A.grading U) (A.twistChartOpen U) _
    rw [he]
    exact affineFraction_smul _ _ _ _ _ (fun x ↦ A.chart_scalar_value U r x)

end AlgebraicGeometry.SymmetricProjTautologicalCharts
