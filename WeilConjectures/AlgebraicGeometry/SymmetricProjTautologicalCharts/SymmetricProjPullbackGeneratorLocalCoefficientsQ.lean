/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProjectiveBundleQuotientGeometry.ProjectiveBundleQuotientData
public import WeilConjectures.AlgebraicGeometry.RelativeProj.BaseChange
public import WeilConjectures.AlgebraicGeometry.Modules.TensorSection

/-! Local `q` coefficient frames for the normalized pullback generator relation.

The statement isolates the first (pulled quotient) coefficient formula from the
common-coefficient conclusion.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01N2, 01NQ, 01NR, 01OB
-/
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
universe u
open CategoryTheory Opposite
open scoped AlgebraicGeometry
namespace AlgebraicGeometry.SymmetricProjTautologicalCharts
attribute [local instance 2000] CategoryTheory.Abelian.hasFiniteLimits
attribute [local irreducible] Scheme.Modules.tensorPullback Scheme.Modules.tensorPullbackObj
  Scheme.Modules.tensorPullbackSectionComp Scheme.Modules.tensorPullbackSectionAdjunction
  Scheme.GradedAlgebraData.relProj Scheme.GradedAlgebraData.relProjι

/-- A local frame and coefficient formula for the first pulled quotient map `q`. -/
theorem normalized_pullback_generator_local_coefficients_q
    {X S : Scheme.{u}} (g : X ⟶ S) (E : S.Modules) [E.IsQuasicoherent]
    [((Scheme.Modules.tensorPullback g).obj E).IsQuasicoherent]
    (D : ProjectiveBundleQuotientGeometry.TautologicalQuotient E)
    (_D' : ProjectiveBundleQuotientGeometry.TautologicalQuotient
      ((Scheme.Modules.tensorPullback g).obj E))
    (b : Scheme.GradedAlgebraData.PullbackData g (SymmetricAlgebraSheaf.gradedAlgebraData E)
      (SymmetricAlgebraSheaf.gradedAlgebraData ((Scheme.Modules.tensorPullback g).obj E)))
    (_hb : ∀ (U : S.affineOpens) (W : X.affineOpens) (h : W.val ≤ g ⁻¹ᵁ U.val)
      (m : E.val.obj (op U.val)),
      b.map h (SymmetricAlgebra.ι Γ(S, U.val) _ m) =
        SymmetricAlgebra.ι Γ(X, W.val) _
          (((Scheme.Modules.tensorPullback g).obj E).presheaf.map (homOfLE h).op
            (Scheme.Modules.tensorPullbackSection g E U.val m)))
    (_e : (Scheme.Modules.tensorPullback
        (b.relProjComparison ≫ (SymmetricAlgebraSheaf.gradedAlgebraData E).relProjHom)).obj E =
      (Scheme.Modules.tensorPullback
        ((SymmetricAlgebraSheaf.gradedAlgebraData
          ((Scheme.Modules.tensorPullback g).obj E)).relProjHom ≫ g)).obj E) :
    let T := (SymmetricAlgebraSheaf.gradedAlgebraData
      ((Scheme.Modules.tensorPullback g).obj E)).relProj
    let M := (Scheme.Modules.tensorPullback
      (b.relProjComparison ≫ (SymmetricAlgebraSheaf.gradedAlgebraData E).relProjHom)).obj E
    let P := (Scheme.Modules.tensorPullback b.relProjComparison).obj D.line
    let q : M ⟶ P :=
      (Scheme.Modules.tensorPullbackSectionComp b.relProjComparison
        (SymmetricAlgebraSheaf.gradedAlgebraData E).relProjHom).hom.app E ≫
        (Scheme.Modules.tensorPullback b.relProjComparison).map D.quotient
    ∀ (U : S.affineOpens) (W : T.Opens) (h : W ≤
      (b.relProjComparison ≫ (SymmetricAlgebraSheaf.gradedAlgebraData E).relProjHom) ⁻¹ᵁ U.val)
      (x : T), x ∈ W →
      ∃ (Z : T.Opens) (hZW : Z ≤ W) (_ : x ∈ Z)
        (a : Γ(P, Z)) (c : Γ(E, U.val) → Γ(T, Z)),
        ∀ t : Γ(E, U.val),
          let s := M.presheaf.map (homOfLE (hZW.trans h)).op
            (Scheme.Modules.tensorPullbackSection
              (b.relProjComparison ≫ (SymmetricAlgebraSheaf.gradedAlgebraData E).relProjHom)
              E U.val t)
          q.app Z s = c t • a := by
  classical
  intro T M P q U W h x hx
  have : D.line.IsInvertible := D.invertible
  have : ((Scheme.Modules.pullback b.relProjComparison).obj D.line).IsInvertible :=
    inferInstance
  have : P.IsInvertible := Scheme.Modules.IsInvertible.of_iso
    (((Scheme.Modules.tensorPullbackSectionAdjunction b.relProjComparison).leftAdjointUniq
      (Scheme.Modules.pullbackPushforwardAdjunction b.relProjComparison)).symm.app D.line)
  have : SheafOfModules.IsInvertible.{u, u, u} P :=
    Scheme.Modules.IsInvertible.sheafOfModules_isInvertible P
  obtain ⟨Z, hxZ, hZW, a, ha⟩ := Scheme.Modules.exists_isFreeGenerator P hx
  let s (t : Γ(E, U.val)) : Γ(M, Z.val) :=
    M.presheaf.map (homOfLE (hZW.trans h)).op
      (Scheme.Modules.tensorPullbackSection
        (b.relProjComparison ≫ (SymmetricAlgebraSheaf.gradedAlgebraData E).relProjHom)
        E U.val t)
  refine ⟨Z.val, hZW, hxZ, a, fun t ↦ ha.coeff (q.app Z.val (s t)), ?_⟩
  intro t
  exact (ha.coeff_smul (q.app Z.val (s t))).symm

end AlgebraicGeometry.SymmetricProjTautologicalCharts
