/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProjectiveBundleQuotientGeometry.ProjectiveBundleQuotientData

/-!
# Construct an ordered affine comparison from its chart witnesses

This constructor isolates the conversion to the existing comparison predicate.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01OE, 01OB
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

open CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.SymmetricProjTautologicalCharts

attribute [local irreducible] Scheme.Modules.tensorPullback Scheme.Modules.tensorPullbackObj
  Scheme.Modules.tensorPullbackSectionComp Scheme.Modules.tensorPullbackSectionAdjunction
  Scheme.Modules.boundaryPullbackComparison Proj.twist Proj.unitToTwist Proj.map
  RelativeProjectiveSpace.algebra

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem comparisonLogic {α δ ε θ : Type u}
    (P Q R H : α → Prop)
    (C T : (a : α) → H a → δ → Prop)
    (K N : ε → Prop) (D : (d : ε) → K d → θ → Prop) (J : δ → θ → Prop)
    (a : α) (hp : P a) (hq : Q a) (hr : R a) (h : H a) (c : δ)
    (hc : C a h c) (ht : T a h c) (d : ε) (k : K d) (f : θ)
    (hn : N d) (hd : D d k f) (hj : J c f) :
    ∃ a, P a ∧ Q a ∧ R a ∧ ∃ (h : H a) (c : δ), C a h c ∧ T a h c ∧
      ∃ (d : ε) (k : K d) (f : θ), N d ∧ D d k f ∧ J c f :=
  ⟨a, hp, hq, hr, h, c, hc, ht, d, k, f, hn, hd, hj⟩

/-- The degree-one twist condition of `ProjectiveBundleQuotientGeometry.AffineFreeComparison`,
with the instance proofs of both gradings and the degree-one membership proof as explicit
arguments. -/
private def twistCondition {S : Scheme.{u}} {E : S.Modules} [E.IsQuasicoherent] {r : ℕ}
    {V : S.affineOpens}
    (i₁ : AddSubgroupClass (Submodule Γ(S, V.val)
      (MvPolynomial (ULift.{u} (Fin (r + 1))) Γ(S, V.val)))
      (MvPolynomial (ULift.{u} (Fin (r + 1))) Γ(S, V.val)))
    (i₂ : AddSubgroupClass (Submodule Γ(S, V.val)
      ((SymmetricAlgebraSheaf.gradedAlgebraData E).obj V))
      ((SymmetricAlgebraSheaf.gradedAlgebraData E).obj V))
    (β : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) Γ(S, V.val) →+*ᵍ
      (SymmetricAlgebraSheaf.gradedAlgebraData E).grading V)
    (m : ∀ s, s ∈ MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) Γ(S, V.val) 1 →
      β s ∈ (SymmetricAlgebraSheaf.gradedAlgebraData E).grading V 1)
    (eC : letI := i₂
      Proj ((SymmetricAlgebraSheaf.gradedAlgebraData E).grading V) ≅
        Proj.projectiveSpaceOverAffine (ULift.{u} (Fin (r + 1))) Γ(S, V.val)) : Prop :=
  letI := i₁
  letI := i₂
  ∃ t : (Scheme.Modules.tensorPullback eC.hom).obj
      (Proj.twist (MvPolynomial.homogeneousSubmodule
        (ULift.{u} (Fin (r + 1))) Γ(S, V.val)) 1) ≅
      Proj.twist ((SymmetricAlgebraSheaf.gradedAlgebraData E).grading V) 1,
    ∀ (s : MvPolynomial (ULift.{u} (Fin (r + 1))) Γ(S, V.val))
      (hs : s ∈ MvPolynomial.homogeneousSubmodule
        (ULift.{u} (Fin (r + 1))) Γ(S, V.val) 1),
      (Scheme.Modules.tensorPullback eC.hom).map (Proj.unitToTwist
        (𝒜 := MvPolynomial.homogeneousSubmodule
          (ULift.{u} (Fin (r + 1))) Γ(S, V.val)) hs) ≫ t.hom =
        ((Scheme.Modules.boundaryPullbackComparison eC.hom).app
            (Scheme.Modules.unit _) ≪≫ Scheme.Modules.pullbackObjUnitIso eC.hom).hom ≫
          Proj.unitToTwist
            (𝒜 := (SymmetricAlgebraSheaf.gradedAlgebraData E).grading V) (m s hs)

/-- `twistCondition` does not depend on its proof arguments. Stated with the head
`twistCondition` on both sides, so that the kernel compares the arguments and does not unfold
the categorical compositions. -/
private theorem twistCondition_congr {S : Scheme.{u}} {E : S.Modules} [E.IsQuasicoherent]
    {r : ℕ} {V : S.affineOpens} {i₁ i₁' i₂ i₂' β m m' eC}
    (h : twistCondition (S := S) (E := E) (r := r) (V := V) i₁ i₂ β m eC) :
    twistCondition i₁' i₂' β m' eC :=
  h

/-- The explicit ordered polynomial, twist and relative-chart witnesses give the affine
comparison predicate with precisely those witnesses. -/
theorem affineFreeComparison_mk {S : Scheme.{u}} {E : S.Modules}
    [E.IsQuasicoherent] {r : ℕ} (b : RelativeProjectiveSpace.freeModule S r ≅ E)
    (eRel : (SymmetricAlgebraSheaf.gradedAlgebraData E).relProj ≅
      RelativeProjectiveSpace.scheme S r) (V : S.affineOpens)
    (β : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) Γ(S, V.val) →+*ᵍ
      (SymmetricAlgebraSheaf.gradedAlgebraData E).grading V)
    (hbij : Function.Bijective β)
    (hC : ∀ x : Γ(S, V.val), β (MvPolynomial.C x) = algebraMap Γ(S, V.val)
      ((SymmetricAlgebraSheaf.gradedAlgebraData E).obj V) x)
    (hX : ∀ i : ULift.{u} (Fin (r + 1)), β (MvPolynomial.X i) =
      SymmetricAlgebra.ι Γ(S, V.val) (E.val.obj (op V.val))
        (b.hom.app V.val ((SheafOfModules.ιFree (R := S.ringCatSheaf) i).val.app
          (op V.val) (1 : Γ(S, V.val)))))
    (hβ : HomogeneousIdeal.irrelevant
        ((SymmetricAlgebraSheaf.gradedAlgebraData E).grading V) ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) Γ(S, V.val))).map β)
    (eC : Proj ((SymmetricAlgebraSheaf.gradedAlgebraData E).grading V) ≅
      Proj.projectiveSpaceOverAffine (ULift.{u} (Fin (r + 1))) Γ(S, V.val))
    (heC : eC.hom = Proj.map β hβ)
    (ht : ∃ t : (Scheme.Modules.tensorPullback eC.hom).obj
          (Proj.twist (MvPolynomial.homogeneousSubmodule
            (ULift.{u} (Fin (r + 1))) Γ(S, V.val)) 1) ≅
          Proj.twist ((SymmetricAlgebraSheaf.gradedAlgebraData E).grading V) 1,
        ∀ (s : MvPolynomial (ULift.{u} (Fin (r + 1))) Γ(S, V.val))
          (hs : s ∈ MvPolynomial.homogeneousSubmodule
            (ULift.{u} (Fin (r + 1))) Γ(S, V.val) 1),
          (Scheme.Modules.tensorPullback eC.hom).map (Proj.unitToTwist
            (𝒜 := MvPolynomial.homogeneousSubmodule
              (ULift.{u} (Fin (r + 1))) Γ(S, V.val)) hs) ≫ t.hom =
            ((Scheme.Modules.boundaryPullbackComparison eC.hom).app
                (Scheme.Modules.unit _) ≪≫ Scheme.Modules.pullbackObjUnitIso eC.hom).hom ≫
              Proj.unitToTwist
                (𝒜 := (SymmetricAlgebraSheaf.gradedAlgebraData E).grading V)
                (β.map_mem hs))
    (γ : MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) Γ(S, V.val) →+*ᵍ
      (RelativeProjectiveSpace.algebra S r).sectionGrade V)
    (hγ : HomogeneousIdeal.irrelevant
        ((RelativeProjectiveSpace.algebra S r).sectionGrade V) ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) Γ(S, V.val))).map γ)
    (eR : (RelativeProjectiveSpace.algebra S r).localProj V ≅
      Proj.projectiveSpaceOverAffine (ULift.{u} (Fin (r + 1))) Γ(S, V.val))
    (hnorm : ∀ x, γ x = RelativeProjectiveSpace.affinePolynomialEquiv S r V
      (MvPolynomial.rename (fun i : ULift.{u} (Fin (r + 1)) ↦ i.down) x))
    (heR : eR.hom = Proj.map γ hγ)
    (hchart : (SymmetricAlgebraSheaf.gradedAlgebraData E).relProjι V ≫ eRel.hom =
      eC.hom ≫ eR.inv ≫ ((RelativeProjectiveSpace.construction S r).restrictionIso V).inv ≫
        (RelativeProjectiveSpace.π S r ⁻¹ᵁ V.val).ι) :
    ProjectiveBundleQuotientGeometry.AffineFreeComparison r b eRel V := by
  delta ProjectiveBundleQuotientGeometry.AffineFreeComparison
  exact comparisonLogic _ _ _ _ _ _ _ _ _ _ β hbij hC hX hβ eC heC
    (twistCondition_congr (twistCondition_congr (i₁' := Submodule.addSubgroupClass)
      (i₂' := Submodule.addSubgroupClass) (m' := fun _ hs ↦ β.map_mem hs) ht))
    γ hγ eR hnorm heR hchart

end AlgebraicGeometry.SymmetricProjTautologicalCharts
