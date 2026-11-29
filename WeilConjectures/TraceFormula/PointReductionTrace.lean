/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Rigid.TraceTransport
public import WeilConjectures.PoincareDuality.Biduality.Reduction
public import WeilConjectures.TraceFormula.IntegralReductionIterate
public import WeilConjectures.TraceFormula.PointConstantModule

/-!

# The reduction modulo `ℓⁿ` on the point preserves traces

Let `s = Spec k` with `k` separably closed. The reduction modulo `ℓⁿ` on the point followed by the
derived global sections, `N ↦ RΓ(s, N_{𝒪_E ⧸ ℓⁿ})`
(`ProEtale.CondensedRing.PadicIntegersRingObj.pointReduction`), carries the categorical trace of
an endomorphism of a dualizable `N ∈ Dᵇc(s)⟦𝒪_E⟧`, a scalar `a ∈ 𝒪_E`, to the trace of the
corresponding endomorphism in `D(𝒪_E ⧸ ℓⁿ)`, the scalar `a mod ℓⁿ`
(`ProEtale.CondensedRing.PadicIntegersRingObj.trace_eq_algebraMap_of_pointReduction`).

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

attribute [local instance] boundedConstructibleBraiding DerivedCategory.braidedCategory'

section SepClosed

variable [IsSepClosed k]

variable (k) in
/-- The reduction modulo `ℓⁿ` on the point, read in `D(𝒪_E ⧸ ℓⁿ)`, is the sections over the point
of the reduction in the ambient derived category of module objects over `(𝒪_E ⧸ ℓⁿ)̲`. -/
noncomputable def pointReductionSectionsIso :
    pointReduction ℓ k E n ≅
      integersModPowReductionAmbient ℓ E n (point k) ⋙
        (pointModuleSections ℓ k E n).mapDerivedCategory :=
  sorry

variable (k) in
/-- The comparison `c RΓ(s, N_{𝒪_E ⧸ ℓⁿ}) ⟶ N ⊗ᴸ (𝒪_E ⧸ ℓⁿ)̲` between the constant module objects
on the sections of the reduction and the reduction, given by the counit of `c ⊣ Γ(s, -)`. -/
noncomputable def pointReductionCounit :
    pointReduction ℓ k E n ⋙ (pointConstantModule ℓ k E n).leftDerivedFunctor ⟶
      integersModPowReductionAmbient ℓ E n (point k) :=
  sorry

instance isIso_pointReductionCounit_app
    (N : Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧) :
    IsIso ((pointReductionCounit ℓ k E n).app N) :=
  sorry

/-- The reduction on the point sends the scalar `a ∈ 𝒪_E` on the unit to the scalar
`a mod ℓⁿ`. -/
lemma pointReduction_map_integersUnitEndRingHom_comp (a : integers ℓ E.1)
    {Y : DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))}
    (φ : (pointReduction ℓ k E n).obj (𝟙_ _) ⟶ Y) :
    (pointReduction ℓ k E n).map (integersUnitEndRingHom ℓ k E a).asHom ≫ φ =
      integersModPowCoeffMk ℓ E n a • φ :=
  sorry

omit [IsSepClosed k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- Composing with the scalar `c` on the unit of `D(R)` is multiplying by `c`. -/
lemma _root_.DerivedCategory.comp_algebraMap_tensorUnit {R : Type (u + 1)} [CommRing R] (c : R)
    {Y : DerivedCategory (ModuleCat.{u + 1} R)} (φ : Y ⟶ 𝟙_ _) :
    φ ≫ (algebraMap R (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} R)))) c).asHom = c • φ := by
  rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom, Linear.comp_smul,
    Category.comp_id]

variable (k) in
/-- The reduction on the point sends the unit to the unit. -/
noncomputable def pointReductionUnitIso :
    (pointReduction ℓ k E n).obj (𝟙_ _) ≅
      𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))) :=
  sorry

/-- The derived constant module objects are faithful on the endomorphisms of the unit. -/
lemma injective_leftDerivedPointConstantModule_unitEnd :
    letI := leftDerivedPointConstantModuleBraided ℓ k E n
    Function.Injective fun t : 𝟙_ (DerivedCategory (ModuleCat.{u + 1}
        (integersModPowCoeff.{u} ℓ E.1 n))) ⟶ 𝟙_ _ ↦
      Functor.LaxMonoidal.ε (pointConstantModule ℓ k E n).leftDerivedFunctor ≫
        (pointConstantModule ℓ k E n).leftDerivedFunctor.map t ≫
          Functor.OplaxMonoidal.η (pointConstantModule ℓ k E n).leftDerivedFunctor :=
  sorry

end SepClosed

/-- **The reduction modulo `ℓⁿ` carries integral traces on the point to traces modulo `ℓⁿ`**: if
an isomorphism `RΓ(s, N_{𝒪_E ⧸ ℓⁿ}) ≅ M` intertwines the reduction of an endomorphism `f` of a
dualizable `N ∈ Dᵇc(s)⟦𝒪_E⟧` with an endomorphism `g` of a dualizable `M ∈ D(𝒪_E ⧸ ℓⁿ)`, and the
trace of `f` is the scalar `a ∈ 𝒪_E`, then the trace of `g` is the reduction of `a` modulo `ℓⁿ`. -/
theorem trace_eq_algebraMap_of_pointReduction [IsSepClosed k]
    {N : Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧} [HasRightDual N]
    {M : DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))} [HasRightDual M]
    (f : N ⟶ N) (g : M ⟶ M) (e : (pointReduction ℓ k E n).obj N ≅ M)
    (h : (pointReduction ℓ k E n).map f ≫ e.hom = e.hom ≫ g) (a : integers ℓ E.1)
    (ha : trace f = (integersUnitEndRingHom ℓ k E a).asHom) :
    trace g = (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
      (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
      (integersModPowCoeffMk ℓ E n a)).asHom := by
  let := leftDerivedIntegersModPowReductionBraided ℓ E n (point k)
  let := leftDerivedPointConstantModuleBraided ℓ k E n
  have hγ : (pointReduction ℓ k E n).map (integersUnitEndRingHom ℓ k E a).asHom ≫
      (pointReductionUnitIso ℓ k E n).hom = (pointReductionUnitIso ℓ k E n).hom ≫
        (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
          (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
          (integersModPowCoeffMk ℓ E n a)).asHom :=
    (pointReduction_map_integersUnitEndRingHom_comp ℓ E n a _).trans
      (DerivedCategory.comp_algebraMap_tensorUnit _ _).symm
  have h₁ := MonoidalCategory.trace_transport (integersModPowReductionAmbient ℓ E n (point k))
    (pointConstantModule ℓ k E n).leftDerivedFunctor (pointReduction ℓ k E n)
    (pointReductionCounit ℓ k E n) f g e h
  have h₂ := MonoidalCategory.unit_transport (integersModPowReductionAmbient ℓ E n (point k))
    (pointConstantModule ℓ k E n).leftDerivedFunctor (pointReduction ℓ k E n)
    (pointReductionCounit ℓ k E n) (integersUnitEndRingHom ℓ k E a).asHom _
    (pointReductionUnitIso ℓ k E n) hγ
  exact injective_leftDerivedPointConstantModule_unitEnd ℓ E n (h₁.trans ((congrArg
    (fun x ↦ Functor.LaxMonoidal.ε (integersModPowReductionAmbient ℓ E n (point k)) ≫
      (integersModPowReductionAmbient ℓ E n (point k)).map x ≫
        Functor.OplaxMonoidal.η (integersModPowReductionAmbient ℓ E n (point k))) ha).trans h₂))

/-- If an isomorphism `RΓ(s, N_{𝒪_E ⧸ ℓⁿ}) ≅ M` intertwines the reduction of an endomorphism `f`
of a dualizable `N ∈ Dᵇc(s)⟦𝒪_E⟧` with an endomorphism `g` of a dualizable `M ∈ D(𝒪_E ⧸ ℓⁿ)`,
then the trace of `f` is a scalar `a ∈ 𝒪_E` and the trace of `g` is its reduction modulo `ℓⁿ`. -/
theorem exists_trace_eq_and_trace_eq_of_pointReduction [IsSepClosed k]
    {N : Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧} [HasRightDual N]
    {M : DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))} [HasRightDual M]
    (f : N ⟶ N) (g : M ⟶ M) (e : (pointReduction ℓ k E n).obj N ≅ M)
    (h : (pointReduction ℓ k E n).map f ≫ e.hom = e.hom ≫ g) :
    ∃ a : integers ℓ E.1, trace f = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace g = (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
        (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
        (integersModPowCoeffMk ℓ E n a)).asHom := by
  obtain ⟨a, ha⟩ := surjective_integersUnitEndRingHom ℓ k E (End.of (trace f))
  replace ha : trace f = (integersUnitEndRingHom ℓ k E a).asHom := by rw [ha]
  exact ⟨a, ha, trace_eq_algebraMap_of_pointReduction ℓ E n f g e h a ha⟩

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
