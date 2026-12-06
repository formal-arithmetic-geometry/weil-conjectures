/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Abelian.Flat.PreservesFlat
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategory
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalStructure
public import WeilConjectures.CategoryTheory.Monoidal.Rigid.TraceTransport
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalTerm
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassCoefficient
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassOperator

/-!
# The trace class on the point with finite coefficients

Let `Ω` be a separably closed field, `s = Spec Ω` and `Λ` a finite ring. The global sections
`RΓ(s, -) : D(s_ét, Λ) ⥤ D(Λ)` are an equivalence, quasi-inverse to the left derived functor of
the constant sheaf functor, which is braided monoidal
(`AlgebraicGeometry.Etale.constantSheaf_map_braiding_hom_δ`). Hence `RΓ(s, -)` carries the
categorical trace of an endomorphism `v` of a dualizable `P ∈ D(s_ét, Λ)` to the trace of
`RΓ(s, v)` (`AlgebraicGeometry.Etale.trace_rightDerivedGlobalSections_map_of_isSepClosed`).

This reduces the point case of the Lefschetz–Verdier formula
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.trace_globalOperator_graph_id_eq_integral`:
`X = s`, `a = 𝟙`, `c` the graph correspondence of `𝟙` with coefficient `ψ : L(𝟙)^* K ⟶ K`) to
the identification, inside `D(s_ét, Λ)`, of the integrand of the trace class with the trace of
the operator `R(𝟙)_! ψ ∘ 𝟙^♯` on `R(𝟙)_! K`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClass_graph_id`).

## Main results

- `AlgebraicGeometry.Etale.trace_rightDerivedGlobalSections_map_of_isSepClosed`: transport of
  traces along `RΓ(s, -)`.
- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.trace_globalOperator_graph_id_eq_integral`:
  the point case of the Lefschetz–Verdier formula.

## Implementation details

`AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClass_graph_id` is deduced
from the computation of the integrand on the point as the evaluation of a coevaluation
satisfying a twisted zigzag identity
(`WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag`,
`WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassCoefficient`), whose trace is
the trace of `ψ`, and from the computation of the operator `R(𝟙)_! ψ ∘ 𝟙^♯`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.trace_lowerShriekOperator_pointGraph`).
The duality data of `K` are transported from those of `R(𝟙)_! K` along `R(𝟙)_! ≅ 𝟭`. Some steps
of the first computation are not yet proved; see the implementation details of these two
modules.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory'

section ConstantSheaf

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The constant sheaf functor `Λ-Mod ⥤ Sheaf(X_ét, Λ)` is lax braided: it is the composite of
the constant presheaf functor, which is lax braided for the pointwise tensor product, and of
sheafification. -/
@[instance_reducible]
noncomputable def constantSheafLaxBraided (X : Scheme.{u}) :
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).LaxBraided := by
  let : (Functor.const X.Etaleᵒᵖ :
      ModuleCat.{u + 1} Λ ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ).LaxBraided :=
    { braided := by intros; ext; simp [Functor.LaxMonoidal.μ]; rfl }
  exact inferInstanceAs (Functor.const _ ⋙
    presheafToSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).LaxBraided

/-- The comonoidal structure of the constant sheaf functor `Λ-Mod ⥤ Sheaf(X_ét, Λ)` is
compatible with the braidings. -/
lemma constantSheaf_map_braiding_hom_δ (X : Scheme.{u}) (M N : ModuleCat.{u + 1} Λ) :
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).map (β_ M N).hom ≫
        δ (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) N M =
      δ (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) M N ≫ (β_ _ _).hom := by
  let : (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).Braided :=
    { toMonoidal := inferInstance, braided := (constantSheafLaxBraided Λ X).braided }
  rw [Functor.map_braiding]
  simp

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- Over a separably closed field the constant sheaf functor, a monoidal equivalence, preserves
flat objects. -/
instance preservesFlat_constantSheaf_of_isSepClosed :
    (constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ)).PreservesFlat :=
  Functor.preservesFlat_of_isEquivalence _

/-- The braided monoidal structure on the derived constant sheaf functor
`D(Λ) ⥤ D(s_ét, Λ)` over a separably closed field, for the derived braidings. -/
@[instance_reducible]
noncomputable def leftDerivedConstantSheafBraided :
    (constantSheaf (Spec (.of Ω)).smallEtaleTopology
      (ModuleCat.{u + 1} Λ)).leftDerivedFunctor.Braided :=
  letI := (constantSheaf (Spec (.of Ω)).smallEtaleTopology
    (ModuleCat.{u + 1} Λ)).leftDerivedFunctorMonoidal
  (constantSheaf _ _).leftDerivedFunctorBraided (constantSheaf_map_braiding_hom_δ Λ _)

/-- Over a separably closed field `Ω`, the derived global sections followed by the derived
constant sheaf functor are the identity of `D(s_ét, Λ)`, `s = Spec Ω`. -/
noncomputable def rightDerivedGlobalSectionsCompLeftDerivedConstantSheafIso :
    rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω)) ⋙
        (constantSheaf (Spec (.of Ω)).smallEtaleTopology
          (ModuleCat.{u + 1} Λ)).leftDerivedFunctor ≅ 𝟭 _ :=
  Functor.isoWhiskerRight (rightDerivedGlobalSectionsIsoMapDerivedCategoryInv _ _) _ ≪≫
    Functor.isoWhiskerLeft _ (constantSheaf _ _).leftDerivedFunctorIsoMapDerivedCategory ≪≫
    (constantSheaf _ _).asEquivalence.mapDerivedCategory.counitIso

/-- Over a separably closed field `Ω`, the derived constant sheaf functor followed by the
derived global sections is the identity of `D(Λ)`. -/
noncomputable def leftDerivedConstantSheafCompRightDerivedGlobalSectionsIso :
    (constantSheaf (Spec (.of Ω)).smallEtaleTopology
          (ModuleCat.{u + 1} Λ)).leftDerivedFunctor ⋙
        rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω)) ≅ 𝟭 _ :=
  Functor.isoWhiskerRight (constantSheaf _ _).leftDerivedFunctorIsoMapDerivedCategory _ ≪≫
    Functor.isoWhiskerLeft _ (rightDerivedGlobalSectionsIsoMapDerivedCategoryInv _ _) ≪≫
    (constantSheaf _ _).asEquivalence.mapDerivedCategory.unitIso.symm

/-- A right dual of an object `P` of the point category `D(s_ét, Λ)`, `s = Spec Ω` with `Ω`
separably closed, induced by a right dual of its global sections `RΓ(s, P)` in `D(Λ)` through
the braided derived constant sheaf functor. -/
@[instance_reducible]
noncomputable def hasRightDualOfRightDerivedGlobalSections
    (P : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    [HasRightDual ((rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).obj P)] :
    HasRightDual P :=
  letI := leftDerivedConstantSheafBraided (Ω := Ω) Λ
  let G := (constantSheaf (Spec (.of Ω)).smallEtaleTopology
    (ModuleCat.{u + 1} Λ)).leftDerivedFunctor
  let N := (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).obj P
  letI := ExactPairing.map G N Nᘁ
  @HasRightDual.mk _ _ _ _ _ (exactPairingCongrLeft (X' := G.obj N) (Y := G.obj Nᘁ)
    ((rightDerivedGlobalSectionsCompLeftDerivedConstantSheafIso Λ).app P).symm)

/-- **Transport of traces along the global sections at a geometric point**: for `Ω` separably
closed, `s = Spec Ω` and an endomorphism `v` of a dualizable `P ∈ D(s_ét, Λ)` with dualizable
global sections, the trace of `RΓ(s, v)` in `D(Λ)` is the trace of `v`, read through any
identification `RΓ(s, Λ_s) ≅ Λ`. -/
theorem trace_rightDerivedGlobalSections_map_of_isSepClosed
    {P : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    [HasRightDual P]
    [HasRightDual ((rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).obj P)]
    (v : P ⟶ P)
    (e : (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).obj (𝟙_ _) ≅ 𝟙_ _) :
    trace ((rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map v) =
      e.inv ≫ (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map (trace v) ≫
        e.hom := by
  let RΓ := rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))
  let G := (constantSheaf (Spec (.of Ω)).smallEtaleTopology
    (ModuleCat.{u + 1} Λ)).leftDerivedFunctor
  let := leftDerivedConstantSheafBraided (Ω := Ω) Λ
  let θ := rightDerivedGlobalSectionsCompLeftDerivedConstantSheafIso (Ω := Ω) Λ
  let ζ := leftDerivedConstantSheafCompRightDerivedGlobalSectionsIso (Ω := Ω) Λ
  let : HasRightDual (G.obj (RΓ.obj P)) :=
    @HasRightDual.mk _ _ _ _ (G.obj (RΓ.obj P)ᘁ) (ExactPairing.map G _ _)
  have h₁ : trace (G.map (RΓ.map v)) = trace v :=
    trace_eq_of_iso (X := G.obj (RΓ.obj P)) (X' := P) (θ.app P) _ _ (θ.hom.naturality v)
  rw [Functor.map_trace] at h₁
  let w : 𝟙_ _ ≅ 𝟙_ _ := (ζ.app (𝟙_ _)).symm ≪≫ RΓ.mapIso (Functor.Monoidal.εIso G).symm ≪≫ e
  have h₂ := inv_comp_comp_hom_eq_of_tensorUnit w (Iso.refl _) (trace (RΓ.map v))
  rw [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id] at h₂
  rw [← h₂, ← h₁]
  simp only [w, RΓ, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv, Functor.Monoidal.εIso_hom,
    Functor.Monoidal.εIso_inv, Category.assoc, Functor.map_comp]
  have hζ := ζ.hom.naturality (trace (RΓ.map v))
  simp only [Functor.comp_map, Functor.id_map, RΓ] at hζ
  rw [← reassoc_of% hζ, Iso.hom_inv_id_app_assoc]

end ConstantSheaf

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {K : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- **The integrand of the trace class on the point**: for `Ω` algebraically closed, `Λ` finite
of exponent invertible in `Ω`, `s = Spec Ω`, `K ∈ Dctf(s, Λ)` and `ψ : L(𝟙)^* K ⟶ K`, the
integrand of the trace class of the graph correspondence `(𝟙, 𝟙)` with coefficient `ψ` is the
categorical trace, in `D(s_ét, Λ)`, of its global operator before global sections
`R(𝟙)_! ψ ∘ 𝟙^♯` on `R(𝟙)_! K`. -/
theorem integrand_traceClass_graph_id [IsAlgClosed Ω] [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) (Spec (.of Ω)) K)
    (ψ : L((𝟙 (Spec (.of Ω)))^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    [IsProper (graphOfLeftDerived (a := 𝟙 (Spec (.of Ω))) (𝟙 _) (Category.comp_id _)
      ψ).fixedSchemeHom]
    [HasRightDual ((R(𝟙 (Spec (.of Ω)))_![ModuleCat.{u + 1} Λ]).obj K)] :
    ((graphOfLeftDerived (a := 𝟙 (Spec (.of Ω))) (𝟙 _) (Category.comp_id _) ψ).traceClass
        hK).integrand =
      trace (graphOfLeftDerived (a := 𝟙 (Spec (.of Ω))) (𝟙 _) (Category.comp_id _)
        ψ).lowerShriekOperator := by
  let : HasRightDual K := @HasRightDual.mk _ _ _ _ _ (exactPairingCongrLeft
    (X' := (R(𝟙 (Spec (.of Ω)))_![ModuleCat.{u + 1} Λ]).obj K)
    (Y := ((R(𝟙 (Spec (.of Ω)))_![ModuleCat.{u + 1} Λ]).obj K)ᘁ)
    ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).app K).symm)
  rw [traceClass_eq_traceClassOf, integrand_traceClassOf_pointGraph, Category.assoc,
    Category.assoc, map_evaluationKernel_comp_pointGraph, ← Category.assoc,
    trace_lowerShriekOperator_pointGraph]
  exact comp_evaluation_eq_trace_of_zigzag _ _ (pointGraph_zigzag hK ψ)

/-- **The Lefschetz–Verdier formula on the point**: let `Ω` be algebraically closed, `Λ` a finite
ring of exponent invertible in `Ω`, `s = Spec Ω`, `K ∈ Dctf(s, Λ)` and `ψ : L(𝟙)^* K ⟶ K`. The
trace of the global operator of the graph correspondence `(𝟙, 𝟙)` with coefficient `ψ` on
`RΓ(s, K)` is the integral of its trace class, `tr(ψ ∣ K) = ∫_s Tr(ψ)`. -/
theorem trace_globalOperator_graph_id_eq_integral [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) (Spec (.of Ω)) K)
    (ψ : L((𝟙 (Spec (.of Ω)))^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    [IsProper (graphOfLeftDerived (a := 𝟙 (Spec (.of Ω))) (𝟙 _) (Category.comp_id _)
      ψ).fixedSchemeHom]
    [HasRightDual
      ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) (𝟙 (Spec (.of Ω)))).obj K)] :
    trace (graphOfLeftDerived (a := 𝟙 (Spec (.of Ω))) (𝟙 _) (Category.comp_id _)
        ψ).globalOperator =
      ((graphOfLeftDerived (a := 𝟙 (Spec (.of Ω))) (𝟙 _) (Category.comp_id _) ψ).traceClass
        hK).integral := by
  let : HasRightDual ((rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).obj
      ((R(𝟙 (Spec (.of Ω)))_![ModuleCat.{u + 1} Λ]).obj K)) :=
    inferInstanceAs (HasRightDual
      ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) (𝟙 (Spec (.of Ω)))).obj K))
  let := hasRightDualOfRightDerivedGlobalSections Λ
    ((R(𝟙 (Spec (.of Ω)))_![ModuleCat.{u + 1} Λ]).obj K)
  rw [globalOperator, trace_rightDerivedGlobalSections_map_of_isSepClosed Λ _
    (rightDerivedGlobalSectionsUnitIsoOfIsSepClosed Λ Ω), BorelMooreSection.integral,
    integrand_traceClass_graph_id]

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
