/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackTowerComparison
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackEndpoints
import all WeilConjectures.AlgebraicGeometry.Diagonal.DiagonalDerivedReductionExists

/-! # Derived reductions of integral sheaves commute with inverse image

The counit of every derived simultaneous reduction of integral pro-étale sheaves is invertible
on complexes without `ℓ`-torsion, and these complexes resolve every complex and are preserved by
inverse image. Hence derived reductions commute with inverse image
(`diagonalDerivedReduction_upperStar_comparison`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
universe u
attribute [local instance 20000] AlgebraicGeometry.ProEtale.DiagonalTraceLocalizations.ab
  AlgebraicGeometry.ProEtale.DiagonalTraceLocalizations.mod
  AlgebraicGeometry.ProEtale.DiagonalTraceLocalizations.systems

attribute [-instance] CategoryTheory.ConstantScalarRestriction.ringPreadditive
  CategoryTheory.ConstantScalarRestriction.fixedPreadditive
  CategoryTheory.ConstantScalarRestriction.ringZeroMorphisms
  CategoryTheory.ConstantScalarRestriction.fixedZeroMorphisms

open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale

attribute [local irreducible] diagonalScalarExtension diagonalForget diagonalScalarAdjunction

/-- Complexes of integral sheaves on which every power of `ℓ` acts injectively. -/
def DiagonalTorsionFree (ℓ : ℕ) {W : Scheme.{u}} (P : CochainComplex (DiagonalAb W) ℤ) : Prop :=
  ∀ (n : ℕ) (i : ℤ), Mono (ℓ ^ (n + 1) • 𝟙 (P.X i))

/-- Every complex of integral sheaves is resolved by a complex without `ℓ`-torsion. -/
theorem diagonalTorsionFree_resolution (ℓ : ℕ) [Fact ℓ.Prime] (W : Scheme.{u})
    (X : CochainComplex (DiagonalAb W) ℤ) :
    ∃ (P : CochainComplex (DiagonalAb W) ℤ) (p : P ⟶ X), DiagonalTorsionFree ℓ P ∧ QuasiIso p := by
  obtain ⟨P, p, hp, hflat, _⟩ := CochainComplex.exists_quasiIso_flat_kFlat X
  refine ⟨P, p, fun n i ↦ ?_, hp⟩
  exact flat_multiplication_mono _
    (integerUnit_mono W _ (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)) _ (hflat i)

/-- The counit of a derived reduction of integral sheaves is invertible on complexes without
`ℓ`-torsion. -/
theorem diagonalDerivedReduction_counit_isIso (ℓ : ℕ) [Fact ℓ.Prime] (W : Scheme.{u})
    [HasDerivedCategory.{u + 1} (DiagonalAb W)]
    [HasDerivedCategory.{u + 1} (DiagonalSystems ℓ W)]
    (D : DiagonalDerivedReduction ℓ (diagonalScalarExtension ℓ W))
    (P : CochainComplex (DiagonalAb W) ℤ) (hP : DiagonalTorsionFree ℓ P) :
    IsIso (D.ε.app P) := by
  let L := diagonalScalarExtension ℓ W
  let : L.Additive := scalarExtension_additive ℓ W
  let : PreservesFiniteLimits L := scalarExtension_exact ℓ W
  have : PreservesColimits L := (diagonalScalarAdjunction ℓ W).leftAdjoint_preservesColimits
  let : PreservesFiniteColimits L := inferInstance
  have hm (P : CochainComplex (DiagonalAb W) ℤ) (hP : DiagonalTorsionFree ℓ P) (n : ℕ)
      (i : ℤ) : Mono (ℓ ^ (n + 1) • 𝟙 (L.obj (P.X i))) := by
    let := hP n i
    have h : Mono (L.map (ℓ ^ (n + 1) • 𝟙 (P.X i))) := inferInstance
    rw [Functor.map_nsmul, L.map_id] at h
    exact h
  obtain ⟨T, ε, hu, _, _, hc⟩ := cochainDerivedFullExists D.ordinary.E (DiagonalTorsionFree ℓ)
    (diagonalTorsionFree_resolution ℓ W) (by
      intro P Q f hf hP hQ
      let := hf
      exact reductionTower_quasiIso ℓ L D.ordinary f (hm P hP) (hm Q hQ))
  let := hu
  let := D.universal
  let c := Functor.leftDerivedNatIso D.T T D.ε ε
    (HomologicalComplex.quasiIso (DiagonalAb W) (.up ℤ)) (Iso.refl _)
  have h : c.hom.app (DerivedCategory.Q.obj P) ≫ ε.app P = D.ε.app P := by
    dsimp only [c, Functor.leftDerivedNatIso]
    simpa only [Iso.refl_hom, NatTrans.id_app, Category.comp_id] using
      Functor.leftDerivedNatTrans_app D.T T D.ε ε
        (HomologicalComplex.quasiIso (DiagonalAb W) (.up ℤ)) (𝟙 _) P
  let := hc P hP
  rw [← h]
  infer_instance

/-- Inverse image preserves complexes without `ℓ`-torsion. -/
theorem diagonalTorsionFree_upperStar (ℓ : ℕ) {W W' : Scheme.{u}} (f : W' ⟶ W)
    (P : CochainComplex (DiagonalAb W) ℤ) (hP : DiagonalTorsionFree ℓ P) :
    DiagonalTorsionFree ℓ (((upperStar Ab.{u + 1} f).mapHomologicalComplex (.up ℤ)).obj P) := by
  intro n i
  let := hP n i
  have h : Mono ((upperStar Ab.{u + 1} f).map (ℓ ^ (n + 1) • 𝟙 (P.X i))) := inferInstance
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
  exact h

/-- Inverse image of integral pro-étale sheaves, typed on `DiagonalAb`. -/
abbrev diagonalAbPull {W W' : Scheme.{u}} (f : W' ⟶ W) : DiagonalAb W ⥤ DiagonalAb W' :=
  upperStar Ab.{u + 1} f

/-- Derived reductions of integral sheaves commute with inverse image, compatibly with the
universal counits and a given comparison `e` of the ordinary reductions. -/
theorem diagonalDerivedReduction_upperStar_comparison (ℓ : ℕ) [Fact ℓ.Prime]
    {W W' : Scheme.{u}} (f : W' ⟶ W)
    [DiagonalTraceLocalizations ℓ W] [DiagonalTraceLocalizations ℓ W']
    (D : DiagonalDerivedReduction ℓ (diagonalScalarExtension ℓ W))
    (D' : DiagonalDerivedReduction ℓ (diagonalScalarExtension ℓ W'))
    (e : D.ordinary.E ⋙ (Functor.whiskeringRight ℕᵒᵖ _ _).obj (DiagonalTrace.diagonalRlimPull ℓ f) ≅
      diagonalAbPull f ⋙ D'.ordinary.E) :
    ∃ q : D.T ⋙ ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
        (DiagonalTrace.diagonalRlimPull ℓ f)).mapDerivedCategory ≅
      (diagonalAbPull f).mapDerivedCategory ⋙ D'.T,
      ∀ P : CochainComplex (DiagonalAb W) ℤ,
        let V := (Functor.whiskeringRight ℕᵒᵖ _ _).obj (DiagonalTrace.diagonalRlimPull ℓ f)
        V.mapDerivedCategory.map (D.ε.app P) ≫
            V.mapDerivedCategoryFactors.hom.app
              ((D.ordinary.E.mapHomologicalComplex (.up ℤ)).obj P) ≫
            DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P) =
          q.hom.app (DerivedCategory.Q.obj P) ≫
            D'.T.map ((diagonalAbPull f).mapDerivedCategoryFactors.hom.app P) ≫
            D'.ε.app (((diagonalAbPull f).mapHomologicalComplex (.up ℤ)).obj P) :=
  diagonalDerivedReduction_exists_comparison ℓ _ _ _ _ D D' e (DiagonalTorsionFree ℓ)
    (DiagonalTorsionFree ℓ) (diagonalTorsionFree_resolution ℓ W)
    (diagonalDerivedReduction_counit_isIso ℓ W D)
    (diagonalDerivedReduction_counit_isIso ℓ W' D') (diagonalTorsionFree_upperStar ℓ f)

end AlgebraicGeometry.ProEtale
