/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.TensorIsoOfMonoidal
public import WeilConjectures.PoincareDuality.Biduality.EtaleReductionDualizingUnit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ModEquivalenceMonoidal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTensorIso

/-!
# The tensor isomorphism of the reduction modulo `ℓⁿ` and the left unitors

The canonical tensor isomorphism of the reduction modulo `ℓⁿ` read on the étale site,
`(K ⊗ᴸ M)_{𝒪_E ⧸ ℓⁿ} ≅ K_{𝒪_E ⧸ ℓⁿ} ⊗ᴸ M_{𝒪_E ⧸ ℓⁿ}`
(`ProEtale.CondensedRing.etaleReductionTensorIso`), and the unit isomorphism
`(𝒪_E)_{𝒪_E ⧸ ℓⁿ} ≅ 𝒪_E ⧸ ℓⁿ` (`ProEtale.CondensedRing.etaleReductionUnitIso`) are compatible
with the left unitors (`ProEtale.CondensedRing.etaleReduction_map_leftUnitor_hom`).

The proof goes one factor of `etaleReduction = ρ ∘ ι ∘ red` at a time:
* the condensed reduction `red` is monoidal (`Functor.leftDerivedFunctorMonoidal`);
* the étale reading `ρ = Rν_* ∘ Φ` is right adjoint to `Ψ = Φ⁻¹ ∘ ν^*`, whose tensor isomorphism
  is compatible with the left unitors: `ν^*` is monoidal on derived categories, and so is `Φ`,
  the underlying equivalence of abelian categories being monoidal
  (`ProEtale.finiteCoefficientModEquivalenceFunctorMonoidal`). The transposed tensor maps of `ρ`
  are then compatible with the left unitors
  (`CategoryTheory.Adjunction.tensorTranspose_comp_map_leftUnitor_hom`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

section FiniteCoefficient

variable (X : Scheme.{u}) (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T]

/-- The tensor isomorphism of the derived equivalence `Φ` of the two finite-coefficient models
and its unit isomorphism are compatible with the left unitors. -/
lemma leftUnitality_finiteCoefficientDerivedEquivalence :
    ((finiteCoefficientModEquivalence X T).functor.mapDerivedCategoryTensorIsoOfTensorIso
      (finiteCoefficientModEquivalenceTensorIso X T)).LeftUnitality
      (finiteCoefficientDerivedEquivalenceUnitIso X T) := by
  let := finiteCoefficientModEquivalenceFunctorMonoidal X T
  have := Functor.preservesFlat_of_isEquivalence_of_tensorIso _
    (finiteCoefficientModEquivalenceTensorIso X T)
  exact Functor.leftUnitality_mapDerivedCategoryTensorIsoOfTensorIso _ _
    (fun A B ↦ (finiteCoefficientModEquivalenceFunctorMonoidal_δ X T A B).symm) _
    (finiteCoefficientModEquivalenceFunctorMonoidal_η X T).symm

end FiniteCoefficient

/-- The derived tensor comparison of the comparison pullback `ν^*` and the isomorphism
`ν^* Λ ≅ Λ` are compatible with the left unitors. -/
lemma leftUnitality_comparisonUpperStarTensorComparison (Λ : Type (u + 1)) [CommRing Λ]
    (X : Scheme.{u}) :
    Functor.TensorIso.LeftUnitality
      (asIso (ν^*(X)[ModuleCat.{u + 1} Λ]).mapDerivedCategoryTensorComparison)
      (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso Λ X) :=
  Functor.leftUnitality_mapDerivedCategoryTensorComparison _ _ rfl

namespace CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)

section Ambient

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]

/-- The unit isomorphism `Φ⁻¹ ν^* Λ ≅ Φ⁻¹ Λ ≅ Λ` of the left adjoint `Ψ = Φ⁻¹ ∘ ν^*` of the étale
reading. -/
noncomputable def ambientEtaleReadingLeftAdjointUnitIso :
    (D(ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]) ⋙
      (finiteCoefficientDerivedEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E n)).inverse).obj (𝟙_ _) ≅ 𝟙_ _ :=
  (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).inverse.mapIso
      (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso _ _) ≪≫
    ((finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).inverse.mapIso
        (finiteCoefficientDerivedEquivalenceUnitIso _ _).symm ≪≫
      ((finiteCoefficientDerivedEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E n)).unitIso.app (𝟙_ _)).symm)

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- The tensor isomorphism of the left adjoint `Ψ = Φ⁻¹ ∘ ν^*` of the étale reading is
compatible with the left unitors. -/
lemma leftUnitality_ambientEtaleReadingLeftAdjointTensorIso :
    (ambientEtaleReadingLeftAdjointTensorIso ℓ E n X).LeftUnitality
      (ambientEtaleReadingLeftAdjointUnitIso ℓ E n X) :=
  (leftUnitality_comparisonUpperStarTensorComparison (integersModPowCoeff.{u} ℓ E n) X.left).comp
    ((leftUnitality_finiteCoefficientDerivedEquivalence _ _).inverse _)

/-- The unit isomorphism `ρ Λ = Rν_* Φ Λ ≅ Rν_* Λ ≅ Λ` of the étale reading. -/
noncomputable def ambientEtaleReadingUnitIso :
    (ambientEtaleReading ℓ E n X).obj (𝟙_ _) ≅ 𝟙_ _ :=
  (R(ν_*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).mapIso
      (finiteCoefficientDerivedEquivalenceUnitIso _ _) ≪≫
    rightDerivedComparisonLowerStarUnitIso _ _

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- The transpose along `Ψ ⊣ ρ` of the inverse of the unit isomorphism of `ρ` is the unit
isomorphism of `Ψ`. -/
lemma map_ambientEtaleReadingUnitIso_inv_comp_counit_app :
    (D(ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]) ⋙
      (finiteCoefficientDerivedEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E n)).inverse).map
        (ambientEtaleReadingUnitIso ℓ E n X).inv ≫
      (ambientEtaleReadingAdjunction ℓ E n X).counit.app (𝟙_ _) =
    (ambientEtaleReadingLeftAdjointUnitIso ℓ E n X).hom := by
  have h : D(ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
        (ambientEtaleReadingUnitIso ℓ E n X).inv ≫
      (derivedComparisonAdjunction (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        X.left).counit.app _ =
      (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso _ _).hom ≫
        (finiteCoefficientDerivedEquivalenceUnitIso _ _).inv := by
    simp only [ambientEtaleReadingUnitIso, rightDerivedComparisonLowerStarUnitIso, Iso.trans_inv,
      Iso.symm_inv, Functor.mapIso_inv, asIso_hom, Functor.map_comp, Category.assoc]
    erw [Adjunction.counit_naturality, Adjunction.counit_naturality_assoc,
      Adjunction.left_triangle_components_assoc]
  rw [ambientEtaleReadingAdjunction, Adjunction.comp_counit_app, Functor.comp_map,
    ← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc]
  rfl

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- **The lax tensor structure of the étale reading is compatible with the left unitors**:
`ρ Λ ⊗ ρ A ⟶ ρ (Λ ⊗ A) ⟶ ρ A` is the unit isomorphism `ρ Λ ≅ Λ` followed by `λ_{ρ A}`. -/
lemma ambientEtaleReadingTensorMap_comp_map_leftUnitor_hom
    (A : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X.left))) :
    ambientEtaleReadingTensorMap ℓ E n X (𝟙_ _) A ≫ (ambientEtaleReading ℓ E n X).map (λ_ A).hom =
      (ambientEtaleReadingUnitIso ℓ E n X).hom ▷ _ ≫ (λ_ _).hom :=
  (ambientEtaleReadingAdjunction ℓ E n X).tensorTranspose_comp_map_leftUnitor_hom
    (leftUnitality_ambientEtaleReadingLeftAdjointTensorIso ℓ E n X) _
    (map_ambientEtaleReadingUnitIso_inv_comp_counit_app ℓ E n X) A
end Ambient

section Reduction

variable (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom]

/-- The unit isomorphism `red_n 𝒪_E ≅ 𝒪_E ⧸ ℓⁿ` of the reduction modulo `ℓⁿ` of bounded
constructible complexes: the unit comparison of the monoidal derived reduction
(`Functor.leftDerivedFunctorMonoidal`). -/
noncomputable def boundedConstructibleIntegersModPowReductionUnitIso :
    (boundedConstructible _).ι.obj
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj (𝟙_ _)) ≅ 𝟙_ _ :=
  letI := Mod.extendScalarsMonoidal (integersModPowReduction Y.left ℓ E n)
  letI := (Mod.extendScalars (integersModPowReduction Y.left ℓ E n)).leftDerivedFunctorMonoidal
  (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n).app (𝟙_ _) ≪≫
    (Functor.Monoidal.εIso _).symm

variable {Y}

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [IsSeparated Y.hom] in
/-- **The tensor isomorphism of the reduction modulo `ℓⁿ` is compatible with the left
unitors**, on the condensed side. -/
lemma boundedConstructibleIntegersModPowReduction_map_leftUnitor_hom
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructible _).ι.map
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map (λ_ K).hom) =
      (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n (𝟙_ _) K).hom ≫
        (boundedConstructibleIntegersModPowReductionUnitIso ℓ E n Y).hom ▷ _ ≫ (λ_ _).hom := by
  let := Mod.extendScalarsMonoidal (integersModPowReduction Y.left ℓ E n)
  let := (Mod.extendScalars (integersModPowReduction Y.left ℓ E n)).leftDerivedFunctorMonoidal
  have h₂ := Functor.Monoidal.map_leftUnitor
    (Mod.extendScalars (integersModPowReduction Y.left ℓ E n)).leftDerivedFunctor K.obj
  dsimp at h₂ ⊢
  simp only [boundedConstructibleIntegersModPowReductionTensorIso,
    boundedConstructibleIntegersModPowReductionUnitIso, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, tensorIso_inv, Category.assoc]
  have hc : ∀ L,
      (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n).hom.app L =
        𝟙 _ := fun _ ↦ rfl
  have hc' : ∀ L,
      (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n).inv.app L =
        𝟙 _ := fun _ ↦ rfl
  have hη : (Functor.Monoidal.εIso ((boundedConstructible
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Y.left)).ι ⋙
        L(Mod.extendScalars (integersModPowReduction Y.left ℓ E n)))).inv =
      Functor.OplaxMonoidal.η L(Mod.extendScalars (integersModPowReduction Y.left ℓ E n)) := by
    rw [Functor.Monoidal.εIso_inv, Functor.OplaxMonoidal.comp_η]
    have h : Functor.OplaxMonoidal.η
        (boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Y.left)).ι =
          𝟙 _ := rfl
    rw [h, CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  simp only [Iso.app_inv, hc, hc', hη, id_tensorHom_id]
  refine h₂.trans ?_
  simp only [asIso_hom]
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  rfl

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- The unit isomorphism of `etaleReduction` is the image under the étale reading `ρ` of the
unit isomorphism of the condensed reduction, followed by the unit isomorphism of `ρ`. -/
lemma etaleReductionUnitIso_hom :
    (etaleReductionUnitIso ℓ E n Y).hom =
      (ambientEtaleReading ℓ E n Y).map
          (boundedConstructibleIntegersModPowReductionUnitIso ℓ E n Y).hom ≫
        (ambientEtaleReadingUnitIso ℓ E n Y).hom := by
  simp only [etaleReductionUnitIso, ambientEtaleReadingUnitIso,
    boundedConstructibleIntegersModPowReductionUnitIso, ambientEtaleReading, Iso.trans_hom,
    Functor.mapIso_hom, Functor.comp_map, Functor.map_comp, Category.assoc]

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- **The canonical tensor isomorphism of the reduction modulo `ℓⁿ` is compatible with the left
unitors**: `red(λ_K)` is `red(𝒪_E ⊗ K) ≅ red(𝒪_E) ⊗ red(K)`, followed by the unit isomorphism
`red(𝒪_E) ≅ 𝒪_E ⧸ ℓⁿ` and the left unitor. -/
theorem etaleReduction_map_leftUnitor_hom
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReduction ℓ E n Y).map (λ_ K).hom =
      (etaleReductionTensorIso ℓ E n (𝟙_ _) K).hom ≫
        (etaleReductionUnitIso ℓ E n Y).hom ▷ _ ≫ (λ_ _).hom := by
  change (ambientEtaleReading ℓ E n Y).map ((boundedConstructible _).ι.map
    ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map (λ_ K).hom)) = _
  rw [boundedConstructibleIntegersModPowReduction_map_leftUnitor_hom, etaleReductionTensorIso_hom,
    etaleReductionUnitIso_hom, Functor.map_comp, Functor.map_comp, Category.assoc]
  refine congrArg ((ambientEtaleReading ℓ E n Y).map _ ≫ ·) ?_
  rw [IsIso.eq_inv_comp, comp_whiskerRight, Category.assoc,
    ← ambientEtaleReadingTensorMap_natural_left_assoc,
    ambientEtaleReadingTensorMap_comp_map_leftUnitor_hom]
  rfl

end Reduction
end CondensedRing

end AlgebraicGeometry.ProEtale
