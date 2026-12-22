/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Braided.Adjunction
public import WeilConjectures.PoincareDuality.Biduality.Integral
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTensorUnit

/-!
# The tensor isomorphism of the reduction modulo `ℓⁿ` and the braidings

The canonical tensor isomorphism of the reduction modulo `ℓⁿ` read on the étale site,
`(K ⊗ᴸ M)_{𝒪_E ⧸ ℓⁿ} ≅ K_{𝒪_E ⧸ ℓⁿ} ⊗ᴸ M_{𝒪_E ⧸ ℓⁿ}`
(`ProEtale.CondensedRing.etaleReductionTensorIso`), is compatible with the Koszul braidings
(`ProEtale.CondensedRing.etaleReduction_map_braiding_hom`): on the `𝒪_E` side the braiding
`ProEtale.CondensedRing.PadicIntegersRingObj.boundedConstructibleBraiding` of bounded
constructible complexes,
on the étale side
`DerivedCategory.braidedCategory'`.

As for the left unitors, the proof goes one factor of `etaleReduction = ρ ∘ ι ∘ red` at a time:
the derived reduction is braided (`Functor.leftDerivedFunctor_map_braiding_hom_δ`), and so are
`ν^*` and `Φ` on derived categories, hence the left adjoint `Ψ = Φ⁻¹ ∘ ν^*` of the étale reading
`ρ`, whose transposed tensor maps are then compatible with the braidings
(`CategoryTheory.Adjunction.tensorTranspose_comp_map_braiding_hom`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [local instance] DerivedCategory.braidedCategory'

namespace AlgebraicGeometry.ProEtale

/-- The tensor isomorphism of the derived equivalence `Φ` of the two finite-coefficient models
is compatible with the braidings. -/
lemma braiding_finiteCoefficientDerivedEquivalence (X : Scheme.{u}) (T : Type)
    [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T] [Finite T] :
    ((finiteCoefficientModEquivalence X T).functor.mapDerivedCategoryTensorIsoOfTensorIso
      (finiteCoefficientModEquivalenceTensorIso X T)).Braiding := by
  let := finiteCoefficientModEquivalenceFunctorMonoidal X T
  have := Functor.preservesFlat_of_isEquivalence_of_tensorIso _
    (finiteCoefficientModEquivalenceTensorIso X T)
  exact Functor.braiding_mapDerivedCategoryTensorIsoOfTensorIso _ _
    (fun A B ↦ (finiteCoefficientModEquivalenceFunctorMonoidal_δ X T A B).symm)
    (finiteCoefficientModEquivalenceFunctorMonoidal_map_braiding_hom_δ X T)

/-- The derived tensor comparison of the comparison pullback `ν^*` is compatible with the
braidings. -/
lemma braiding_comparisonUpperStarTensorComparison (Λ : Type (u + 1)) [CommRing Λ]
    (X : Scheme.{u}) :
    Functor.TensorIso.Braiding
      (asIso (ν^*(X)[ModuleCat.{u + 1} Λ]).mapDerivedCategoryTensorComparison) := by
  refine Functor.braiding_mapDerivedCategoryTensorComparison _ fun F G ↦ ?_
  let : (ν_*(X)[ModuleCat.{u + 1} Λ]).LaxBraided := by
    unfold comparisonLowerStar
    exact Functor.sheafPushforwardContinuousLaxBraided _ _ _ _
  convert ((comparisonAdjunction (ModuleCat.{u + 1} Λ) X).leftAdjointOplaxMonoidal_δ_braiding
    F G).symm using 3

namespace CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)

section Ambient

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- **The lax tensor structure of the étale reading is compatible with the braidings**:
`ρ A ⊗ ρ B ⟶ ρ (A ⊗ B) ⟶ ρ (B ⊗ A)` is `β_{ρ A, ρ B}` followed by `ρ B ⊗ ρ A ⟶ ρ (B ⊗ A)`. -/
lemma ambientEtaleReadingTensorMap_comp_map_braiding_hom
    (A B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X.left))) :
    ambientEtaleReadingTensorMap ℓ E n X A B ≫ (ambientEtaleReading ℓ E n X).map (β_ A B).hom =
      (β_ _ _).hom ≫ ambientEtaleReadingTensorMap ℓ E n X B A :=
  (ambientEtaleReadingAdjunction ℓ E n X).tensorTranspose_comp_map_braiding_hom
    ((braiding_comparisonUpperStarTensorComparison _ _).comp
      ((braiding_finiteCoefficientDerivedEquivalence _ _).inverse _)) A B

end Ambient

section Reduction

attribute [local instance] PadicIntegersRingObj.boundedConstructibleBraiding

variable {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom]

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [IsSeparated Y.hom] in
/-- **The tensor isomorphism of the reduction modulo `ℓⁿ` is compatible with the braidings**, on
the condensed side. -/
lemma boundedConstructibleIntegersModPowReduction_map_braiding_hom
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructible _).ι.map
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map (β_ K M).hom) ≫
      (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n M K).hom =
    (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n K M).hom ≫ (β_ _ _).hom := by
  let := Mod.extendScalarsMonoidal (integersModPowReduction Y.left ℓ E n)
  have h := (Mod.extendScalars
      (integersModPowReduction Y.left ℓ E n)).leftDerivedFunctor_map_braiding_hom_δ
    (Mod.extendScalars_map_braiding_hom_δ (integersModPowReduction Y.left ℓ E n)) K.obj M.obj
  rw [Functor.leftDerivedFunctorMonoidal_δ, Functor.leftDerivedFunctorMonoidal_δ] at h
  simp only [boundedConstructibleIntegersModPowReductionTensorIso, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, tensorIso_inv, Category.assoc]
  have hc : ∀ L,
      (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n).hom.app L =
        𝟙 _ := fun _ ↦ rfl
  have hc' : ∀ L,
      (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n).inv.app L =
        𝟙 _ := fun _ ↦ rfl
  simp only [Iso.app_inv, hc, hc', id_tensorHom_id, asIso_hom]
  erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.id_comp]
  exact h

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- **The canonical tensor isomorphism of the reduction modulo `ℓⁿ` is compatible with the
braidings**: `red(β_{K, M}) ≫ red(M ⊗ K ≅ red M ⊗ red K) = red(K ⊗ M ≅ red K ⊗ red M) ≫ β`. -/
theorem etaleReduction_map_braiding_hom
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReduction ℓ E n Y).map (β_ K M).hom ≫ (etaleReductionTensorIso ℓ E n M K).hom =
      (etaleReductionTensorIso ℓ E n K M).hom ≫ (β_ _ _).hom := by
  change (ambientEtaleReading ℓ E n Y).map ((boundedConstructible _).ι.map
    ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map (β_ K M).hom)) ≫ _ = _
  rw [etaleReductionTensorIso_hom, etaleReductionTensorIso_hom, ← Functor.map_comp_assoc,
    boundedConstructibleIntegersModPowReduction_map_braiding_hom, Functor.map_comp,
    Category.assoc, Category.assoc]
  refine congrArg ((ambientEtaleReading ℓ E n Y).map _ ≫ ·) ?_
  rw [IsIso.eq_inv_comp, ← Category.assoc, ambientEtaleReadingTensorMap_comp_map_braiding_hom,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rfl

end Reduction

end CondensedRing

end AlgebraicGeometry.ProEtale
