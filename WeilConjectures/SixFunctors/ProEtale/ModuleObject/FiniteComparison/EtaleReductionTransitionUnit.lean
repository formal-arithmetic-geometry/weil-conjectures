/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationReduction
public import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsCompUnit
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.DerivedAdjunctionUnit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UnitChangeOfRings
public import WeilConjectures.PoincareDuality.Biduality.EtaleReductionDualizingUnit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransition
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionTranspose
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientComparisonUnit

/-!
# The change of level of the reduction of the unit

Write `red_m` for the reduction modulo `ℓᵐ` of bounded constructible `𝒪_E`-complexes read on the
étale site (`ProEtale.CondensedRing.etaleReduction`), `u_m : red_m 𝒪_E ≅ Λ_m`
(`ProEtale.CondensedRing.etaleReductionUnitIso`) and `β : Ψ(red_{n+1} K) ≅ red_n K`
(`ProEtale.CondensedRing.etaleReductionExtendScalarsIso`) for the change of level
`Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺¹} 𝒪_E ⧸ ℓⁿ`. This file shows that the compatibility of `u` with `β` and with
the unit comparison `Ψ Λ_{n+1} ≅ Λ_n` of `Ψ` is a statement on the pro-étale site, where `Rν_*`
no longer appears
(`ProEtale.CondensedRing.map_etaleReductionUnitIso_hom_comp_eq_of_proEtale`).

## Main definitions

- `ProEtale.CondensedRing.proEtaleReductionUnitIso`: `Φ(red_m 𝒪_E) ≅ ν^* Λ_m`, through which `u_m`
  is `Rν_*` followed by the inverse of the unit of `ν^* ⊣ Rν_*`.
-/

@[expose] public section

universe u

open CategoryTheory Category Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

/-- The bookkeeping behind `map_etaleReductionUnitIso_hom_comp_eq_of_proEtale`. Let
`ν₁ ⊣ R₁`, `ν₀ ⊣ R₀` have units `η₁`, `η₀`, let `b : R₁ ⋙ Ψ ⟶ Ψ' ⋙ R₀` be the mate of
`c : ν₁ ⋙ Ψ' ≅ Ψ ⋙ ν₀`, and let `u_i ≫ η_i = R_i(P_i)`. If `Ψ'(P₁) ≫ c ≫ ν₀(e) = g ≫ P₀` and
`η₀` is a monomorphism at `o₀`, then `Ψ(u₁) ≫ e = (b ≫ R₀(g)) ≫ u₀`. -/
private lemma CategoryTheory.NatTrans.map_comp_eq_of_unit {C₁ C₀ D₁ D₀ : Type*} [Category C₁]
    [Category C₀] [Category D₁] [Category D₀] {Ψ : C₁ ⥤ C₀} {Ψ' : D₁ ⥤ D₀} {ν₁ : C₁ ⥤ D₁}
    {ν₀ : C₀ ⥤ D₀} {R₁ : D₁ ⥤ C₁} {R₀ : D₀ ⥤ C₀} (η₁ : 𝟭 C₁ ⟶ ν₁ ⋙ R₁) (η₀ : 𝟭 C₀ ⟶ ν₀ ⋙ R₀)
    (b : R₁ ⋙ Ψ ⟶ Ψ' ⋙ R₀) (c : ν₁ ⋙ Ψ' ≅ Ψ ⋙ ν₀)
    (hb : ∀ N, Ψ.map (η₁.app N) ≫ b.app (ν₁.obj N) = η₀.app (Ψ.obj N) ≫ R₀.map (c.inv.app N))
    {p₁ : D₁} {p₀ : D₀} {o₁ : C₁} {o₀ : C₀} (P₁ : p₁ ⟶ ν₁.obj o₁) (P₀ : p₀ ⟶ ν₀.obj o₀)
    (u₁ : R₁.obj p₁ ⟶ o₁) (u₀ : R₀.obj p₀ ⟶ o₀) (hu₁ : u₁ ≫ η₁.app o₁ = R₁.map P₁)
    (hu₀ : u₀ ≫ η₀.app o₀ = R₀.map P₀) (e : Ψ.obj o₁ ⟶ o₀) (g : Ψ'.obj p₁ ⟶ p₀)
    (hP : Ψ'.map P₁ ≫ c.hom.app o₁ ≫ ν₀.map e = g ≫ P₀) [Mono (η₀.app o₀)] :
    Ψ.map u₁ ≫ e = (b.app p₁ ≫ R₀.map g) ≫ u₀ := by
  rw [← cancel_mono (η₀.app o₀), assoc, assoc, hu₀]
  have hη := η₀.naturality e
  have hbP := b.naturality P₁
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hη hbP
  have hb' : η₀.app (Ψ.obj o₁) =
      Ψ.map (η₁.app o₁) ≫ b.app (ν₁.obj o₁) ≫ R₀.map (c.hom.app o₁) := by
    rw [reassoc_of% (hb o₁), ← R₀.map_comp]
    simp
  rw [hη, hb']
  simp only [assoc]
  rw [← Ψ.map_comp_assoc, hu₁, reassoc_of% hbP]
  simp only [← R₀.map_comp, hP]

/-- The bookkeeping behind `proEtaleReductionUnitIso_extendScalars_of_unit`. Let
`ζ : Φ₁ ⋙ Ψ' ⟶ Ψ ⋙ Φ₀`. If `Ψ'(b₁⁻¹) ≫ w₁ ≫ w₂ ≫ b₀ = η'`, `Ψ'(U₁) ≫ η' = ζ ≫ Φ₀(η) ≫ U₀` and
`t ≫ e₀ = Ψ(e₁) ≫ η`, then `Ψ'(Φ₁(e₁) ≫ U₁ ≫ b₁⁻¹) ≫ w₁ ≫ w₂ =
ζ ≫ Φ₀(t) ≫ Φ₀(e₀) ≫ U₀ ≫ b₀⁻¹`. -/
private lemma CategoryTheory.NatTrans.map_comp_comp_eq_app_comp {C₁ C₀ D₁ D₀ : Type*}
    [Category C₁] [Category C₀] [Category D₁] [Category D₀] {Φ₁ : C₁ ⥤ D₁} {Φ₀ : C₀ ⥤ D₀}
    {Ψ : C₁ ⥤ C₀} {Ψ' : D₁ ⥤ D₀} (ζ : Φ₁ ⋙ Ψ' ⟶ Ψ ⋙ Φ₀) {x o₁ : C₁} {y o₀ : C₀}
    {p₁ q₁ : D₁} {p₀ q₀ : D₀} (e₁ : x ⟶ o₁) (e₀ : y ⟶ o₀) (t : Ψ.obj x ⟶ y)
    (η : Ψ.obj o₁ ⟶ o₀) (U₁ : Φ₁.obj o₁ ⟶ p₁) (U₀ : Φ₀.obj o₀ ⟶ p₀) (b₁ : q₁ ≅ p₁) (b₀ : q₀ ≅ p₀)
    {r : D₀} (w₁ : Ψ'.obj q₁ ⟶ r) (w₂ : r ⟶ q₀) (η' : Ψ'.obj p₁ ⟶ p₀)
    (h₁ : Ψ'.map b₁.inv ≫ w₁ ≫ w₂ ≫ b₀.hom = η')
    (h₂ : Ψ'.map U₁ ≫ η' = ζ.app o₁ ≫ Φ₀.map η ≫ U₀) (ht : t ≫ e₀ = Ψ.map e₁ ≫ η) :
    Ψ'.map (Φ₁.map e₁ ≫ U₁ ≫ b₁.inv) ≫ w₁ ≫ w₂ = ζ.app x ≫ Φ₀.map t ≫ Φ₀.map e₀ ≫ U₀ ≫ b₀.inv := by
  have hζ := ζ.naturality e₁
  simp only [Functor.comp_obj, Functor.comp_map] at hζ
  have h₁' : Ψ'.map b₁.inv ≫ w₁ ≫ w₂ = η' ≫ b₀.inv := by rw [← h₁]; simp
  rw [Functor.map_comp, Functor.map_comp, assoc, assoc, h₁', reassoc_of% h₂, reassoc_of% hζ,
    ← Φ₀.map_comp_assoc, ← Φ₀.map_comp_assoc, ht, Φ₀.map_comp_assoc]

/-- The bookkeeping behind `finiteCoefficientDerivedEquivalenceUnitIso_extendScalars_of_transpose`.
Let `Ψ ⊣ R` and `Lc ⊣ Rc`, and let `e : Φ ⋙ Ψ ⟶ Lc ⋙ Φ'` and `i : Rc ⋙ Φ ⟶ Φ' ⋙ R` be such that
the transpose of `e` at `o₁` is `Φ` of the unit followed by `i`. Then `Ψ(u) ≫ η' = e ≫ Φ'(ηc) ≫ U'`
follows from the transposed statement `u ≫ η'ᵗ = Φ(ηcᵗ) ≫ i ≫ R(U')`. -/
private lemma CategoryTheory.Adjunction.map_comp_eq_of_transpose {M₁ M₀ P₁ P₀ : Type*}
    [Category M₁] [Category M₀] [Category P₁] [Category P₀] {Ψ : P₁ ⥤ P₀} {R : P₀ ⥤ P₁}
    (adj : Ψ ⊣ R) {Φ : M₁ ⥤ P₁} {Φ' : M₀ ⥤ P₀} {Lc : M₁ ⥤ M₀} {Rc : M₀ ⥤ M₁} (adjc : Lc ⊣ Rc)
    (e : Φ ⋙ Ψ ⟶ Lc ⋙ Φ') (i : Rc ⋙ Φ ⟶ Φ' ⋙ R) {o₁ : M₁} {o₀ : M₀} {q₁ : P₁} {q₀ : P₀}
    (he : adj.unit.app (Φ.obj o₁) ≫ R.map (e.app o₁) =
      Φ.map (adjc.unit.app o₁) ≫ i.app (Lc.obj o₁))
    (u : Φ.obj o₁ ⟶ q₁) (η' : Ψ.obj q₁ ⟶ q₀) (ηc : Lc.obj o₁ ⟶ o₀) (U' : Φ'.obj o₀ ⟶ q₀)
    (h : u ≫ adj.unit.app q₁ ≫ R.map η' =
      Φ.map (adjc.unit.app o₁ ≫ Rc.map ηc) ≫ i.app o₀ ≫ R.map U') :
    Ψ.map u ≫ η' = e.app o₁ ≫ Φ'.map ηc ≫ U' := by
  apply (adj.homEquiv _ _).injective
  have hi := i.naturality ηc
  simp only [Functor.comp_obj, Functor.comp_map] at hi
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  rw [Adjunction.unit_naturality_assoc, h, reassoc_of% he, Functor.map_comp, assoc,
    reassoc_of% hi]

namespace AlgebraicGeometry.ProEtale.CondensedRing

open PadicAlgCl (integersModPowULiftTransition integersModPowULiftTransition_surjective
  ker_integersModPowULiftTransition)
open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
  {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The reduction of the unit read on the pro-étale site: `Φ(red_m 𝒪_E) ≅ ν^* Λ_m`, through the
monoidal structure of the derived reduction, the comparison `Φ` of the finite-coefficient models
(`ProEtale.finiteCoefficientDerivedEquivalenceUnitIso`) and `ν^* Λ_m ≅ Λ_m`
(`ProEtale.DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso`). -/
noncomputable def proEtaleReductionUnitIso (m : ℕ) :
    (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E m)).functor.obj
        ((boundedConstructible _).ι.obj
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E m).obj (𝟙_ _))) ≅
      D(ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E m)]).obj (𝟙_ _) :=
  letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E m)
  letI := (Mod.extendScalars (integersModPowReduction X.left ℓ E m)).leftDerivedFunctorMonoidal
  (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E m)).functor.mapIso
      ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E m).app (𝟙_ _) ≪≫
        (Functor.Monoidal.εIso _).symm) ≪≫
    finiteCoefficientDerivedEquivalenceUnitIso _ _ ≪≫
    (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso _ X.left).symm

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- The reduction of the unit `u_m : red_m 𝒪_E ≅ Λ_m`, followed by the unit of `ν^* ⊣ Rν_*`, is
`Rν_*` of `proEtaleReductionUnitIso`. -/
@[reassoc]
lemma etaleReductionUnitIso_hom_comp_unit_app (m : ℕ) :
    (etaleReductionUnitIso ℓ E m X).hom ≫
        (derivedComparisonAdjunction (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E m))
          X.left).unit.app (𝟙_ _) =
      R(ν_*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E m)]).map
        (proEtaleReductionUnitIso ℓ E X m).hom := by
  simp [etaleReductionUnitIso, proEtaleReductionUnitIso, rightDerivedComparisonLowerStarUnitIso]

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- **The compatibility of the reductions of the unit with the change of level is a pro-étale
statement.** Suppose that `Ψ` of `Φ(red_{n+1} 𝒪_E) ≅ ν^* Λ_{n+1}` (`proEtaleReductionUnitIso`),
followed by `Ψ ν^* ≅ ν^* Ψ` (`ProEtale.comparisonUpperStarDerivedExtendScalarsIso`) and `ν^*` of the
unit comparison `Ψ Λ_{n+1} ≅ Λ_n` (`Etale.derivedExtendScalarsConstantComplexEtaIso`), is the
commutation of `Φ` with the extensions of scalars
(`ProEtale.finiteCoefficientDerivedEquivalenceExtendScalarsIso`), followed by `Φ` of the condensed
change of level `(𝒪_E ⧸ ℓⁿ) ⊗ᴸ red_{n+1} 𝒪_E ≅ red_n 𝒪_E` and by `Φ(red_n 𝒪_E) ≅ ν^* Λ_n`. Then
`Ψ(u_{n+1})`, followed by the unit comparison of `Ψ`, is `β` at `𝒪_E` followed by `u_n`. -/
theorem map_etaleReductionUnitIso_hom_comp_eq_of_proEtale (n : ℕ)
    (hP : (ProEtale.derivedExtendScalars (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).map
          (proEtaleReductionUnitIso ℓ E X (n + 1)).hom ≫
        (comparisonUpperStarDerivedExtendScalarsIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).hom.app (𝟙_ _) ≫
        D(ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
          (Etale.derivedExtendScalarsConstantComplexEtaIso
            (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
            (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).hom =
      (finiteCoefficientDerivedEquivalenceExtendScalarsIso X.left
          (PadicAlgCl.integersModPowTransition_surjective ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n)).hom.app
          ((boundedConstructible _).ι.obj
            ((boundedConstructibleIntegersModPowReduction X.left ℓ E (n + 1)).obj (𝟙_ _))) ≫
        (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
          ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n X.left).hom.app
            (𝟙_ _)) ≫
        (proEtaleReductionUnitIso ℓ E X n).hom) :
    (integersModPowDerivedExtendScalars ℓ E n X.left).map
          (etaleReductionUnitIso ℓ E (n + 1) X).hom ≫
        (Etale.derivedExtendScalarsConstantComplexEtaIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).hom =
      (etaleReductionExtendScalarsIsoApp ℓ E n X (𝟙_ _)).hom ≫
        (etaleReductionUnitIso ℓ E n X).hom := by
  have : IsIso ((derivedComparisonAdjunction (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
      X.left).unit.app (𝟙_ _)) :=
    isIso_derivedComparisonAdjunction_unit_app _ X.left (𝟙_ _)
      ⟨0, _root_.DerivedCategory.TStructure.t.isGE_of_iso
        (_root_.DerivedCategory.singleFunctorObjUnitIso _) 0⟩
  rw [etaleReductionExtendScalarsIsoApp_hom, finiteEtaleReadingExtendScalarsMap_app]
  have h := CategoryTheory.NatTrans.map_comp_eq_of_unit
    (derivedComparisonAdjunction (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E (n + 1)))
      X.left).unit
    (derivedComparisonAdjunction (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) X.left).unit
    (derivedExtendScalarsComparisonLowerStarMap
      (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left)
    (comparisonUpperStarDerivedExtendScalarsIso
      (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left)
    (map_unit_app_comp_derivedExtendScalarsComparisonLowerStarMap_app
      (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left)
    _ _ _ _ (etaleReductionUnitIso_hom_comp_unit_app ℓ E X (n + 1))
    (etaleReductionUnitIso_hom_comp_unit_app ℓ E X n)
    (Etale.derivedExtendScalarsConstantComplexEtaIso
      (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).hom
    ((finiteCoefficientDerivedEquivalenceExtendScalarsIso X.left
        (PadicAlgCl.integersModPowTransition_surjective ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n)).hom.app
        ((boundedConstructible _).ι.obj
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E (n + 1)).obj (𝟙_ _))) ≫
      (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n X.left).hom.app
          (𝟙_ _))) (by simpa only [assoc] using hP)
  refine h.trans ?_
  simp only [Functor.comp_map, Functor.map_comp, assoc]
  rfl

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [IsSeparated X.hom] in
/-- The condensed change of level `(𝒪_E ⧸ ℓⁿ) ⊗ᴸ red_{n+1} K ≅ red_n K` at the unit is compatible
with the unit comparisons of the derived reductions and of the derived change of level
(`Mod.derivedExtendScalarsCompIso_inv_app_unit_comp_η`). -/
lemma boundedConstructibleIntegersModPowReductionTransitionIso_hom_app_unit_comp_η (n : ℕ) :
    letI := Mod.extendScalarsMonoidal (integersModPowTransition X.left ℓ E n)
    letI := (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctorMonoidal
    letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E (n + 1))
    letI := (Mod.extendScalars
      (integersModPowReduction X.left ℓ E (n + 1))).leftDerivedFunctorMonoidal
    letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E n)
    letI := (Mod.extendScalars (integersModPowReduction X.left ℓ E n)).leftDerivedFunctorMonoidal
    (boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n X.left).hom.app
        (𝟙_ _) ≫ ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).app
          (𝟙_ _) ≪≫ (Functor.Monoidal.εIso _).symm).hom =
      (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctor.map
          ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E (n + 1)).app
            (𝟙_ _) ≪≫ (Functor.Monoidal.εIso _).symm).hom ≫
        Functor.OplaxMonoidal.η
          (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctor := by
  let := Mod.extendScalarsMonoidal (integersModPowTransition X.left ℓ E n)
  let := (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctorMonoidal
  let := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E (n + 1))
  let := (Mod.extendScalars (integersModPowReduction X.left ℓ E (n + 1))).leftDerivedFunctorMonoidal
  let := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E n)
  let := (Mod.extendScalars (integersModPowReduction X.left ℓ E n)).leftDerivedFunctorMonoidal
  have h₂a := Mod.derivedExtendScalarsCompIso_inv_app_unit_comp_η
    (integersModPowReduction X.left ℓ E (n + 1)) (integersModPowTransition X.left ℓ E n)
    (integersModPowReduction X.left ℓ E n)
    (integersModPowReduction_comp_integersModPowTransition X.left ℓ E n)
  have hn := (Mod.derivedExtendScalarsCompIso (integersModPowReduction X.left ℓ E (n + 1))
    (integersModPowTransition X.left ℓ E n) (integersModPowReduction X.left ℓ E n)
    (integersModPowReduction_comp_integersModPowTransition X.left ℓ E n)).inv.naturality
      (Functor.OplaxMonoidal.η (boundedConstructible _).ι)
  simp only [Functor.comp_map] at hn
  rw [boundedConstructibleIntegersModPowReductionTransitionIso_hom_app]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.Monoidal.εIso_inv, assoc,
    Iso.inv_hom_id_app_assoc, Functor.map_comp, Functor.OplaxMonoidal.comp_η]
  exact congrArg (_ ≫ ·) (((reassoc_of% hn) _).symm.trans (congrArg (_ ≫ ·) h₂a))

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [IsSeparated X.hom] in
/-- **The pro-étale compatibility of the reductions of the unit with the change of level**, the
hypothesis of `map_etaleReductionUnitIso_hom_comp_eq_of_proEtale`, follows from the statement `h₂`
on the comparison `Φ` of the finite-coefficient models: the commutation of `Φ` with the extensions
of scalars (`finiteCoefficientDerivedEquivalenceExtendScalarsIso`) at the unit, read through
`Φ Λ ≅ Λ` (`finiteCoefficientDerivedEquivalenceUnitIso`) and the unit comparison of the condensed
change of level, is the unit comparison `Ψ Λ_{n+1} ≅ Λ_n` of the pro-étale change of level
(`ProEtale.derivedExtendScalarsUnitIso`). The corresponding statement for the comparison `ν^*` is
`ProEtale.map_mapDerivedCategoryComparisonUpperStarUnitIso_inv_comp`, and the condensed change of
level of the reductions is compatible with the unit comparisons by
`Mod.derivedExtendScalarsCompIso_inv_app_unit_comp_η`. -/
theorem proEtaleReductionUnitIso_extendScalars_of_unit (n : ℕ)
    (h₂ : letI := Mod.extendScalarsMonoidal (integersModPowTransition X.left ℓ E n)
      letI := (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctorMonoidal
      (ProEtale.derivedExtendScalars (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).map
          (finiteCoefficientDerivedEquivalenceUnitIso X.left
            (PadicAlgCl.integersModPow ℓ E (n + 1))).hom ≫
          (ProEtale.derivedExtendScalarsUnitIso
            (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
            (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).hom =
        (finiteCoefficientDerivedEquivalenceExtendScalarsIso X.left
          (PadicAlgCl.integersModPowTransition_surjective ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n)).hom.app (𝟙_ _) ≫
        (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
          (Functor.OplaxMonoidal.η
            (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctor) ≫
        (finiteCoefficientDerivedEquivalenceUnitIso X.left (PadicAlgCl.integersModPow ℓ E n)).hom) :
    (ProEtale.derivedExtendScalars (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).map
          (proEtaleReductionUnitIso ℓ E X (n + 1)).hom ≫
        (comparisonUpperStarDerivedExtendScalarsIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).hom.app (𝟙_ _) ≫
        D(ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
          (Etale.derivedExtendScalarsConstantComplexEtaIso
            (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
            (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).hom =
      (finiteCoefficientDerivedEquivalenceExtendScalarsIso X.left
          (PadicAlgCl.integersModPowTransition_surjective ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n)).hom.app
          ((boundedConstructible _).ι.obj
            ((boundedConstructibleIntegersModPowReduction X.left ℓ E (n + 1)).obj (𝟙_ _))) ≫
        (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
          ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n X.left).hom.app
            (𝟙_ _)) ≫
        (proEtaleReductionUnitIso ℓ E X n).hom := by
  let := Mod.extendScalarsMonoidal (integersModPowTransition X.left ℓ E n)
  let := (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctorMonoidal
  exact CategoryTheory.NatTrans.map_comp_comp_eq_app_comp
    (finiteCoefficientDerivedEquivalenceExtendScalarsIso X.left
      (PadicAlgCl.integersModPowTransition_surjective ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n)).hom _ _ _ _ _ _ _ _ _ _ _
    (map_mapDerivedCategoryComparisonUpperStarUnitIso_inv_comp _ _ X.left) h₂
    (boundedConstructibleIntegersModPowReductionTransitionIso_hom_app_unit_comp_η ℓ E X n)

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType X.hom] in
/-- **The statement `h₂` of `proEtaleReductionUnitIso_extendScalars_of_unit` in transposed form.**
Under `Ψ ⊣ Res`, `h₂` follows from: `Φ Λ_{n+1} ≅ Λ_{n+1}`
(`finiteCoefficientDerivedEquivalenceUnitIso`) followed by the transpose `Λ_{n+1} ⟶ Res Λ_n` of
the unit comparison of the pro-étale `Ψ` is `Φ` of the transpose `𝒪 ⟶ Res 𝒪'` of the unit
comparison of the condensed change of level, followed by the commutation of `Φ` with the
restrictions of scalars (`finiteCoefficientDerivedEquivalenceComapIso`) and `Res` of
`Φ Λ_n ≅ Λ_n`. The transpose of the commutation of `Φ` with the extensions of scalars is
`unit_app_comp_map_finiteCoefficientDerivedEquivalenceExtendScalarsIso_hom_app`. -/
theorem finiteCoefficientDerivedEquivalenceUnitIso_extendScalars_of_transpose (n : ℕ)
    (h : letI := Mod.extendScalarsMonoidal (integersModPowTransition X.left ℓ E n)
      letI := (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctorMonoidal
      (finiteCoefficientDerivedEquivalenceUnitIso X.left
          (PadicAlgCl.integersModPow ℓ E (n + 1))).hom ≫
        (ProEtale.derivedExtendScalarsAdjunction
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).unit.app (𝟙_ _) ≫
        (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X.left)
          (integersModPowULiftTransition.{u + 1} ℓ E n)).map
          (ProEtale.derivedExtendScalarsUnitIso
            (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
            (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).hom =
      (finiteCoefficientDerivedEquivalence X.left
          (PadicAlgCl.integersModPow ℓ E (n + 1))).functor.map
          ((Mod.derivedExtendMapDerivedCategoryAdjunction
              (integersModPowTransition X.left ℓ E n)).unit.app (𝟙_ _) ≫
            (Mod.comap (integersModPowTransition X.left ℓ E n)).mapDerivedCategory.map
              (Functor.OplaxMonoidal.η
                (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctor)) ≫
        (finiteCoefficientDerivedEquivalenceComapIso X.left
          (PadicAlgCl.integersModPowTransition ℓ E n)).hom.app (𝟙_ _) ≫
        (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X.left)
          (integersModPowULiftTransition.{u + 1} ℓ E n)).map
          (finiteCoefficientDerivedEquivalenceUnitIso X.left
            (PadicAlgCl.integersModPow ℓ E n)).hom) :
    letI := Mod.extendScalarsMonoidal (integersModPowTransition X.left ℓ E n)
    letI := (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctorMonoidal
    (ProEtale.derivedExtendScalars (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).map
          (finiteCoefficientDerivedEquivalenceUnitIso X.left
            (PadicAlgCl.integersModPow ℓ E (n + 1))).hom ≫
        (ProEtale.derivedExtendScalarsUnitIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).hom =
      (finiteCoefficientDerivedEquivalenceExtendScalarsIso X.left
          (PadicAlgCl.integersModPowTransition_surjective ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n)).hom.app (𝟙_ _) ≫
        (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
          (Functor.OplaxMonoidal.η
            (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctor) ≫
        (finiteCoefficientDerivedEquivalenceUnitIso X.left (PadicAlgCl.integersModPow ℓ E n)).hom :=
  CategoryTheory.Adjunction.map_comp_eq_of_transpose
    (ProEtale.derivedExtendScalarsAdjunction
      (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left)
    (Mod.derivedExtendMapDerivedCategoryAdjunction (integersModPowTransition X.left ℓ E n))
    (finiteCoefficientDerivedEquivalenceExtendScalarsIso X.left
      (PadicAlgCl.integersModPowTransition_surjective ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n)).hom
    (finiteCoefficientDerivedEquivalenceComapIso X.left
      (PadicAlgCl.integersModPowTransition ℓ E n)).hom
    (unit_app_comp_map_finiteCoefficientDerivedEquivalenceExtendScalarsIso_hom_app X.left
      (PadicAlgCl.integersModPowTransition_surjective ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n) (𝟙_ _)) _ _ _ _ h

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType X.hom] in
/-- **The transposed statement `h₂ᵗ`**, the hypothesis of
`finiteCoefficientDerivedEquivalenceUnitIso_extendScalars_of_transpose`. It follows from its
abelian counterpart (`finiteCoefficientModEquivalenceUnitIso_hom_comp_unit_app_comp_map_η`): the
identification `Φ_{n+1} 𝒪 ≅ Λ_{n+1}`
(`finiteCoefficientModEquivalenceUnitIso`) followed by the unit map `Λ_{n+1} ⟶ Res Λ_n` of the
extension of scalars of sheaves is the unit map `𝒪 ⟶ Res 𝒪'` of the condensed change of level read
through the equivalence, followed by the commutation of the equivalences with the restrictions of
scalars (`finiteCoefficientModEquivalenceComapIso`) and `Res(Φ_n 𝒪' ≅ Λ_n)`. -/
theorem finiteCoefficientDerivedEquivalenceUnitIso_transpose (n : ℕ) :
    letI := Mod.extendScalarsMonoidal (integersModPowTransition X.left ℓ E n)
    letI := (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctorMonoidal
    (finiteCoefficientDerivedEquivalenceUnitIso X.left
        (PadicAlgCl.integersModPow ℓ E (n + 1))).hom ≫
      (ProEtale.derivedExtendScalarsAdjunction
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).unit.app (𝟙_ _) ≫
      (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X.left)
        (integersModPowULiftTransition.{u + 1} ℓ E n)).map
        (ProEtale.derivedExtendScalarsUnitIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).hom =
    (finiteCoefficientDerivedEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E (n + 1))).functor.map
        ((Mod.derivedExtendMapDerivedCategoryAdjunction
            (integersModPowTransition X.left ℓ E n)).unit.app (𝟙_ _) ≫
          (Mod.comap (integersModPowTransition X.left ℓ E n)).mapDerivedCategory.map
            (Functor.OplaxMonoidal.η
              (Mod.extendScalars (integersModPowTransition X.left ℓ E n)).leftDerivedFunctor)) ≫
      (finiteCoefficientDerivedEquivalenceComapIso X.left
        (PadicAlgCl.integersModPowTransition ℓ E n)).hom.app (𝟙_ _) ≫
      (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X.left)
        (integersModPowULiftTransition.{u + 1} ℓ E n)).map
        (finiteCoefficientDerivedEquivalenceUnitIso X.left
          (PadicAlgCl.integersModPow ℓ E n)).hom := by
  let := Mod.extendScalarsMonoidal (integersModPowTransition X.left ℓ E n)
  have := ProEtale.preservesKFlatQuasiIso_extendScalars
    (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
    (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left
  have hP := Adjunction.derivedAdjunction_unit_app_comp_map_leftDerivedFunctorObjUnitIso
    (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X.left)
      (integersModPowULiftTransition.{u + 1} ℓ E n))
  have hC := Adjunction.derivedAdjunction_unit_app_comp_map_leftDerivedFunctorObjUnitIso
    (Mod.extendRestrictAdjunction (integersModPowTransition X.left ℓ E n))
  have h₄ := Functor.mapDerivedCategoryObjUnitIso_hom_comp_mapDerivedCategoryUnitMap
    (finiteCoefficientModEquivalenceComapIso X.left (PadicAlgCl.integersModPowTransition ℓ E n))
    _ _ _ _ (finiteCoefficientModEquivalenceUnitIso_hom_comp_unit_app_comp_map_η X.left
      (PadicAlgCl.integersModPowTransition ℓ E n))
  exact (congrArg (_ ≫ ·) hP).trans (h₄.trans
    (congrArg (fun t ↦ (finiteCoefficientDerivedEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E (n + 1))).functor.map t ≫ _) hC.symm))

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- **The reductions of the unit are compatible with the change of level** (`hU`): `Ψ` of
`u_{n+1} : red_{n+1} 𝒪_E ≅ Λ_{n+1}`, followed by the unit comparison `Ψ Λ_{n+1} ≅ Λ_n`, is `β`
at `𝒪_E` followed by `u_n`. -/
theorem map_etaleReductionUnitIso_hom_comp_eq (n : ℕ) :
    (integersModPowDerivedExtendScalars ℓ E n X.left).map
          (etaleReductionUnitIso ℓ E (n + 1) X).hom ≫
        (Etale.derivedExtendScalarsConstantComplexEtaIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) X.left).hom =
      (etaleReductionExtendScalarsIsoApp ℓ E n X (𝟙_ _)).hom ≫
        (etaleReductionUnitIso ℓ E n X).hom :=
  map_etaleReductionUnitIso_hom_comp_eq_of_proEtale ℓ E X n
    (proEtaleReductionUnitIso_extendScalars_of_unit ℓ E X n
      (finiteCoefficientDerivedEquivalenceUnitIso_extendScalars_of_transpose ℓ E X n
        (finiteCoefficientDerivedEquivalenceUnitIso_transpose ℓ E X n)))

end AlgebraicGeometry.ProEtale.CondensedRing
