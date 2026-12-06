/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Pur.PurSequenceAdjointResolutionData
public import WeilConjectures.SixFunctors.Coefficient.CoefficientOrdinaryReductionComparison
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitComplexes
import WeilConjectures.CategoryTheory.RingedToposDerivedPushforwardComposition

/-! # Derived adjoints of the ordinary sequence-site projection

For ordinary sequence-site adjoints `O` and a coefficient calculus `S`, the reduction of `S`
and the specified total limit are the derived functors of `O.pullback` and `O.p.modules`,
with the adjunction of `S` as their derived adjunction.

## Implementation details

The derived right functor is `coefficientSequenceLimit` itself, with the unit obtained from
the right-derived unit of the inverse limit after exact termwise restriction. The derived left
functor is the reduction of `S`, with the comparison transposed from the ordinary unit through
the adjunction of `S`. The derived statements are those of the ordinary quotient model of `O`.

## References

* [Stacks, Tag 06YY]
* [Stacks, Tag 07A6]
* [Stacks, Tag 0941]
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe t u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures

variable {l : ℕ} [Fact l.Prime] {E : Type u} [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] {W : Scheme.{t}}

private lemma systemKInjectives :
    Abelian.HasKInjectiveResolutions (coefficientSequenceModules l E W) := by
  have : LocallySmall.{max u (t + 1)} W.ProEt := locallySmall_max.{max u (t + 1), t, t + 1}
  let : IsGrothendieckAbelian.{max u (t + 1)} (coefficientSequenceModules l E W) :=
    (SheafOfModules.grothendieckAbelian_and_functorial_kInjective_resolutionsOfUniverses
      (coefficientSequenceTopology (Scheme.ProEt.topology W))
      (coefficientSequenceCommRingSheaf l E W)).1
  infer_instance

attribute [local instance] systemKInjectives

attribute [local implicit_reducible] coefficientSequenceLimit

/-- The localization comparison for exact termwise restriction, with the derived restriction
used in the specified total limit. -/
def coefficientSequenceRestrictionFactors :
    DerivedCategory.Q ⋙ coefficientSequenceDerivedRestriction l E W ≅
      (coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  (coefficientSequenceRestriction l E W).mapDerivedCategoryFactors

namespace PurSequenceOrdinaryAdjoints

variable (O : PurSequenceOrdinaryAdjoints l E W)

theorem unit_projection_tensor (M : scalarReductionSource l E W) (n : ℕ) :
    (O.adjunction.ofNatIsoRight O.limit).unit.app M ≫
      limit.π ((coefficientSequenceRestriction l E W).obj (O.pullback.obj M)) (op n) ≫
      (eqToIso (coefficientSequenceRestriction_evaluation l E W n)).hom.app
        (O.pullback.obj M) ≫
      (scalarReductionRestriction l E W n).map ((O.tensor n).hom.app M) =
    (purSequenceFiniteAdjunction l E W n).unit.app M := by
  have h := O.transpose M (O.pullback.obj M) (O.adjunction.unit.app M) n
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_unit] at h
  simp only [Adjunction.left_triangle_components] at h
  rw [O.projection_limit] at h
  simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Category.assoc]
  rw [← reassoc_of% h, ← Functor.map_comp]
  simp

/-- The ordinary quotient model given by ordinary sequence-site adjoints. -/
def ordinaryModel : OrdinaryQuotient.OrdinaryModel l E W where
  tensor := O.pullback
  evaluation := O.tensor
  transition M {m n} h := O.tensor_transition M m n h
  adjunction := O.adjunction.ofNatIsoRight O.limit
  unit_tensor M n V x := by
    have hu := (scalarReductionExtension_adjunction.{t, u} l E W n).choose_spec M V x
    rw [O.unit_projection_tensor M n]
    dsimp only [purSequenceFiniteAdjunction, unrestrictedIntegralTensorSection,
      unrestrictedIntegralReductionFunctor] at hu ⊢
    exact hu
  limitComparison := Functor.isoWhiskerLeft (OrdinaryQuotient.tower l E W)
    (OrdinaryQuotient.termwiseLimitComparison l E W)
  limitComparison_projection I n p :=
    OrdinaryQuotient.termwiseLimitComparison_projection l E W
      ((OrdinaryQuotient.tower l E W).obj I) n p

/-- The derived unit of the ordinary sequence direct image, with values in the specified
total limit. -/
def limitUnit :
    O.p.modules.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ coefficientSequenceLimit l E W :=
  Functor.whiskerRight (NatTrans.mapHomologicalComplex O.limit.hom (.up ℤ))
      DerivedCategory.Q ≫
    OrdinaryQuotient.systemLimitUnit l E W O.ordinaryModel
      (OrdinaryQuotient.constantLimitUnit l E W)

theorem limitUnit_app (I : CochainComplex (coefficientSequenceModules l E W) ℤ) :
    O.limitUnit.app I =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex O.limit.hom (.up ℤ)).app I) ≫
        (OrdinaryQuotient.systemLimitUnit l E W O.ordinaryModel
          (OrdinaryQuotient.constantLimitUnit l E W)).app I :=
  rfl

theorem isIso_limitUnit_app (I : CochainComplex (coefficientSequenceModules l E W) ℤ)
    [I.IsKInjective] : IsIso (O.limitUnit.app I) := by
  have := OrdinaryQuotient.systemLimitUnit_isIso l E W O.ordinaryModel
    (OrdinaryQuotient.termwiseLimitComparison l E W)
    (OrdinaryQuotient.constantLimitUnit l E W)
    (OrdinaryQuotient.constantLimitUnit_normalization l E W) I inferInstance
  have : IsIso ((NatTrans.mapHomologicalComplex O.limit.hom (.up ℤ)).app I) :=
    inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex O.limit (.up ℤ)).hom.app I))
  rw [limitUnit_app]
  infer_instance

/-- The specified total limit is the right derived functor of the ordinary direct image. -/
theorem limitUnit_isRightDerived :
    (coefficientSequenceLimit l E W).IsRightDerivedFunctor O.limitUnit
      (HomologicalComplex.quasiIso (coefficientSequenceModules l E W) (.up ℤ)) := by
  apply (CategoryTheory.derives O.p.modules).isRightDerivedFunctor_of_isIso O.limitUnit
  intro I
  have : I.obj.IsKInjective := I.property
  exact O.isIso_limitUnit_app I.obj

theorem ordinaryModel_homEquiv (Q : CochainComplex (scalarReductionSource l E W) ℤ)
    (I : CochainComplex (coefficientSequenceModules l E W) ℤ)
    (f : (O.pullback.mapHomologicalComplex (.up ℤ)).obj Q ⟶ I) :
    (O.ordinaryModel.adjunction.mapHomologicalComplex (.up ℤ)).homEquiv Q I f =
      (O.adjunction.mapHomologicalComplex (.up ℤ)).homEquiv Q I f ≫
        (NatTrans.mapHomologicalComplex O.limit.hom (.up ℤ)).app I := by
  ext i
  simp [ordinaryModel, Adjunction.homEquiv_unit, Adjunction.mapHomologicalComplex,
    Adjunction.ofNatIsoRight_unit]

/-- The adjunct of the ordinary unit followed by the derived limit unit. -/
def reductionAdjunct :
    (DerivedCategory.Q : CochainComplex (scalarReductionSource l E W) ℤ ⥤ _) ⟶
      O.pullback.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⋙
        coefficientSequenceLimit l E W :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (O.ordinaryModel.adjunction.mapHomologicalComplex (.up ℤ)).unit
      DerivedCategory.Q ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (O.pullback.mapHomologicalComplex (.up ℤ))
      (OrdinaryQuotient.systemLimitUnit l E W O.ordinaryModel
        (OrdinaryQuotient.constantLimitUnit l E W))

variable (S : CoefficientDerivedSystemCalculus l E W)

/-- The comparison of the reduction of `S` with the ordinary quotient system: the transpose,
through the adjunction of `S`, of the ordinary unit followed by the derived limit unit. -/
def reductionUnit :
    DerivedCategory.Q ⋙ S.reduction ⟶
      O.pullback.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.whiskerRight O.reductionAdjunct S.reduction ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (O.pullback.mapHomologicalComplex (.up ℤ))
      ((Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft DerivedCategory.Q S.adjunction.counit ≫
        (Functor.rightUnitor _).hom)

theorem homEquiv_reductionUnit_app (Q : CochainComplex (scalarReductionSource l E W) ℤ) :
    S.adjunction.homEquiv (DerivedCategory.Q.obj Q)
        (DerivedCategory.Q.obj ((O.pullback.mapHomologicalComplex (.up ℤ)).obj Q))
        ((O.reductionUnit S).app Q) =
      DerivedCategory.Q.map
          ((O.ordinaryModel.adjunction.mapHomologicalComplex (.up ℤ)).unit.app Q) ≫
        (OrdinaryQuotient.systemLimitUnit l E W O.ordinaryModel
          (OrdinaryQuotient.constantLimitUnit l E W)).app
            ((O.pullback.mapHomologicalComplex (.up ℤ)).obj Q) := by
  have h : (O.reductionUnit S).app Q = (S.adjunction.homEquiv _ _).symm
      (DerivedCategory.Q.map
          ((O.ordinaryModel.adjunction.mapHomologicalComplex (.up ℤ)).unit.app Q) ≫
        (OrdinaryQuotient.systemLimitUnit l E W O.ordinaryModel
          (OrdinaryQuotient.constantLimitUnit l E W)).app
            ((O.pullback.mapHomologicalComplex (.up ℤ)).obj Q)) := by
    rw [Adjunction.homEquiv_counit]
    simp [reductionUnit, reductionAdjunct]
  rw [h]
  exact (S.adjunction.homEquiv _ _).apply_symm_apply _

/-- The comparison obtained from the universal left-derived comparison is the transposed
comparison `reductionUnit`. -/
theorem reductionUnit_eq_of_homEquiv
    (ε : DerivedCategory.Q ⋙ S.reduction ⟶
      O.pullback.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (hhom : ∀ (Q : CochainComplex (scalarReductionSource l E W) ℤ)
      (I : CochainComplex (coefficientSequenceModules l E W) ℤ)
      (f : (O.pullback.mapHomologicalComplex (.up ℤ)).obj Q ⟶ I),
      S.adjunction.homEquiv (DerivedCategory.Q.obj Q) (DerivedCategory.Q.obj I)
          (ε.app Q ≫ DerivedCategory.Q.map f) =
        DerivedCategory.Q.map
            ((O.ordinaryModel.adjunction.mapHomologicalComplex (.up ℤ)).homEquiv Q I f) ≫
          (OrdinaryQuotient.systemLimitUnit l E W O.ordinaryModel
            (OrdinaryQuotient.constantLimitUnit l E W)).app I) :
    ε = O.reductionUnit S := by
  ext Q
  apply (S.adjunction.homEquiv _ _).injective
  refine Eq.trans ?_ (O.homEquiv_reductionUnit_app S Q).symm
  exact OrdinaryQuotient.reductionComparison_unit l E W O.ordinaryModel
    (OrdinaryQuotient.constantLimitUnit l E W) S.reduction S.adjunction ε hhom Q

theorem reductionUnit_spec :
    S.reduction.IsLeftDerivedFunctor (O.reductionUnit S)
        (HomologicalComplex.quasiIso (scalarReductionSource l E W) (.up ℤ)) ∧
      (∀ Q : CochainComplex (scalarReductionSource l E W) ℤ,
        Q.IsKFlatIndependentCoefficients → (∀ p : ℤ, (Q.X p).IsFlatOnSite) →
          IsIso ((O.reductionUnit S).app Q)) ∧
      (∀ (Q : CochainComplex (scalarReductionSource l E W) ℤ)
        (I : CochainComplex (coefficientSequenceModules l E W) ℤ)
        (f : (O.pullback.mapHomologicalComplex (.up ℤ)).obj Q ⟶ I),
        S.adjunction.homEquiv (DerivedCategory.Q.obj Q) (DerivedCategory.Q.obj I)
            ((O.reductionUnit S).app Q ≫ DerivedCategory.Q.map f) =
          DerivedCategory.Q.map
              ((O.ordinaryModel.adjunction.mapHomologicalComplex (.up ℤ)).homEquiv Q I f) ≫
            (OrdinaryQuotient.systemLimitUnit l E W O.ordinaryModel
              (OrdinaryQuotient.constantLimitUnit l E W)).app I) := by
  obtain ⟨ε, hε, hcomp, hhom⟩ := OrdinaryQuotient.reductionComparison_exists l E W
    O.ordinaryModel S.reduction S.adjunction
  obtain rfl := O.reductionUnit_eq_of_homEquiv S ε hhom
  exact ⟨hε, hcomp, hhom⟩

theorem reductionUnit_homNormalization (Q : CochainComplex (scalarReductionSource l E W) ℤ)
    (I : CochainComplex (coefficientSequenceModules l E W) ℤ)
    (f : (O.pullback.mapHomologicalComplex (.up ℤ)).obj Q ⟶ I) :
    S.adjunction.homEquiv (DerivedCategory.Q.obj Q) (DerivedCategory.Q.obj I)
        ((O.reductionUnit S).app Q ≫ DerivedCategory.Q.map f) =
      DerivedCategory.Q.map ((O.adjunction.mapHomologicalComplex (.up ℤ)).homEquiv Q I f) ≫
        O.limitUnit.app I := by
  rw [(O.reductionUnit_spec S).2.2 Q I f, ordinaryModel_homEquiv, limitUnit_app,
    Functor.map_comp, Category.assoc]

theorem reductionUnit_presentation (Q : CochainComplex (scalarReductionSource l E W) ℤ)
    (hQ : Q.IsKFlatIndependentCoefficients) (hflat : ∀ i : ℤ, (Q.X i).IsFlatOnSite) :
    ∃ e : S.reduction.obj (DerivedCategory.Q.obj Q) ≅
      DerivedCategory.Q.obj ((O.pullback.mapHomologicalComplex (.up ℤ)).obj Q),
      (O.reductionUnit S).app Q = (Iso.refl S.reduction).hom.app (DerivedCategory.Q.obj Q) ≫
          e.hom ∧
        CoefficientReductionPresentation l E W S.toCoefficientDerivedSystemReduction Q hQ
          ((O.pullback.mapHomologicalComplex (.up ℤ)).obj Q) e
          (fun n ↦ (NatIso.mapHomologicalComplex (O.tensor n) (.up ℤ)).app Q) := by
  have := (O.reductionUnit_spec S).2.1 Q hQ hflat
  refine ⟨asIso ((O.reductionUnit S).app Q), (Category.id_comp _).symm, ?_, ?_⟩
  · intro n
    exact OrdinaryQuotient.finiteComparison_of_unit l E W O.ordinaryModel S.reduction
      S.adjunction S.reductionEvaluation S.unit_projection (O.reductionUnit S)
      (O.reductionUnit_spec S).2.2 Q hQ hflat n
  · intro m n h
    refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
    exact O.tensor_transition (Q.X i) m n h

/-- The total limit of a complex of systems computed on a K-injective replacement of its
restricted tower. -/
def limitModel (N : CochainComplex (coefficientSequenceModules l E W) ℤ)
    (J : CochainComplex (ℕᵒᵖ ⥤ scalarReductionSource l E W) ℤ)
    (j : ((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ)).obj N ⟶ J)
    [J.IsKInjective] [QuasiIso j] :
    (coefficientSequenceLimit l E W).obj (DerivedCategory.Q.obj N) ≅
      DerivedCategory.Q.obj (((lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
        scalarReductionSource l E W).mapHomologicalComplex (.up ℤ)).obj J) :=
  (coefficientConstantTowerLimit l E W).mapIso
      (coefficientSequenceRestrictionFactors.app N ≪≫ asIso (DerivedCategory.Q.map j)) ≪≫
    purSequenceTowerLimitModel l E W J

theorem limitUnit_limitModel (I : CochainComplex (coefficientSequenceModules l E W) ℤ)
    (J : CochainComplex (ℕᵒᵖ ⥤ scalarReductionSource l E W) ℤ) [J.IsKInjective]
    (j : ((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ)).obj I ⟶ J)
    [QuasiIso j] :
    O.limitUnit.app I ≫ (Iso.refl (coefficientSequenceLimit l E W)).hom.app
        (DerivedCategory.Q.obj I) ≫ (limitModel I J j).hom =
      DerivedCategory.Q.map ((NatIso.mapHomologicalComplex O.limit (.up ℤ)).hom.app I) ≫
        DerivedCategory.Q.map (((lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
          scalarReductionSource l E W).mapHomologicalComplex (.up ℤ)).map j) := by
  have hn := (OrdinaryQuotient.constantLimitUnit l E W).naturality j
  have hnorm := OrdinaryQuotient.constantLimitUnit_normalization l E W J
  have ht := (OrdinaryQuotient.termwiseLimitComparison l E W).hom.naturality j
  dsimp only [Functor.comp_map] at hn ht
  erw [Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  simp only [limitUnit_app, limitModel, OrdinaryQuotient.systemLimitUnit, ordinaryModel,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.isoWhiskerLeft_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, asIso_hom,
    Category.assoc]
  have h1 : (coefficientConstantTowerLimit l E W).map
        ((coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.inv.app I) ≫
        (coefficientConstantTowerLimit l E W).map
          (coefficientSequenceRestrictionFactors.hom.app I ≫ DerivedCategory.Q.map j) =
      (coefficientConstantTowerLimit l E W).map (DerivedCategory.Q.map j) := by
    rw [← Functor.map_comp]
    exact congrArg (coefficientConstantTowerLimit l E W).map
      ((coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.inv_hom_id_app_assoc I _)
  rw [reassoc_of% h1, ← reassoc_of% hn]
  change _ ≫ _ ≫ _ ≫ _ ≫ (lim.rightDerivedFunctorObjQIso J).hom = _
  rw [hnorm]
  simp only [← Functor.map_comp]
  congr 1
  rw [← reassoc_of% ht, Iso.hom_inv_id_app, Category.comp_id]
  rfl


/-- The derived adjoints of ordinary sequence-site adjoints: the reduction of a coefficient
calculus and the specified total limit, with the adjunction of the calculus. -/
def derivedAdjoints : PurSequenceDerivedAdjoints l E W S O where
  L := S.reduction
  R := coefficientSequenceLimit l E W
  ε := O.reductionUnit S
  η := O.limitUnit
  left_derived := (O.reductionUnit_spec S).1
  right_derived := O.limitUnit_isRightDerived
  adjunction := S.adjunction
  left := Iso.refl _
  right := Iso.refl _
  left_model Q hQ hflat := O.reductionUnit_presentation S Q hQ hflat
  right_model I hI := by
    have := hI
    exact O.isIso_limitUnit_app I
  hom_normalization := O.reductionUnit_homNormalization S
  unit P := by
    simp
  counit N := by
    simp
  model N J j _ _ := limitModel N J j
  model_eq _ _ _ _ _ := HEq.rfl
  composition_model I _ J _ j _ :=
    ⟨OrdinaryQuotient.restricted_limit_acyclic l E W I J j, O.limitUnit_limitModel I J j⟩

end PurSequenceOrdinaryAdjoints

end WeilConjectures
