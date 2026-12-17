/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistTensor
import all WeilConjectures.CategoryTheory.Ringed.Site.RingedSiteDualityMaps
import all WeilConjectures.SmoothPurity.CanonicalCoefficient.CanonicalCoefficientCompositionLaws
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSiteFiniteFree

/-!
# Levels of the unit constraint of coefficient towers

The unit constraint `tensorUnitIso : O ⊗ - ≅ 𝟭` of strict systems is the left unitor of the
chosen normalized tensor model of the system calculus. We compute it on K-flat representatives,
and read it at level `n` through the tensor evaluation `(b.calculus S).tensorEvaluation n` and the
total-tensor models of the level `n` tensor product.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.unitComplex`: the coefficient module of strict
  systems in degree zero.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelUnitIso`: the level `n` evaluation of the
  coefficient unit is the localization of the level `n` evaluation of `unitComplex`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_modelTensorUnitIso_hom_app_Q`: on a K-flat
  complex `P`, the unit constraint is the localization of scalar multiplication `O ⊗ P ⟶ P`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_tensorUnitIso_levelModel`: at level `n`, on
  a K-flat complex `P` with flat terms, the unit constraint is the localization of scalar
  multiplication `ev_n O ⊗ ev_n P ⟶ ev_n P` on pure tensors of level `n` sections.

## Implementation details

The level `n` closed structures `(b.calculus S).levelClosed n` carry no normalization of their
unit or unitors, so the level formula is stated through the total-tensor models instead of a
level left unitor. The system computation uses the left unitor model of a ringed-site duality
model (`CategoryTheory.ringedSiteTensorCoherence`) and the uniqueness of total-tensor models
(`WeilConjectures.CanonicalCoefficient.tensorModels_unique`); the level computation uses the
tensor comparison model of the evaluation, whose ordinary part is the identity on sections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe c v r u

open CategoryTheory Opposite

namespace WeilConjectures.SemilinearSections

variable {C : Type c} [Category.{v} C] (J : GrothendieckTopology C)
  [EssentiallySmall.{max c v r} C]
  (B : ℕ → Sheaf J CommRingCat.{max c v r}) (τ : ∀ n : ℕ, B (n + 1) ⟶ B n)

/-- The inverse of the ordinary tensor evaluation sends the level pure tensor of two sections to
the pure tensor of the same sections. -/
theorem ordinaryEvaluationTensor_inv_tensorSection (n : ℕ)
    (M N : Systems.{c, v, max c v r} J B τ) (U : Cᵒᵖ) (x : M.val.obj (op (n, U.unop)))
    (y : N.val.obj (op (n, U.unop))) :
    (ordinaryEvaluationTensor.{c, v, r} J B τ n M N).inv.val.app U
        (tensorSection.{c, v, r} J (B n) ((evaluation.{c, v, max c v r} J B τ n).obj M)
          ((evaluation.{c, v, max c v r} J B τ n).obj N) U x y) =
      tensorSection.{c, v, r} (coefficientSequenceTopology J)
        (systemRing.{c, v, max c v r} J B τ) M N (op (n, U.unop)) x y := by
  have h := (ordinaryEvaluationTensor_existsUnique.{c, v, r} J B τ n).exists.choose_spec M N U
    x y x y _ HEq.rfl HEq.rfl HEq.rfl
  rw [← h]
  exact congrArg (fun k ↦ k.val.app U (tensorSection.{c, v, r} (coefficientSequenceTopology J)
    (systemRing.{c, v, max c v r} J B τ) M N (op (n, U.unop)) x y))
    (ordinaryEvaluationTensor.{c, v, r} J B τ n M N).hom_inv_id

/-- The chain map of a tensor comparison model of the level `n` evaluation whose ordinary
comparison is the identity on sections (`ordinaryEvaluationTensor`) sends a level pure tensor
in a total summand to the pure tensor of the same sections. -/
theorem TensorComparisonModel.chain_tensorSummand_tensorSection (n : ℕ)
    {A : Closed.{c, v, r} (coefficientSequenceTopology J) (systemRing.{c, v, max c v r} J B τ)}
    {A' : Closed.{c, v, r} J (B n)}
    {T : Models.{c, v, r} (coefficientSequenceTopology J)
      (systemRing.{c, v, max c v r} J B τ) A}
    {T' : Models.{c, v, r} J (B n) A'}
    {μ : A.tensor ⋙ (evaluation.{c, v, max c v r} J B τ n).mapDerivedCategory ≅
      ((evaluation.{c, v, max c v r} J B τ n).mapDerivedCategory.prod
        (evaluation.{c, v, max c v r} J B τ n).mapDerivedCategory) ⋙ A'.tensor}
    (M : TensorComparisonModel.{c, v, r} (coefficientSequenceTopology J) J
      (systemRing.{c, v, max c v r} J B τ) (B n) (evaluation.{c, v, max c v r} J B τ n)
      A A' T T' μ)
    (hM : ∀ X Y : Systems.{c, v, max c v r} J B τ,
      M.ordinary X Y = ordinaryEvaluationTensor.{c, v, r} J B τ n X Y)
    (P Q : CochainComplex (Systems.{c, v, max c v r} J B τ) ℤ) (p q k : ℤ) (h : p + q = k)
    (U : Cᵒᵖ) (x : (P.X p).val.obj (op (n, U.unop))) (y : (Q.X q).val.obj (op (n, U.unop))) :
    ((M.chain P Q).f k).val.app U
        ((tensorSummand.{c, v, r} J (B n)
          (((evaluation.{c, v, max c v r} J B τ n).mapHomologicalComplex (.up ℤ)).obj P)
          (((evaluation.{c, v, max c v r} J B τ n).mapHomologicalComplex (.up ℤ)).obj Q)
          p q k h).val.app U
          (tensorSection.{c, v, r} J (B n) ((evaluation.{c, v, max c v r} J B τ n).obj (P.X p))
            ((evaluation.{c, v, max c v r} J B τ n).obj (Q.X q)) U x y)) =
      (tensorSummand.{c, v, r} (coefficientSequenceTopology J)
        (systemRing.{c, v, max c v r} J B τ) P Q p q k h).val.app (op (n, U.unop))
        (tensorSection.{c, v, r} (coefficientSequenceTopology J)
          (systemRing.{c, v, max c v r} J B τ) (P.X p) (Q.X q) (op (n, U.unop)) x y) := by
  have hs := congrArg (fun f ↦ f.val.app U
      (tensorSection.{c, v, r} J (B n) ((evaluation.{c, v, max c v r} J B τ n).obj (P.X p))
        ((evaluation.{c, v, max c v r} J B τ n).obj (Q.X q)) U x y))
    (M.summand P Q p q k h)
  rw [hM] at hs
  refine hs.trans ?_
  exact congrArg (fun z ↦ (tensorSummand.{c, v, r} (coefficientSequenceTopology J)
      (systemRing.{c, v, max c v r} J B τ) P Q p q k h).val.app (op (n, U.unop)) z)
    (ordinaryEvaluationTensor_inv_tensorSection.{c, v, r} J B τ n (P.X p) (Q.X q) U x y)

/-- Composing the chain map of a tensor comparison model of the level `n` evaluation, whose
ordinary comparison is `ordinaryEvaluationTensor`, with the level `n` evaluation of a chain map
`m` out of a total tensor product: on a level pure tensor in a total summand, this is `m` on the
pure tensor of the same sections. -/
theorem TensorComparisonModel.chain_comp_map_tensorSummand_tensorSection (n : ℕ)
    {A : Closed.{c, v, r} (coefficientSequenceTopology J) (systemRing.{c, v, max c v r} J B τ)}
    {A' : Closed.{c, v, r} J (B n)}
    {T : Models.{c, v, r} (coefficientSequenceTopology J)
      (systemRing.{c, v, max c v r} J B τ) A}
    {T' : Models.{c, v, r} J (B n) A'}
    {μ : A.tensor ⋙ (evaluation.{c, v, max c v r} J B τ n).mapDerivedCategory ≅
      ((evaluation.{c, v, max c v r} J B τ n).mapDerivedCategory.prod
        (evaluation.{c, v, max c v r} J B τ n).mapDerivedCategory) ⋙ A'.tensor}
    (M : TensorComparisonModel.{c, v, r} (coefficientSequenceTopology J) J
      (systemRing.{c, v, max c v r} J B τ) (B n) (evaluation.{c, v, max c v r} J B τ n)
      A A' T T' μ)
    (hM : ∀ X Y : Systems.{c, v, max c v r} J B τ,
      M.ordinary X Y = ordinaryEvaluationTensor.{c, v, r} J B τ n X Y)
    (P Q R : CochainComplex (Systems.{c, v, max c v r} J B τ) ℤ)
    (m : (totalTensor.{c, v, r} (coefficientSequenceTopology J)
      (systemRing.{c, v, max c v r} J B τ)).obj (P, Q) ⟶ R) (p q k : ℤ) (h : p + q = k)
    (U : Cᵒᵖ) (x : (P.X p).val.obj (op (n, U.unop))) (y : (Q.X q).val.obj (op (n, U.unop))) :
    ((M.chain P Q ≫ ((evaluation.{c, v, max c v r} J B τ n).mapHomologicalComplex (.up ℤ)).map
        m).f k).val.app U
        ((tensorSummand.{c, v, r} J (B n)
          (((evaluation.{c, v, max c v r} J B τ n).mapHomologicalComplex (.up ℤ)).obj P)
          (((evaluation.{c, v, max c v r} J B τ n).mapHomologicalComplex (.up ℤ)).obj Q)
          p q k h).val.app U
          (tensorSection.{c, v, r} J (B n) ((evaluation.{c, v, max c v r} J B τ n).obj (P.X p))
            ((evaluation.{c, v, max c v r} J B τ n).obj (Q.X q)) U x y)) =
      (m.f k).val.app (op (n, U.unop))
        ((tensorSummand.{c, v, r} (coefficientSequenceTopology J)
          (systemRing.{c, v, max c v r} J B τ) P Q p q k h).val.app (op (n, U.unop))
          (tensorSection.{c, v, r} (coefficientSequenceTopology J)
            (systemRing.{c, v, max c v r} J B τ) (P.X p) (Q.X q) (op (n, U.unop)) x y)) :=
  congrArg (fun z ↦ (m.f k).val.app (op (n, U.unop)) z)
    (M.chain_tensorSummand_tensorSection J B τ n hM P Q p q k h U x y)

end WeilConjectures.SemilinearSections

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open SpTowerClasses WeilConjectures

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The coefficient module of strict systems, as a complex in degree zero. -/
abbrev unitComplex (S : Scheme.{u}) : CochainComplex (SpTowerShriek.S l E S) ℤ :=
  (HomologicalComplex.single _ (.up ℤ) 0).obj (coefficient S (Arings l E S))

/-- The unit constraint built from a normalized tensor model `N` of strict systems, transported
along an identification of its closed structure with `C`; `tensorUnitIso` is the case of the
chosen model of the system calculus. -/
def modelTensorUnitIso (S : Scheme.{u})
    (N : SemilinearSections.NormalizedTensorModel.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology S)) (systemRing l E S))
    (C : SemilinearSections.Closed.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology S)) (systemRing l E S))
    (h : N.closed = C) :
    (Functor.curry.obj C.tensor).obj (unit S (Arings l E S)) ≅ 𝟭 _ :=
  letI := N.closed.monoidal
  (h ▸ ((Functor.curry.obj (MonoidalCategory.tensor _)).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _ ≪≫
        (RingedSiteDualityModel.unitIso.{u + 1, u, u + 1, u + 2} N).symm) ≪≫
      NatIso.ofComponents (fun K ↦ MonoidalCategoryStruct.leftUnitor K) fun f ↦ by simp) :
    (Functor.curry.obj C.tensor).obj (unit S (Arings l E S)) ≅ 𝟭 _)

/-- `tensorUnitIso` is `modelTensorUnitIso` for the chosen normalized tensor model. -/
theorem tensorUnitIso_eq_modelTensorUnitIso (b : SpTowerShriek.Base l E) (S : Scheme.{u}) :
    tensorUnitIso l E b S = modelTensorUnitIso l E S (b.tensorNormalization S).some.val
      (b.calculus S).closed (b.tensorNormalization S).some.property :=
  rfl

/-- The coefficient complex of strict systems is K-flat. -/
theorem unitComplex_isKFlat (b : SpTowerShriek.Base l E) (S : Scheme.{u}) :
    CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology S)) (R := systemRing l E S)
      (unitComplex l E S) :=
  (b.tensorNormalization S).some.val.unitKFlat

/-- On a K-flat complex `P` of strict systems, the unit constraint built from a normalized tensor
model is, through the total-tensor model of the tensor product, the localization of a chain map
`O ⊗ P ⟶ P` given by scalar multiplication on pure tensors. -/
theorem exists_modelTensorUnitIso_hom_app_Q (S : Scheme.{u})
    (N : SemilinearSections.NormalizedTensorModel.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology S)) (systemRing l E S))
    (C : SemilinearSections.Closed.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology S)) (systemRing l E S))
    (h : N.closed = C)
    (T : SemilinearSections.Models.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology S)) (systemRing l E S) C)
    (P : CochainComplex (SpTowerShriek.S l E S) ℤ)
    (hu : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology S)) (R := systemRing l E S)
      (unitComplex l E S))
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology S)) (R := systemRing l E S) P) :
    ∃ m : (SemilinearSections.totalTensor.{u + 1, u, u + 1}
        (coefficientSequenceTopology (Scheme.ProEt.topology S)) (systemRing l E S)).obj
          (unitComplex l E S, P) ⟶ P,
      (∀ (k : ℤ) (hk : 0 + k = k) (U : (ℕ × S.ProEt)ᵒᵖ)
          (a : (systemRing l E S).obj.obj U) (x : (P.X k).val.obj U),
        (m.f k).val.app U
          ((SemilinearSections.tensorSummand.{u + 1, u, u + 1} _ _ (unitComplex l E S) P 0 k k
            hk).val.app U
            (SemilinearSections.tensorSection.{u + 1, u, u + 1} _ _ _ _ U
              ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
                (coefficient S (Arings l E S))).inv.val.app U a) x)) = a • x) ∧
      (modelTensorUnitIso l E S N C h).hom.app (DerivedCategory.Q.obj P) =
        (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ C T (unitComplex l E S) P hu
          hP).inv ≫ DerivedCategory.Q.map m := by
  subst h
  obtain rfl := CanonicalCoefficient.tensorModels_unique _ _ _ T N.models
  obtain ⟨K, hK⟩ := CategoryTheory.ringedSiteTensorCoherence _ _ N
  obtain ⟨m, hgen, hm⟩ := K.leftUnitor_model P hP
  refine ⟨m.hom, fun k hk U a x ↦ hgen k hk U a x, (Iso.eq_inv_comp _).2 ?_⟩
  refine Eq.trans ?_ ((congrArg (fun i ↦ i.hom ≫ _) (K.tensorIso_both _ P hu hP)).symm.trans hm)
  exact congrArg (fun g ↦ (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ N.closed
    N.models (unitComplex l E S) P hu hP).hom ≫ N.closed.tensor.map (Prod.mkHom g (𝟙 _)) ≫
      (N.closed.monoidal.leftUnitor (DerivedCategory.Q.obj P)).hom)
    ((Category.id_comp _).trans (congrArg Iso.inv hK.symm))

/-- The coefficient complex of strict systems has flat terms. -/
theorem unitComplex_flatTerms (S : Scheme.{u}) :
    SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology S)) (systemRing l E S)
      (unitComplex l E S) := by
  intro p
  by_cases hp : p = 0
  · subst hp
    exact SheafOfModules.isFlatOnSite_of_iso _
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (coefficient S (Arings l E S))).symm
      (SheafOfModules.isFlatOnSite_unit _)
  · exact SheafOfModules.isFlatOnSite_of_isZero _
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ p hp)

/-- The level `n` evaluation of the coefficient unit of strict systems is the level `n`
evaluation of the coefficient complex. -/
def levelUnitIso (S : Scheme.{u}) (n : ℕ) :
    (SpTowerShriek.Ev l E S n).obj (unit S (Arings l E S)) ≅
      DerivedCategory.Q.obj
        (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj (unitComplex l E S)) :=
  (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E S n)).app (unitComplex l E S)

/-- **Level `n` of the unit constraint.** Let `P` be a K-flat complex of strict systems with
flat terms. At level `n`, through the total-tensor models of the level and system tensor
products and the tensor evaluation, the unit constraint `O ⊗ P ≅ P` is the localization of the
chain map `ev_n (O ⊗ P) ⟶ ev_n P` induced by a chain map `O ⊗ P ⟶ P` which is scalar
multiplication on pure tensors. -/
theorem exists_tensorUnitIso_levelChain (b : SpTowerShriek.Base l E) (S : Scheme.{u}) (n : ℕ)
    (P : CochainComplex (SpTowerShriek.S l E S) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology S)) (R := systemRing l E S) P)
    (hPf : SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology S)) (systemRing l E S) P) :
    ∃ m : (SemilinearSections.totalTensor.{u + 1, u, u + 1}
        (coefficientSequenceTopology (Scheme.ProEt.topology S)) (systemRing l E S)).obj
          (unitComplex l E S, P) ⟶ P,
      (∀ (k : ℤ) (hk : 0 + k = k) (U : (ℕ × S.ProEt)ᵒᵖ)
          (a : (systemRing l E S).obj.obj U) (x : (P.X k).val.obj U),
        (m.f k).val.app U
          ((SemilinearSections.tensorSummand.{u + 1, u, u + 1} _ _ (unitComplex l E S) P 0 k k
            hk).val.app U
            (SemilinearSections.tensorSection.{u + 1, u, u + 1} _ _ _ _ U
              ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
                (coefficient S (Arings l E S))).inv.val.app U a) x)) = a • x) ∧
      (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ ((b.calculus S).levelClosed n)
          ((b.calculus S).levelTensorModels n)
          (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj (unitComplex l E S))
          (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj P)
          (((b.calculus S).tensorEvaluationModel n).kflat _ (unitComplex_isKFlat l E b S)
            (unitComplex_flatTerms l E S))
          (((b.calculus S).tensorEvaluationModel n).kflat _ hP hPf)).hom ≫
        ((b.calculus S).levelClosed n).tensor.map (Prod.mkHom (levelUnitIso l E S n).inv
          ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E S n)).inv.app P)) ≫
        ((b.calculus S).tensorEvaluation n).inv.app
          (DerivedCategory.Q.obj (unitComplex l E S), DerivedCategory.Q.obj P) ≫
        (SpTowerShriek.Ev l E S n).map
          ((tensorUnitIso l E b S).hom.app (DerivedCategory.Q.obj P)) ≫
        (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E S n)).hom.app P =
      DerivedCategory.Q.map
        (((b.calculus S).tensorEvaluationModel n).chain (unitComplex l E S) P ≫
          ((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).map m) := by
  obtain ⟨m, hgen, hsys⟩ := exists_modelTensorUnitIso_hom_app_Q l E S
    (b.tensorNormalization S).some.val _ (b.tensorNormalization S).some.property
    (b.calculus S).tensorModels P (unitComplex_isKFlat l E b S) hP
  refine ⟨m, hgen, ?_⟩
  have hsys' : (tensorUnitIso l E b S).hom.app (DerivedCategory.Q.obj P) =
      (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ (b.calculus S).closed
        (b.calculus S).tensorModels (unitComplex l E S) P (unitComplex_isKFlat l E b S)
          hP).inv ≫ DerivedCategory.Q.map m := hsys
  have key : (SpTowerShriek.Ev l E S n).map
      ((tensorUnitIso l E b S).hom.app (DerivedCategory.Q.obj P)) ≫
        (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E S n)).hom.app P =
      (SpTowerShriek.Ev l E S n).map
        (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ (b.calculus S).closed
          (b.calculus S).tensorModels (unitComplex l E S) P (unitComplex_isKFlat l E b S)
            hP).inv ≫
        (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E S n)).hom.app _ ≫
          DerivedCategory.Q.map
            (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).map m) := by
    refine (congrArg (fun f ↦ (SpTowerShriek.Ev l E S n).map f ≫
      (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E S n)).hom.app P) hsys').trans ?_
    refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg _
      ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E S n)).hom.naturality m)
  refine (congrArg (fun f ↦ (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _
      ((b.calculus S).levelClosed n) ((b.calculus S).levelTensorModels n)
      (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj (unitComplex l E S))
      (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj P)
      (((b.calculus S).tensorEvaluationModel n).kflat _ (unitComplex_isKFlat l E b S)
        (unitComplex_flatTerms l E S))
      (((b.calculus S).tensorEvaluationModel n).kflat _ hP hPf)).hom ≫
    ((b.calculus S).levelClosed n).tensor.map (Prod.mkHom (levelUnitIso l E S n).inv
      ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E S n)).inv.app P)) ≫
    ((b.calculus S).tensorEvaluation n).inv.app
      (DerivedCategory.Q.obj (unitComplex l E S), DerivedCategory.Q.obj P) ≫ f) key).trans ?_
  rw [Functor.map_comp, ← ((b.calculus S).tensorEvaluationModel n).derived (unitComplex l E S) P
    (unitComplex_isKFlat l E b S) hP (unitComplex_flatTerms l E S) hPf]
  simp only [levelUnitIso, Iso.app_inv, Category.assoc]

/-- **Level `n` of the unit constraint.** Let `P` be a K-flat complex of strict systems with
flat terms. At level `n`, through the total-tensor models of the level and system tensor
products, the tensor evaluation and `levelUnitIso`, the unit constraint `O ⊗ P ≅ P` is the
localization of a chain map `ev_n O ⊗ ev_n P ⟶ ev_n P` which is scalar multiplication on pure
tensors of level `n` sections. -/
theorem exists_tensorUnitIso_levelModel (b : SpTowerShriek.Base l E) (S : Scheme.{u}) (n : ℕ)
    (P : CochainComplex (SpTowerShriek.S l E S) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology S)) (R := systemRing l E S) P)
    (hPf : SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology S)) (systemRing l E S) P) :
    ∃ m : (SemilinearSections.totalTensor.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
        (SpTowerShriek.B l E S n)).obj
          (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj (unitComplex l E S),
            ((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj P) ⟶
          ((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj P,
      (∀ (k : ℤ) (hk : 0 + k = k) (U : S.ProEtᵒᵖ)
          (a : (systemRing l E S).obj.obj (op (n, U.unop))) (x : (P.X k).val.obj (op (n, U.unop))),
        (m.f k).val.app U
          ((SemilinearSections.tensorSummand.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
            (SpTowerShriek.B l E S n)
            (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj (unitComplex l E S))
            (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj P) 0 k k hk).val.app U
            (SemilinearSections.tensorSection.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
              (SpTowerShriek.B l E S n)
              ((SpTowerShriek.ev l E S n).obj ((unitComplex l E S).X 0))
              ((SpTowerShriek.ev l E S n).obj (P.X k)) U
              ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
                (coefficient S (Arings l E S))).inv.val.app (op (n, U.unop)) a) x)) =
          (a • x : (P.X k).val.obj (op (n, U.unop)))) ∧
      (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ ((b.calculus S).levelClosed n)
          ((b.calculus S).levelTensorModels n)
          (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj (unitComplex l E S))
          (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj P)
          (((b.calculus S).tensorEvaluationModel n).kflat _ (unitComplex_isKFlat l E b S)
            (unitComplex_flatTerms l E S))
          (((b.calculus S).tensorEvaluationModel n).kflat _ hP hPf)).hom ≫
        ((b.calculus S).levelClosed n).tensor.map (Prod.mkHom (levelUnitIso l E S n).inv
          ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E S n)).inv.app P)) ≫
        ((b.calculus S).tensorEvaluation n).inv.app
          (DerivedCategory.Q.obj (unitComplex l E S), DerivedCategory.Q.obj P) ≫
        (SpTowerShriek.Ev l E S n).map
          ((tensorUnitIso l E b S).hom.app (DerivedCategory.Q.obj P)) ≫
        (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E S n)).hom.app P =
      DerivedCategory.Q.map m := by
  obtain ⟨m, hgen, h⟩ := exists_tensorUnitIso_levelChain l E b S n P hP hPf
  refine ⟨((b.calculus S).tensorEvaluationModel n).chain (unitComplex l E S) P ≫
    ((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).map m, fun k hk U a x ↦ ?_, h⟩
  rw [SemilinearSections.TensorComparisonModel.chain_comp_map_tensorSummand_tensorSection
    _ _ _ n ((b.calculus S).tensorEvaluationModel n)
    ((b.calculus S).tensorEvaluationModel_ordinary n) (unitComplex l E S) P P m 0 k k hk U
    ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
      (coefficient S (Arings l E S))).inv.val.app (op (n, U.unop)) a) x]
  exact hgen k hk (op (n, U.unop)) a x

end AlgebraicGeometry.ProEtale.SpTowerCalculus
