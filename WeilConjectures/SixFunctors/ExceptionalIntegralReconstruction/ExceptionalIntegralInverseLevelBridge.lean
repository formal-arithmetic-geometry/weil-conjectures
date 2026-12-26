/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelRepresentative

/-!
# The bridge constituents of the level realization on representatives

The counit of the intrinsic equivalence, the derived inverse bridge
(`derivedInverseBridge_hom_app_Q`) and the inverse evaluation of a derived image are computed on
the image of a cochain complex, as constituents of `derivedInverseLevelNat`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization SheafOfModules

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

private local instance levelRealizationZero (W : Scheme.{u}) (n : ℕ) :
    (integralExceptionalLevel l E W n ⋙
      integralExceptionalProRealization l E W n).PreservesZeroMorphisms :=
  inferInstance

attribute [local implicit_reducible] coefficientSequenceHasDerived

section Representatives

variable {T S : Scheme.{u}} (g : T ⟶ S)
  {P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) g}
  {PS : ExceptionalProEvaluation S (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PT : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  (PD : SheafOfModules.CoefficientSystemDerivedImage.{u + 1, u, u + 1, u, u + 1, u + 2}
    (J := ProEt.topology S) (K := ProEt.topology T) _ _ _ _ _ P PS PT)
  (n : ℕ) (X : CochainComplex (coefficientSequenceModules l E S) ℤ)

/-- The map of complexes induced by the underlying functor of a factorization through
`DerivedCategory.Q`. -/
private abbrev mapOfFactors {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] {F : DerivedCategory C ⥤ DerivedCategory D}
    {f : C ⥤ D} [f.Additive]
    (_φ : DerivedCategory.Q ⋙ F ≅ f.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    {K K' : CochainComplex C ℤ} (a : K ⟶ K') :
    (f.mapHomologicalComplex (.up ℤ)).obj K ⟶ (f.mapHomologicalComplex (.up ℤ)).obj K' :=
  (f.mapHomologicalComplex (.up ℤ)).map a

private theorem step₁ :
    (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counitIso.inv.app
        _ ≫ canIotaT =
      canEvT ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counitInv
          (.up ℤ)).app (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex (.up ℤ)).obj
            (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ)).obj X))) :=
  Equivalence.mapDerivedCategory_counitIso_inv_app_rep _ _

private theorem bridgeCancel {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {W₀ W₁ W₂ W₃ : D} {Y Z : C} {a : W₀ ⟶ W₁} {b : W₁ ⟶ W₂} {q q' : W₂ ⟶ W₃}
    {e : W₃ ⟶ F.obj Y} {f : Y ⟶ Z} {f' : Z ⟶ Y} {e' : F.obj Y ⟶ W₃} (hq : q = q')
    (hf : f ≫ f' = 𝟙 _) (he : e ≫ e' = 𝟙 _) :
    a ≫ b ≫ q ≫ e ≫ F.map f ≫ F.map f' ≫ e' = a ≫ b ≫ q' := by
  rw [← F.map_comp_assoc, hf, F.map_id, Category.id_comp, he, Category.comp_id, hq]

theorem derivedInverseBridge_hom_app_Q :
    (derivedInverseBridge l E g PD).hom.app (DerivedCategory.Q.obj X) ≫
      (integralExceptionalCoordinates l E T).mapDerivedCategory.map
        ((pullbackTensorSequenceInverse l E g).mapDerivedCategoryFactors.hom.app X) ≫
      (integralExceptionalCoordinates l E T).mapDerivedCategoryFactors.hom.app
        (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ)).obj X) =
    PD.system.inverse.map
        ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X) ≫
      PD.system.inverseFactors.hom.app
        (((integralExceptionalCoordinates l E S).mapHomologicalComplex (.up ℤ)).obj X) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (ordinaryInverseBridge l E g P).hom
        (.up ℤ)).app X) := by
  simp only [derivedInverseBridge, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
    Category.comp_id, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
    Category.assoc]
  refine bridgeCancel (integralExceptionalCoordinates l E T).mapDerivedCategory ?_
    (Iso.inv_hom_id_app _ _) (Iso.inv_hom_id_app _ _)
  exact CategoryTheory.Functor.Q_map_mapHomologicalComplexCompIso _ _

private theorem invOfHomRep {C : Type*} [Category C] {P₀ P₁ Q₀ Q₁ M : C} {hom : P₀ ⟶ P₁}
    {inv : P₁ ⟶ P₀} {y : P₁ ⟶ Q₁} {x₁ : P₀ ⟶ M} {x₂ : M ⟶ Q₀} {b : Q₀ ⟶ Q₁} {bi : Q₁ ⟶ Q₀}
    (h : hom ≫ y = x₁ ≫ x₂ ≫ b) (hi : inv ≫ hom = 𝟙 _) (hb : b ≫ bi = 𝟙 _) :
    inv ≫ x₁ ≫ x₂ = y ≫ bi := by
  rw [← Category.comp_id x₂, ← hb, ← reassoc_of% h, reassoc_of% hi]

private theorem twoFunctorStep {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) {P₀ P₁ Q₀ Q₁ : C} {R₀ R₁ : D} {S₀ S₁ : E} {inv : P₀ ⟶ P₁}
    {x : P₁ ⟶ Q₁} {y : P₀ ⟶ Q₀} {b : Q₀ ⟶ Q₁} (h : inv ≫ x = y ≫ b) {ε₀ : F.obj Q₀ ⟶ R₀}
    {ε₁ : F.obj Q₁ ⟶ R₁} {b' : R₀ ⟶ R₁} (hε : F.map b ≫ ε₁ = ε₀ ≫ b') {φ₀ : G.obj R₀ ⟶ S₀}
    {φ₁ : G.obj R₁ ⟶ S₁} {b'' : S₀ ⟶ S₁} (hφ : G.map b' ≫ φ₁ = φ₀ ≫ b'') :
    G.map (F.map inv) ≫ G.map (F.map x ≫ ε₁) ≫ φ₁ = (G.map (F.map y ≫ ε₀) ≫ φ₀) ≫ b'' := by
  simp only [← G.map_comp_assoc, ← F.map_comp_assoc, h, F.map_comp, Category.assoc, hε]
  simp only [G.map_comp, Category.assoc, hφ]

/-- The inverse of the ordinary bridge on a complex, through the evaluation functor. The
objects are given explicitly so that they match the representatives `canCoordT` and `canInvT`
syntactically. -/
private abbrev bridgeInvRep :=
  mapOfFactors (PT.evaluationFactors n)
    (K := ((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj
      (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ)).obj X))
    (K' := (P.inverse.mapHomologicalComplex (.up ℤ)).obj
      (((integralExceptionalCoordinates l E S).mapHomologicalComplex (.up ℤ)).obj X))
    ((NatIso.mapHomologicalComplex (ordinaryInverseBridge l E g P) (.up ℤ)).inv.app X)

private theorem step₃ :
    (PT.evaluation n ⋙ (integralExceptionalProRealization l E T n).mapDerivedCategory).map
        ((derivedInverseBridge l E g PD).inv.app (DerivedCategory.Q.obj X)) ≫
      canInvT =
    canCoordT ≫ DerivedCategory.Q.map
      (((integralExceptionalProRealization l E T n).mapHomologicalComplex (.up ℤ)).map
        (bridgeInvRep l E g (P := P) (PT := PT) n X)) := by
  have h := invOfHomRep (derivedInverseBridge_hom_app_Q l E g PD X) (Iso.inv_hom_id_app _ _)
    (DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex (ordinaryInverseBridge l E g P)
      (.up ℤ)).app X)).hom_inv_id
  refine twoFunctorStep (PT.evaluation n)
    (integralExceptionalProRealization l E T n).mapDerivedCategory
    (b' := DerivedCategory.Q.map (bridgeInvRep l E g (P := P) (PT := PT) n X)) h ?_ ?_
  · exact (PT.evaluationFactors n).hom.naturality
      (X := ((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj
          (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ)).obj X))
      (Y := (P.inverse.mapHomologicalComplex (.up ℤ)).obj
          (((integralExceptionalCoordinates l E S).mapHomologicalComplex (.up ℤ)).obj X))
      ((NatIso.mapHomologicalComplex (ordinaryInverseBridge l E g P) (.up ℤ)).inv.app X)
  · exact (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.naturality
      (bridgeInvRep l E g (P := P) (PT := PT) n X)

private theorem repStep {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {A B At Bt Wm W Z : C} {W' Z' : D} {ηO : A ⟶ B} {ηQ : At ⟶ Bt} {Fc : A ⟶ At}
    {Gc : B ⟶ Bt} {u : Bt ⟶ Z} {v₁ : At ⟶ Wm} {v₂ : Wm ⟶ W} {m : W ⟶ Z}
    {φ₀ : G.obj W ⟶ W'} {φ₁ : G.obj Z ⟶ Z'} {m' : W' ⟶ Z'} {can : G.obj A ⟶ W'}
    {can' : G.obj B ⟶ Z'} (hn : Fc ≫ ηQ = ηO ≫ Gc) (hrep : ηQ ≫ u = v₁ ≫ v₂ ≫ m)
    (hφ : G.map m ≫ φ₁ = φ₀ ≫ m') (hcan : can = G.map (Fc ≫ v₁ ≫ v₂) ≫ φ₀)
    (hcan' : can' = G.map (Gc ≫ u) ≫ φ₁) :
    G.map ηO ≫ can' = can ≫ m' := by
  rw [hcan, hcan', ← G.map_comp_assoc, ← reassoc_of% hn, hrep]
  simp only [Category.assoc, G.map_comp, hφ]

private theorem step₄ :
    (integralExceptionalProRealization l E T n).mapDerivedCategory.map
        ((PD.inverseEvaluation n).hom.app ((coordinates l E S).functor.obj
          (DerivedCategory.Q.obj X))) ≫
      canLevT =
    canInvT ≫ DerivedCategory.Q.map
      (((integralExceptionalProRealization l E T n).mapHomologicalComplex (.up ℤ)).map
        ((NatIso.mapHomologicalComplex (P.inverseEvaluation n) (.up ℤ)).hom.app
          (((integralExceptionalCoordinates l E S).mapHomologicalComplex (.up ℤ)).obj X))) := by
  refine repStep (integralExceptionalProRealization l E T n).mapDerivedCategory
    ((PD.inverseEvaluation n).hom.naturality
      ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X))
    (PD.inverseEvaluation_rep n _)
    ((integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.naturality _) ?_ ?_
  · simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  · simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
    rfl

end Representatives

end WeilConjectures.ExceptionalIntegralReconstruction
