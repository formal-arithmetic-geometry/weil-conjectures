/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralReconstructionInterfaces
public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseImageBridge

/-!
# The proper/open system word as the system operations

For a compactification `c` of `f : X ⟶ Y`, systems `s` and any choice of system operations `o`,
the system word `s.left = coordinates ⋙ (j_! then Rg_*) on pro-étale systems ⋙ coordinates⁻¹`
is identified with `Operations.shriek o c.i ⋙ Operations.push o c.g` (`systemLeftBridge`).

## Main definitions

* `derivedInverseBridge`: the derived inverse image of an ordinary pro-étale image agrees with
  sequence pullback in quotient coordinates, localizing `ordinaryInverseBridge`.
* `openBridge`, `properBridge`: open extension and proper direct image agree with the system
  operations, by uniqueness of adjoints.
* `systemLeftBridge`: the system word is the composite of the system operations.
* `leftTransport`: the transport record of `s` with the proper/open shift transported from the
  shifts of the system operations (`supportShift`).

## Main statements

* `systemLeftBridge_commShift`: for `leftTransport`, `systemLeftBridge` commutes with shifts.

## Implementation details

The proper/open shift is transported along `supportComparison`, the conjugate of
`systemLeftBridge` by the coordinate equivalences; conjugating back recovers
`systemLeftBridge` (`conjugateBack_conjugateComparison`), and the units and counits of the
coordinate equivalences commute with shifts.

## References

* [Zheng, Construction 5.25 and Proposition 5.24]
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
open IntegralSystemRealization

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- The derived ordinary-image inverse image agrees with sequence pullback in coordinates. -/
def derivedInverseBridge {T S : Scheme.{u}} (g : T ⟶ S)
    {P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g}
    {PS : ExceptionalProEvaluation S (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)}
    {PT : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)}
    (PD : SheafOfModules.CoefficientSystemDerivedImage.{u + 1, u, u + 1, u, u + 1, u + 2}
      (J := ProEt.topology S) (K := ProEt.topology T) _ _ _ _ _ P PS PT) :
    (coordinates l E S).functor ⋙ PD.system.inverse ≅
      pull l E g ⋙ (coordinates l E T).functor := by
  let cS := (integralExceptionalCoordinates l E S).asEquivalence.functor
  let cT := (integralExceptionalCoordinates l E T).asEquivalence.functor
  have : cS.Additive := inferInstanceAs (integralExceptionalCoordinates l E S).Additive
  have : cT.Additive := inferInstanceAs (integralExceptionalCoordinates l E T).Additive
  let e : DerivedCategory.Q ⋙ (coordinates l E S).functor ⋙ PD.system.inverse ≅
      DerivedCategory.Q ⋙ pull l E g ⋙ (coordinates l E T).functor :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight cS.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ PD.system.inverseFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (ordinaryInverseBridge l E g P) (.up ℤ) ≪≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).symm) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ cT.mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (pullbackTensorSequenceInverse l E g).mapDerivedCategoryFactors.symm _ ≪≫
      Functor.associator _ _ _
  exact Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
    _ _ _ _ e

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

/-- The pro-étale open extension, in coordinates, is the system open extension. -/
def openBridge (s : Systems l E c) (o : Operations l E) :
    (coordinates l E X).functor ⋙ s.properOpen.val.derivedOpen ⋙
        (coordinates l E c.Z).inverse ≅ Operations.shriek l E o c.i :=
  let adj := ((coordinates l E X).toAdjunction.comp
    s.properOpen.val.derivedOpenAdjunction).comp (coordinates l E c.Z).symm.toAdjunction
  let e : (coordinates l E c.Z).functor ⋙ s.properOpen.val.openDerived.system.inverse ⋙
      (coordinates l E X).inverse ≅ pull l E c.i :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedInverseBridge l E c.i s.properOpen.val.openDerived) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (coordinates l E X).unitIso.symm ≪≫ Functor.rightUnitor _
  (Functor.associator _ _ _).symm ≪≫ (adj.ofNatIsoRight e).leftAdjointUniq (o.extension c.i).adj

/-- The pro-étale proper direct image, in coordinates, is the system direct image. -/
def properBridge (s : Systems l E c) (o : Operations l E) :
    (coordinates l E c.Z).functor ⋙ s.properOpen.val.properDerived.system.direct ⋙
        (coordinates l E Y).inverse ≅ Operations.push l E o c.g :=
  let adj := ((coordinates l E Y).toAdjunction.comp
    s.properOpen.val.properDerived.system.adjunction).comp
      (coordinates l E c.Z).symm.toAdjunction
  let e : ((coordinates l E Y).functor ⋙ s.properOpen.val.properDerived.system.inverse) ⋙
      (coordinates l E c.Z).inverse ≅ pull l E c.g :=
    Functor.isoWhiskerRight (derivedInverseBridge l E c.g s.properOpen.val.properDerived) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (coordinates l E c.Z).unitIso.symm ≪≫ Functor.rightUnitor _
  (adj.ofNatIsoLeft e).rightAdjointUniq (o.direct c.g).adj

/-- The system proper/open word is the composite of the system operations. -/
def systemLeftBridge (s : Systems l E c) (o : Operations l E) :
    s.left l E c ≅ Operations.shriek l E o c.i ⋙ Operations.push l E o c.g :=
  let p := s.properOpen.val.properDerived.system.direct ⋙ (coordinates l E Y).inverse
  let e : ((coordinates l E X).functor ⋙ s.properOpen.val.derivedOpen ⋙
        (coordinates l E c.Z).inverse) ⋙
      ((coordinates l E c.Z).functor ⋙ s.properOpen.val.properDerived.system.direct ⋙
        (coordinates l E Y).inverse) ≅ s.left l E c :=
    Functor.isoWhiskerLeft ((coordinates l E X).functor ⋙ s.properOpen.val.derivedOpen)
      (Functor.isoWhiskerRight (coordinates l E c.Z).counitIso p ≪≫ Functor.leftUnitor p)
  e.symm ≪≫ Functor.isoWhiskerRight (openBridge l E c s o) _ ≪≫
    Functor.isoWhiskerLeft _ (properBridge l E c s o)

section Shifts

attribute [local instance] coordinateShift coordinateInverseShift

/-- The localized isomorphism of a natural isomorphism of exact functors commutes with shifts. -/
instance mapDerivedCategoryNatIso_commShift {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    NatTrans.CommShift (Functor.mapDerivedCategoryNatIso e).hom ℤ := by
  apply +allowSynthFailures NatTrans.CommShift.liftNatTrans
  exact (inferInstance : NatTrans.CommShift (Functor.whiskerRight
    (NatTrans.mapHomologicalComplex e.hom (.up ℤ)) DerivedCategory.Q) ℤ)

/-- Adjointifying the unit of an equivalence preserves compatibility with shifts. -/
theorem adjointifyη_commShift {C D : Type*} [Category C] [Category D] [HasShift C ℤ]
    [HasShift D ℤ] (F : C ⥤ D) (G : D ⥤ C) [F.CommShift ℤ] [G.CommShift ℤ]
    (η : 𝟭 C ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 D) [NatTrans.CommShift η.hom ℤ]
    [NatTrans.CommShift ε.hom ℤ] :
    NatTrans.CommShift (Equivalence.adjointifyη η ε).hom ℤ := by
  simp only [Equivalence.adjointifyη, Trans.trans, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  infer_instance

/-- The unit of a localized equivalence commutes with shifts. -/
theorem mapDerivedCategory_unit_commShift {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (G : C ≌ D) [G.functor.Additive] [G.inverse.Additive] :
    letI : G.mapDerivedCategory.functor.CommShift ℤ :=
      inferInstanceAs (G.functor.mapDerivedCategory.CommShift ℤ)
    letI : G.mapDerivedCategory.inverse.CommShift ℤ :=
      inferInstanceAs (G.inverse.mapDerivedCategory.CommShift ℤ)
    NatTrans.CommShift G.mapDerivedCategory.unitIso.hom ℤ := by
  have : NatTrans.CommShift ((Functor.mapDerivedCategoryIdIso _).symm ≪≫
      Functor.mapDerivedCategoryNatIso G.unitIso ≪≫
      (Functor.mapDerivedCategoryCompIso G.functor G.inverse).symm).hom ℤ := by
    simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have : NatTrans.CommShift (Functor.mapDerivedCategoryCompIso G.inverse G.functor ≪≫
      Functor.mapDerivedCategoryNatIso G.counitIso ≪≫
      Functor.mapDerivedCategoryIdIso _).hom ℤ := by
    simp only [Iso.trans_hom]
    infer_instance
  exact adjointifyη_commShift G.functor.mapDerivedCategory G.inverse.mapDerivedCategory
    ((Functor.mapDerivedCategoryIdIso _).symm ≪≫ Functor.mapDerivedCategoryNatIso G.unitIso ≪≫
      (Functor.mapDerivedCategoryCompIso _ _).symm)
    (Functor.mapDerivedCategoryCompIso _ _ ≪≫ Functor.mapDerivedCategoryNatIso G.counitIso ≪≫
      Functor.mapDerivedCategoryIdIso _)

/-- The counit of a localized equivalence commutes with shifts. -/
theorem mapDerivedCategory_counit_commShift {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (G : C ≌ D) [G.functor.Additive] [G.inverse.Additive] :
    letI : G.mapDerivedCategory.functor.CommShift ℤ :=
      inferInstanceAs (G.functor.mapDerivedCategory.CommShift ℤ)
    letI : G.mapDerivedCategory.inverse.CommShift ℤ :=
      inferInstanceAs (G.inverse.mapDerivedCategory.CommShift ℤ)
    NatTrans.CommShift G.mapDerivedCategory.counitIso.hom ℤ := by
  have : NatTrans.CommShift (Functor.mapDerivedCategoryCompIso G.inverse G.functor ≪≫
      Functor.mapDerivedCategoryNatIso G.counitIso ≪≫
      Functor.mapDerivedCategoryIdIso _).hom ℤ := by
    simp only [Iso.trans_hom]
    infer_instance
  exact this

/-- The unit of the coordinate equivalence commutes with shifts. -/
instance coordinates_unit_commShift (T : Scheme.{u}) :
    NatTrans.CommShift (coordinates l E T).unitIso.hom ℤ := by
  let : (integralExceptionalCoordinates l E T).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E T).Additive
  exact mapDerivedCategory_unit_commShift (integralExceptionalCoordinates l E T).asEquivalence

/-- The counit of the coordinate equivalence commutes with shifts. -/
instance coordinates_counit_commShift (T : Scheme.{u}) :
    NatTrans.CommShift (coordinates l E T).counitIso.hom ℤ := by
  let : (integralExceptionalCoordinates l E T).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E T).Additive
  exact mapDerivedCategory_counit_commShift (integralExceptionalCoordinates l E T).asEquivalence

section Conjugation

variable {C₁ D₁ C₂ D₂ : Type*} [Category C₁] [Category D₁] [Category C₂] [Category D₂]
  (A : C₁ ≌ D₁) (B : C₂ ≌ D₂) {K : D₁ ⥤ D₂} {Q : C₁ ⥤ C₂}

/-- Transport an isomorphism `A ⋙ K ⋙ B⁻¹ ≅ Q` to `A⁻¹ ⋙ Q ⋙ B ≅ K`. -/
def conjugateComparison (β : A.functor ⋙ K ⋙ B.inverse ≅ Q) :
    A.inverse ⋙ Q ⋙ B.functor ≅ K :=
  let e : A.inverse ⋙ Q ⋙ B.functor ≅ (A.inverse ⋙ A.functor) ⋙ K ⋙ (B.inverse ⋙ B.functor) :=
    Functor.isoWhiskerLeft A.inverse (Functor.isoWhiskerRight β.symm B.functor)
  e ≪≫ Functor.isoWhiskerRight A.counitIso _ ≪≫ Functor.leftUnitor _ ≪≫
    Functor.isoWhiskerLeft _ B.counitIso ≪≫ Functor.rightUnitor _

/-- Transport an isomorphism `A⁻¹ ⋙ Q ⋙ B ≅ K` back to `A ⋙ K ⋙ B⁻¹ ≅ Q`, using the units
and explicit associators. -/
def conjugateBack (φ : A.inverse ⋙ Q ⋙ B.functor ≅ K) :
    A.functor ⋙ K ⋙ B.inverse ≅ Q :=
  Functor.isoWhiskerLeft A.functor (Functor.isoWhiskerRight φ.symm B.inverse) ≪≫
    Functor.isoWhiskerLeft A.functor (Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight A.unitIso.symm _ ≪≫ Functor.leftUnitor _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ B.unitIso.symm ≪≫ Functor.rightUnitor _

theorem conjugateBack_conjugateComparison (β : A.functor ⋙ K ⋙ B.inverse ≅ Q) :
    conjugateBack A B (conjugateComparison A B β) = β := by
  ext M
  simp only [conjugateBack, conjugateComparison, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
    Functor.rightUnitor_inv_app, Category.id_comp, Functor.comp_obj,
    Functor.comp_map, Functor.map_comp, Category.assoc]
  erw [Category.id_comp, Category.comp_id]
  have hn := B.unitIso.inv.naturality
    (B.inverse.map (K.map (A.counitIso.inv.app (A.functor.obj M))) ≫
      β.hom.app (A.inverse.obj (A.functor.obj M)) ≫ Q.map (A.unitIso.inv.app M))
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp, Category.assoc,
    Functor.comp_obj, Functor.id_obj] at hn
  rw [hn]
  have ht : B.inverse.map (B.counitIso.inv.app (K.obj (A.functor.obj M))) ≫
      B.unitIso.inv.app (B.inverse.obj (K.obj (A.functor.obj M))) = 𝟙 _ :=
    B.inverse_counitInv_comp _
  rw [reassoc_of% ht]
  have hc : A.counitIso.inv.app (A.functor.obj M) = A.functor.map (A.unitIso.hom.app M) :=
    A.counitInv_app_functor M
  have hb := β.hom.naturality (A.unitIso.hom.app M)
  simp only [Functor.comp_map] at hb
  rw [hc, ← Category.assoc]
  erw [hb]
  rw [Category.assoc, ← Q.map_comp, Iso.hom_inv_id_app]
  simp

end Conjugation

/-- The proper/open word on pro-étale systems, written through the system operations. -/
def supportComparison (s : Systems l E c) (o : Operations l E) :
    (coordinates l E X).inverse ⋙ (Operations.shriek l E o c.i ⋙ Operations.push l E o c.g) ⋙
        (coordinates l E Y).functor ≅ exceptionalProSupport s.properOpen :=
  conjugateComparison (coordinates l E X) (coordinates l E Y) (systemLeftBridge l E c s o)

/-- The shift on the proper/open word transported from the system operations. -/
@[instance_reducible]
def supportShift (s : Systems l E c) (o : Operations l E) :
    (exceptionalProSupport s.properOpen).CommShift ℤ :=
  letI := systemOpenShift l E o c.i
  letI := systemPushShift l E o c.g
  Functor.CommShift.ofIso (supportComparison l E c s o) ℤ

/-- The transported shift makes the proper/open word triangulated. -/
theorem supportShift_isTriangulated (s : Systems l E c) (o : Operations l E) :
    letI := supportShift l E c s o
    (exceptionalProSupport s.properOpen).IsTriangulated := by
  let := systemOpenShift l E o c.i
  let := systemPushShift l E o c.g
  let := supportShift l E c s o
  have : NatTrans.CommShift (supportComparison l E c s o).hom ℤ :=
    Functor.CommShift.ofIso_compatibility _ ℤ
  have : (Operations.shriek l E o c.i).IsTriangulated := by
    dsimp only [Operations.shriek, Open.derived, systemOpenShift]
    infer_instance
  have : (Operations.push l E o c.g).IsTriangulated := by
    let := systemPullShift l E c.g
    have : (pull l E c.g).IsTriangulated := by
      dsimp only [pull, pullbackTensorSequenceDerived, systemPullShift]
      infer_instance
    have : (o.direct c.g).adj.CommShift ℤ := (o.direct c.g).adj.commShift_of_leftAdjoint ℤ
    exact (o.direct c.g).adj.isTriangulated_rightAdjoint
  let : (integralExceptionalCoordinates l E X).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E X).Additive
  let : (integralExceptionalCoordinates l E Y).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E Y).Additive
  have : (coordinates l E Y).functor.IsTriangulated :=
    inferInstanceAs
      (integralExceptionalCoordinates l E Y).asEquivalence.functor.mapDerivedCategory.IsTriangulated
  have : (coordinates l E X).inverse.IsTriangulated :=
    inferInstanceAs
      (integralExceptionalCoordinates l E X).asEquivalence.inverse.mapDerivedCategory.IsTriangulated
  exact Functor.isTriangulated_of_iso (supportComparison l E c s o)

/-- The transport record of `s`, with the proper/open shift transported from the system
operations. -/
def leftTransport (s : Systems l E c) (o : Operations l E) :
    ExceptionalSystemTransport s.right s.siteX s.siteY s.siteZ s.properOpen s.comparison :=
  ⟨{ s.transport.val with leftShift := supportShift l E c s o }, by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, _, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := s.transport.property
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, supportShift_isTriangulated l E c s o, h₈, h₉, h₁₀, h₁₁,
      h₁₂⟩⟩

/-- `systemLeftBridge` commutes with shifts, for the proper/open shift of `leftTransport`. -/
theorem systemLeftBridge_commShift (s : Systems l E c) (o : Operations l E) :
    letI := systemLeftShift l E c { s with transport := leftTransport l E c s o }
    letI := systemOpenShift l E o c.i
    letI := systemPushShift l E o c.g
    NatTrans.CommShift
      (systemLeftBridge l E c { s with transport := leftTransport l E c s o } o).hom ℤ := by
  let := systemOpenShift l E o c.i
  let := systemPushShift l E o c.g
  let := supportShift l E c s o
  have : NatTrans.CommShift (supportComparison l E c s o).hom ℤ :=
    Functor.CommShift.ofIso_compatibility _ ℤ
  have h : NatTrans.CommShift (conjugateBack (coordinates l E X) (coordinates l E Y)
      (supportComparison l E c s o)).hom ℤ := by
    simp only [conjugateBack, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  rw [supportComparison, conjugateBack_conjugateComparison] at h
  exact h

end Shifts

end WeilConjectures.ExceptionalIntegralReconstruction
