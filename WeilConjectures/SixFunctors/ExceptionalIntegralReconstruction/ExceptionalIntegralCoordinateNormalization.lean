/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralReconstructionInterfaces
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Normalization of coefficient systems in quotient coordinates

A strict coefficient sequence is normalized exactly when its image under the quotient
coordinate change is normalized with respect to any derived evaluation package.

## Implementation details

Both normalization conditions say that every transition is a universal arrow to derived
restriction of scalars: for sequences this is the defining bijectivity, for systems it is
invertibility of the adjoint transpose. The coordinate change commutes with evaluation and
restriction of scalars, and on strict complexes the package transitions are the coordinate
images of the sequence transitions; this last statement is checked on underlying additive
sheaves, where both sides compose the horizontal restrictions of the sequence. The comparison
is first made on images of complexes under the localization functor and then transported to
all derived objects.

## References

* [Zheng, Construction 4.1 and Lemma 5.22]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local instance 100000] SheafOfModules.instAbelian
attribute [local instance 20000] AlgebraicGeometry.exceptionalTransportProEtaleCommRingSheafify
  WeilConjectures.sfAbSheafify WeilConjectures.sfAbBijective
  AlgebraicGeometry.exceptionalTransportProEtaleTypeSheafify
  AlgebraicGeometry.exceptionalTransportProEtaleRingCompose
  AlgebraicGeometry.exceptionalTransportProEtaleRingSetCompose
  AlgebraicGeometry.exceptionalTransportProEtaleAddCommGrpSetCompose
attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization SheafOfModules

section UniversalArrows

theorem isIso_homEquiv_symm_iff_bijective {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X : C} {Y : D} (f : X ⟶ G.obj Y) :
    IsIso ((adj.homEquiv X Y).symm f) ↔
      ∀ Z, Function.Bijective (fun g : Y ⟶ Z ↦ f ≫ G.map g) := by
  rw [isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun Z ↦ ?_
  have : (fun g : Y ⟶ Z ↦ f ≫ G.map g) =
      (adj.homEquiv X Z) ∘ (fun g ↦ (adj.homEquiv X Y).symm f ≫ g) := by
    funext g
    simp [Adjunction.homEquiv_naturality_right]
  rw [this, Function.Bijective.of_comp_iff' (adj.homEquiv X Z).bijective]

theorem bijective_comp_map_iff_of_iso {B Bm : Type*} [Category B] [Category Bm] (V : B ⥤ Bm)
    {ym : Bm} {yn : B} (σ : ym ⟶ V.obj yn) {Q Q' : B} (e : Q ≅ Q') :
    Function.Bijective (fun g : yn ⟶ Q ↦ σ ≫ V.map g) ↔
      Function.Bijective (fun g : yn ⟶ Q' ↦ σ ≫ V.map g) := by
  have h : (fun g : yn ⟶ Q' ↦ σ ≫ V.map g) =
      ((V.mapIso e).homToEquiv (Z := ym)) ∘ (fun g : yn ⟶ Q ↦ σ ≫ V.map g) ∘
        (e.homToEquiv (Z := yn)).symm := by
    funext g
    simp [Iso.homToEquiv]
  rw [h, Function.Bijective.of_comp_iff' (Equiv.bijective _),
    Function.Bijective.of_comp_iff _ (Equiv.bijective _)]

theorem bijective_transfer {Am An Bm Bn : Type*} [Category Am] [Category An]
    [Category Bm] [Category Bn] (U : An ⥤ Am) (V : Bn ⥤ Bm) (Φm : Am ⥤ Bm) (Φn : An ⥤ Bn)
    [Φm.Full] [Φm.Faithful] [Φn.Full] [Φn.Faithful] [Φn.EssSurj]
    (β : U ⋙ Φm ≅ Φn ⋙ V) {xm : Am} {xn : An} (τ : xm ⟶ U.obj xn) {ym : Bm} {yn : Bn}
    (σ : ym ⟶ V.obj yn) (em : Φm.obj xm ≅ ym) (en : Φn.obj xn ≅ yn)
    (hc : Φm.map τ ≫ β.hom.app xn ≫ V.map en.hom = em.hom ≫ σ) :
    (∀ P, Function.Bijective (fun f : xn ⟶ P ↦ τ ≫ U.map f)) ↔
      (∀ Q, Function.Bijective (fun g : yn ⟶ Q ↦ σ ≫ V.map g)) := by
  have key : ∀ P, Function.Bijective (fun f : xn ⟶ P ↦ τ ≫ U.map f) ↔
      Function.Bijective (fun g : yn ⟶ Φn.obj P ↦ σ ≫ V.map g) := by
    intro P
    let e₁ : (xn ⟶ P) ≃ (yn ⟶ Φn.obj P) :=
      { toFun := fun f ↦ en.inv ≫ Φn.map f
        invFun := fun g ↦ Φn.preimage (en.hom ≫ g)
        left_inv := fun f ↦ by simp
        right_inv := fun g ↦ by simp }
    let e₂ : (xm ⟶ U.obj P) ≃ (ym ⟶ V.obj (Φn.obj P)) :=
      { toFun := fun k ↦ em.inv ≫ Φm.map k ≫ β.hom.app P
        invFun := fun g ↦ Φm.preimage (em.hom ≫ g ≫ β.inv.app P)
        left_inv := fun k ↦ by simp
        right_inv := fun g ↦ by simp }
    have h : (fun g : yn ⟶ Φn.obj P ↦ σ ≫ V.map g) =
        e₂ ∘ (fun f : xn ⟶ P ↦ τ ≫ U.map f) ∘ e₁.symm := by
      funext g
      obtain ⟨f, rfl⟩ := e₁.surjective g
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      simp only [e₁, e₂, Equiv.coe_fn_mk, Functor.map_comp, Category.assoc]
      have := β.hom.naturality f
      simp only [Functor.comp_map] at this
      rw [this, ← Category.assoc (Φm.map τ),
        show Φm.map τ ≫ β.hom.app xn = em.hom ≫ σ ≫ V.map en.inv by
          rw [← reassoc_of% hc]; simp [← Functor.map_comp]]
      simp
    rw [h, Function.Bijective.of_comp_iff' (Equiv.bijective _),
      Function.Bijective.of_comp_iff _ (Equiv.bijective _)]
  constructor
  · intro hP Q
    exact (bijective_comp_map_iff_of_iso V σ (Φn.objObjPreimageIso Q)).1
      ((key _).1 (hP _))
  · intro hQ P
    exact (key P).2 (hQ _)

theorem bijective_comp_map_iff_of_isos {A Am : Type*} [Category A] [Category Am] (U : A ⥤ Am)
    {xm xm' : Am} {xn xn' : A} (τ : xm ⟶ U.obj xn) (τ' : xm' ⟶ U.obj xn') (a : xm ≅ xm')
    (b : xn ≅ xn') (h : a.hom ≫ τ' = τ ≫ U.map b.hom) :
    (∀ P, Function.Bijective (fun f : xn ⟶ P ↦ τ ≫ U.map f)) ↔
      (∀ P, Function.Bijective (fun f : xn' ⟶ P ↦ τ' ≫ U.map f)) := by
  refine forall_congr' fun P ↦ ?_
  have e : (fun f : xn' ⟶ P ↦ τ' ≫ U.map f) =
      (a.homFromEquiv (Z := U.obj P)) ∘ (fun f : xn ⟶ P ↦ τ ≫ U.map f) ∘
        (b.homFromEquiv (Z := P)).symm := by
    funext f
    simp only [Function.comp_apply, Iso.homFromEquiv_apply, Iso.homFromEquiv_symm_apply,
      Functor.map_comp, ← Category.assoc, ← h]
    simp
  rw [e, Function.Bijective.of_comp_iff' (Equiv.bijective _),
    Function.Bijective.of_comp_iff _ (Equiv.bijective _)]

end UniversalArrows

section Generic

variable {Nm Nn Lm Ln : Type*} [Category Nm] [Category Nn] [Category Lm] [Category Ln]
  [Abelian Nm] [Abelian Nn] [Abelian Lm] [Abelian Ln]
  [HasDerivedCategory Nm] [HasDerivedCategory Nn] [HasDerivedCategory Lm]
  [HasDerivedCategory Ln]
  (Res : Nn ⥤ Nm) (Levm : Nm ⥤ Lm) (Levn : Nn ⥤ Ln) (cR : Ln ⥤ Lm)
  [Res.Additive] [Levm.Additive] [Levn.Additive] [cR.Additive]
  [PreservesFiniteLimits Res] [PreservesFiniteColimits Res]
  [PreservesFiniteLimits Levm] [PreservesFiniteColimits Levm]
  [PreservesFiniteLimits Levn] [PreservesFiniteColimits Levn]
  [PreservesFiniteLimits cR] [PreservesFiniteColimits cR]
  (LC : Res ⋙ Levm ≅ Levn ⋙ cR)
  (Restr : DerivedCategory Ln ⥤ DerivedCategory Lm)
  (rF : DerivedCategory.Q ⋙ Restr ≅ cR.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)

/-- Restriction on derived categories, compared with the derived restriction. -/
noncomputable def restrictionIsoOf : Restr ≅ cR.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
    (DerivedCategory.Q ⋙ Restr) (DerivedCategory.Q ⋙ cR.mapDerivedCategory) _ _
    (rF ≪≫ (Functor.mapDerivedCategoryFactors _).symm)

/-- The derived comparison square of two restrictions. -/
noncomputable def resIsoOf :
    Res.mapDerivedCategory ⋙ Levm.mapDerivedCategory ≅ Levn.mapDerivedCategory ⋙ Restr :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫ Functor.mapDerivedCategoryNatIso LC ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm ≪≫
    Functor.isoWhiskerLeft _ (restrictionIsoOf cR Restr rF).symm

theorem restrictionIsoOf_inv_app_Q (B : CochainComplex Ln ℤ) :
    (restrictionIsoOf cR Restr rF).inv.app (DerivedCategory.Q.obj B) =
      cR.mapDerivedCategoryFactors.hom.app B ≫ rF.inv.app B := by
  dsimp only [restrictionIsoOf]
  simp [Localization.liftNatIso_inv, Localization.liftNatTrans_app]

theorem resIsoOf_square {Am : CochainComplex Nm ℤ} {An : CochainComplex Nn ℤ}
    (g : Am ⟶ (Res.mapHomologicalComplex (.up ℤ)).obj An)
    (φ : (Levm.mapHomologicalComplex (.up ℤ)).obj Am ⟶
      (cR.mapHomologicalComplex (.up ℤ)).obj ((Levn.mapHomologicalComplex (.up ℤ)).obj An))
    (hφ : (Levm.mapHomologicalComplex (.up ℤ)).map g ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (Res ⋙ Levm)) (.up ℤ)).hom.app An ≫
      (NatTrans.mapHomologicalComplex LC.hom (.up ℤ)).app An ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (Levn ⋙ cR)) (.up ℤ)).inv.app An = φ) :
    Levm.mapDerivedCategory.map (DerivedCategory.Q.map g ≫
        Res.mapDerivedCategoryFactors.inv.app An) ≫
      (resIsoOf Res Levm Levn cR LC Restr rF).hom.app (DerivedCategory.Q.obj An) ≫
      Restr.map (Levn.mapDerivedCategoryFactors.hom.app An) =
    Levm.mapDerivedCategoryFactors.hom.app Am ≫ DerivedCategory.Q.map φ ≫
      rF.inv.app ((Levn.mapHomologicalComplex (.up ℤ)).obj An) := by
  have h1 := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj Res Levm An
  have h2 := Functor.mapDerivedCategoryNatIso_fac LC An
  have h3 := Functor.mapDerivedCategoryCompIso_fac Levn cR An
  have h4 := ((restrictionIsoOf cR Restr rF).inv.naturality
    (Levn.mapDerivedCategoryFactors.hom.app An)).symm
  have h3' : (Functor.mapDerivedCategoryCompIso Levn cR).inv.app (DerivedCategory.Q.obj An) ≫
      cR.mapDerivedCategory.map (Levn.mapDerivedCategoryFactors.hom.app An) =
      (Levn ⋙ cR).mapDerivedCategoryFactors.hom.app An ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (Iso.refl _)
          (.up ℤ)).inv.app An) ≫
        cR.mapDerivedCategoryFactors.inv.app ((Levn.mapHomologicalComplex (.up ℤ)).obj An) := by
    rw [← h3]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp]
    simp
  dsimp only [resIsoOf]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Category.assoc]
  dsimp only [Functor.comp_obj] at h4
  rw [h4, reassoc_of% h3', restrictionIsoOf_inv_app_Q, Iso.inv_hom_id_app_assoc,
    reassoc_of% h2, h1]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc Levm.mapDerivedCategory (Res.mapDerivedCategoryFactors.inv.app An)]
  simp only [Iso.inv_hom_id_app, Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc,
    Category.assoc]
  rw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc, ← hφ]
  simp only [Functor.map_comp, Category.assoc]

end Generic

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] (T : Scheme.{u})

section Strict

attribute [local irreducible] coefficientSequenceCommRingSheaf integralCoefficientSheaf
  coefficientQuotientSheaf integralCoefficientCommRingSheaf coefficientSequenceCommRingSystem
  CategoryTheory.constantSheaf CategoryTheory.presheafToSheaf

section Generic
universe w
variable {C : Type*} [Category C] {J : GrothendieckTopology C}

/-- The underlying additive map of a semilinear map of sheaves of modules on a section. -/
noncomputable def restrictedUnderlying {R S : Sheaf J RingCat.{w}} (f : R ⟶ S)
    {M : SheafOfModules.{w} R} {N : SheafOfModules.{w} S}
    (g : M ⟶ (SheafOfModules.restrictScalars f).obj N) (U : Cᵒᵖ) :
    M.val.presheaf.obj U ⟶ N.val.presheaf.obj U :=
  (forget₂ (ModuleCat (R.obj.obj U)) AddCommGrpCat).map (g.val.app U)

/-- The same underlying map after restricting both modules along further ring maps. -/
noncomputable def restrictedUnderlying₂ {Bm Bn Am An : Sheaf J RingCat.{w}} (ιm : Bm ⟶ Am) (ιn : Bn ⟶ An)
    (qB : Bm ⟶ Bn) {Fm : SheafOfModules.{w} Am} {Fn : SheafOfModules.{w} An}
    (φ : (SheafOfModules.restrictScalars ιm).obj Fm ⟶
      (SheafOfModules.restrictScalars qB).obj ((SheafOfModules.restrictScalars ιn).obj Fn))
    (U : Cᵒᵖ) : Fm.val.presheaf.obj U ⟶ Fn.val.presheaf.obj U :=
  ((SheafOfModules.toSheaf Bm).map φ).hom.app U

theorem restrictedUnderlying₂_comp_eqToHom {Bm Bn Am An : Sheaf J RingCat.{w}}
    (ιm : Bm ⟶ Am) (ιn : Bn ⟶ An) (qA : Am ⟶ An) (qB : Bm ⟶ Bn) (e : ιm ≫ qA = qB ≫ ιn)
    {Fm : SheafOfModules.{w} Am} {Fn : SheafOfModules.{w} An}
    (g : Fm ⟶ (SheafOfModules.restrictScalars qA).obj Fn) (U : Cᵒᵖ) :
    restrictedUnderlying₂ ιm ιn qB ((SheafOfModules.restrictScalars ιm).map g ≫
      ((normalizedDVRRestrictionCompIso _ _ ≪≫
        eqToIso (congrArg (fun a ↦ SheafOfModules.restrictScalars.{w} a) e) ≪≫
        (normalizedDVRRestrictionCompIso _ _).symm).hom.app Fn)) U =
      restrictedUnderlying qA g U := by
  have key : ∀ (a b : Bm ⟶ An) (e' : a = b),
      (SheafOfModules.toSheaf Bm).map
        ((eqToIso (congrArg (fun a ↦ SheafOfModules.restrictScalars.{w} a) e')).hom.app
          Fn) = 𝟙 _ := by
    rintro a b rfl
    simp
  simp only [restrictedUnderlying₂, restrictedUnderlying, Iso.trans_hom, NatTrans.comp_app,
    Functor.map_comp, key _ _ e, normalizedDVRRestrictionCompIso, Iso.refl_hom, Iso.symm_hom,
    Iso.refl_inv, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end Generic

theorem test_comp
    (P : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E))
    (M : coefficientSequenceModules l E T) {k m n : ℕ} (h₁ : m ≤ k) (h₂ : n ≤ m)
    (U : T.ProEtᵒᵖ) :
    restrictedUnderlying₂ (integralExceptionalRingMap l E T k) (integralExceptionalRingMap l E T n)
        ((sheafCompose _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (coefficientQuotientMap (J := Scheme.ProEt.topology T)
            (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) (h₂.trans h₁)))
        (Fm := (coefficientSequenceEvaluation l E T k).obj M)
        (Fn := (coefficientSequenceEvaluation l E T n).obj M)
        ((P.strictTransition (h₂.trans h₁)).app (integralExceptionalCoordinatesObj l E T M)) U =
      restrictedUnderlying₂ (integralExceptionalRingMap l E T k)
        (integralExceptionalRingMap l E T m)
        ((sheafCompose _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (coefficientQuotientMap (J := Scheme.ProEt.topology T)
            (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) h₁))
        (Fm := (coefficientSequenceEvaluation l E T k).obj M)
        (Fn := (coefficientSequenceEvaluation l E T m).obj M)
        ((P.strictTransition h₁).app (integralExceptionalCoordinatesObj l E T M)) U ≫
      restrictedUnderlying₂ (integralExceptionalRingMap l E T m)
        (integralExceptionalRingMap l E T n)
        ((sheafCompose _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (coefficientQuotientMap (J := Scheme.ProEt.topology T)
            (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) h₂))
        (Fm := (coefficientSequenceEvaluation l E T m).obj M)
        (Fn := (coefficientSequenceEvaluation l E T n).obj M)
        ((P.strictTransition h₂).app (integralExceptionalCoordinatesObj l E T M)) U := by
  have h3 := congrArg (fun f ↦ f.hom.app U)
    (P.transitionsNormalized.2.2 h₁ h₂ (integralExceptionalCoordinatesObj l E T M))
  dsimp only [coefficientTransitionUnderlying, siteScalarUnderlyingIso, Iso.refl_hom,
    NatTrans.id_app, coefficientEvaluation, Functor.comp_obj] at h3
  simp only [Category.comp_id] at h3
  trace_state
  trace_state
  sorry


section SequenceTransition

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] HasDerivedCategory.standard coefficientSequenceEvaluation
  coefficientSequenceTransition

theorem restrictedUnderlying_fac {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R S : Sheaf J RingCat.{u + 1}} (f : R ⟶ S)
    {M : SheafOfModules.{u + 1} R} {N : SheafOfModules.{u + 1} S}
    (g : M ⟶ (SheafOfModules.restrictScalars f).obj N) (U : Cᵒᵖ)
    {X Y : AddCommGrpCat.{u + 1}}
    (eM : M.val.presheaf.obj U = X) (eN : N.val.presheaf.obj U = Y)
    (eR : ((SheafOfModules.restrictScalars f).obj N).val.presheaf.obj U = Y)
    (t : X ⟶ Y)
    (h : eqToHom eM.symm ≫
      (forget₂ (ModuleCat (R.obj.obj U)) AddCommGrpCat).map (g.val.app U) ≫
      eqToHom eR = t) :
    eqToHom eM.symm ≫ restrictedUnderlying f g U ≫ eqToHom eN = t := by
  exact h

/-- The underlying additive map of a quotient transition on one section. -/
noncomputable def transitionAb (M : coefficientSequenceModules l E T) {m n : ℕ} (h : n ≤ m)
    (U : T.ProEtᵒᵖ) :
    ((coefficientSequenceEvaluation l E T m).obj M).val.presheaf.obj U ⟶
      ((coefficientSequenceEvaluation l E T n).obj M).val.presheaf.obj U :=
  restrictedUnderlying (normalizedDVRQuotient l E T h)
    ((coefficientSequenceTransition l E T h).app M) U

theorem transitionAb_fac (M : coefficientSequenceModules l E T) {m n : ℕ}
    (h : n ≤ m) (U : T.ProEtᵒᵖ) :
    eqToHom (coefficientSequenceEvaluationAb_eq l E T M m U).symm ≫
        transitionAb l E T M h U ≫ eqToHom (coefficientSequenceEvaluationAb_eq l E T M n U) =
      M.val.presheaf.map (Prod.mkHom (homOfLE h) (𝟙 U.unop)).op := by
  unfold transitionAb
  apply restrictedUnderlying_fac _ _ _
    (coefficientSequenceEvaluationAb_eq l E T M m U)
    (coefficientSequenceEvaluationAb_eq l E T M n U)
    (coefficientSequenceRestrictedEvaluationAb_eq l E T M h U)
  unfold coefficientSequenceTransition
  exact (coefficientSequenceTransition_exists l E T h).exists.choose_spec M U

theorem transitionAb_comp (M : coefficientSequenceModules l E T)
    {r m n : ℕ} (hrm : m ≤ r) (hmn : n ≤ m) (U : T.ProEtᵒᵖ) :
    transitionAb l E T M (hmn.trans hrm) U =
      transitionAb l E T M hrm U ≫ transitionAb l E T M hmn U := by
  apply (cancel_epi (eqToHom (coefficientSequenceEvaluationAb_eq l E T M r U).symm)).1
  apply (cancel_mono (eqToHom (coefficientSequenceEvaluationAb_eq l E T M n U))).1
  have h₁ := transitionAb_fac l E T M hrm U
  have h₂ := transitionAb_fac l E T M hmn U
  have h₃ := transitionAb_fac l E T M (hmn.trans hrm) U
  have he :
      M.val.presheaf.map (Prod.mkHom (homOfLE hrm) (𝟙 U.unop)).op ≫
        M.val.presheaf.map (Prod.mkHom (homOfLE hmn) (𝟙 U.unop)).op =
      M.val.presheaf.map (Prod.mkHom (homOfLE (hmn.trans hrm)) (𝟙 U.unop)).op := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
  have hh := congrArg₂ (fun x y ↦ x ≫ y) h₁ h₂
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hh
  simpa only [Category.assoc] using h₃.trans (hh.trans he).symm

theorem transitionAb_id (M : coefficientSequenceModules l E T) (n : ℕ) (U : T.ProEtᵒᵖ) :
    transitionAb l E T M (Nat.le_refl n) U = 𝟙 _ := by
  apply (cancel_epi (eqToHom (coefficientSequenceEvaluationAb_eq l E T M n U).symm)).1
  apply (cancel_mono (eqToHom (coefficientSequenceEvaluationAb_eq l E T M n U))).1
  rw [Category.assoc, transitionAb_fac]
  have he : (Prod.mkHom (homOfLE (Nat.le_refl n)) (𝟙 U.unop)).op = 𝟙 (op (n, U.unop)) := rfl
  rw [he, CategoryTheory.Functor.map_id]
  simp

end SequenceTransition


theorem strict_refl_underlying
    (P : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E))
    (M : coefficientSequenceModules l E T) (n : ℕ) (U : T.ProEtᵒᵖ) :
    restrictedUnderlying₂ (integralExceptionalRingMap l E T n) (integralExceptionalRingMap l E T n)
        ((sheafCompose _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (coefficientQuotientMap (J := Scheme.ProEt.topology T)
            (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) (Nat.le_refl n)))
        (Fm := (coefficientSequenceEvaluation l E T n).obj M)
        (Fn := (coefficientSequenceEvaluation l E T n).obj M)
        ((P.strictTransition (Nat.le_refl n)).app (integralExceptionalCoordinatesObj l E T M)) U =
      𝟙 _ := by
  have h3 := congrArg (fun f ↦ f.hom.app U)
    (P.transitionsNormalized.1 n (integralExceptionalCoordinatesObj l E T M))
  dsimp only [coefficientTransitionUnderlying, siteScalarUnderlyingIso, Iso.refl_hom,
    NatTrans.id_app, coefficientEvaluation, Functor.comp_obj] at h3
  simp only [Category.comp_id, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app] at h3
  exact h3

theorem rhs_underlying (M : coefficientSequenceModules l E T) {m n : ℕ} (h : n ≤ m)
    (U : T.ProEtᵒᵖ) :
    restrictedUnderlying₂ (integralExceptionalRingMap l E T m) (integralExceptionalRingMap l E T n)
        ((sheafCompose _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (coefficientQuotientMap (J := Scheme.ProEt.topology T)
            (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) h))
        (Fm := (coefficientSequenceEvaluation l E T m).obj M)
        (Fn := (coefficientSequenceEvaluation l E T n).obj M)
        ((integralExceptionalLevel l E T m).map ((coefficientSequenceTransition l E T h).app M) ≫
          (integralExceptionalLevelComp l E T h).hom.app
            ((coefficientSequenceEvaluation l E T n).obj M)) U =
      transitionAb l E T M h U := by
  unfold integralExceptionalLevelComp
  exact restrictedUnderlying₂_comp_eqToHom _ _ _ _ (integralExceptionalRingMap_comp l E T h) _ U


theorem strict_underlying
    (P : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E))
    (M : coefficientSequenceModules l E T) {m n : ℕ} (h : n ≤ m) (U : T.ProEtᵒᵖ) :
    restrictedUnderlying₂ (integralExceptionalRingMap l E T m) (integralExceptionalRingMap l E T n)
        ((sheafCompose _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (coefficientQuotientMap (J := Scheme.ProEt.topology T)
            (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) h))
        (Fm := (coefficientSequenceEvaluation l E T m).obj M)
        (Fn := (coefficientSequenceEvaluation l E T n).obj M)
        ((P.strictTransition h).app (integralExceptionalCoordinatesObj l E T M)) U =
      transitionAb l E T M h U := by
  induction m, h using Nat.le_induction with
  | base => rw [strict_refl_underlying, transitionAb_id]
  | succ m h ih =>
    have hs := P.transitionsNormalized.2.1 m (integralExceptionalCoordinatesObj l E T M)
    have hc := test_comp l E T P M (Nat.le_succ m) h U
    rw [hc, ih, transitionAb_comp l E T M (Nat.le_succ m) h]
    congr 1
    rw [← rhs_underlying l E T M (Nat.le_succ m) U]
    exact congrArg (fun φ ↦ restrictedUnderlying₂ _ _ _ φ U) hs


theorem strictTransition_coordinates
    (P : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)) {m n : ℕ} (h : n ≤ m)
    (M : coefficientSequenceModules l E T) :
    (P.strictTransition h).app ((integralExceptionalCoordinates l E T).obj M) =
      (integralExceptionalLevel l E T m).map ((coefficientSequenceTransition l E T h).app M) ≫
        (integralExceptionalLevelComp l E T h).hom.app
          ((coefficientSequenceEvaluation l E T n).obj M) := by
  apply (SheafOfModules.toSheaf _).map_injective
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  have h₁ := strict_underlying l E T P M h U
  have h₂ := rhs_underlying l E T M h U
  exact h₁.trans h₂.symm

end Strict

theorem seqTrans_app_Q {m n : ℕ} (h : n ≤ m)
    (K : CochainComplex (coefficientSequenceModules l E T) ℤ) :
    (coefficientSequenceEvaluation l E T m).mapDerivedCategoryFactors.hom.app K ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (coefficientSequenceTransition l E T h) (.up ℤ)).app K ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).inv.app K) ≫
      (normalizedDVRModuleRes l E T h).mapDerivedCategoryFactors.inv.app
        (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex (.up ℤ)).obj K) =
    (coefficientSequenceDerivedTransition l E T h).app (DerivedCategory.Q.obj K) ≫
      (normalizedDVRRes l E T h).map
        ((coefficientSequenceEvaluation l E T n).mapDerivedCategoryFactors.hom.app K) := by
  have hF (k : ℕ) : Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      ((coefficientSequenceEvaluation l E T k).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q)
      (coefficientSequenceEvaluation l E T k).mapDerivedCategory =
      (coefficientSequenceEvaluation l E T k).mapDerivedCategoryFactors := rfl
  have hG : Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      ((coefficientSequenceEvaluation l E T n ⋙ normalizedDVRModuleRes l E T h).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (coefficientSequenceEvaluation l E T n ⋙ normalizedDVRModuleRes l E T h).mapDerivedCategory =
      (coefficientSequenceEvaluation l E T n ⋙
        normalizedDVRModuleRes l E T h).mapDerivedCategoryFactors := rfl
  have hc := Functor.mapDerivedCategoryCompIso_fac (coefficientSequenceEvaluation l E T n)
    (normalizedDVRModuleRes l E T h) K
  have hc' : ((coefficientSequenceEvaluation l E T n).mapDerivedCategoryCompIso
        (normalizedDVRModuleRes l E T h)).inv.app (DerivedCategory.Q.obj K) ≫
      (normalizedDVRRes l E T h).map
        ((coefficientSequenceEvaluation l E T n).mapDerivedCategoryFactors.hom.app K) =
      (coefficientSequenceEvaluation l E T n ⋙
        normalizedDVRModuleRes l E T h).mapDerivedCategoryFactors.hom.app K ≫
      DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (coefficientSequenceEvaluation l E T n ⋙ normalizedDVRModuleRes l E T h))
        (.up ℤ)).inv.app K) ≫
      (normalizedDVRModuleRes l E T h).mapDerivedCategoryFactors.inv.app
        (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex (.up ℤ)).obj K) := by
    rw [← hc]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id, ← Functor.map_comp,
      Iso.hom_inv_id_app_assoc]
    simp
  dsimp only [coefficientSequenceDerivedTransition]
  rw [NatTrans.comp_app, Localization.liftNatTrans_app, hF, hG]
  simp only [Category.assoc, Functor.whiskerRight_app, hc', Iso.inv_hom_id_app_assoc,
    Functor.map_comp]

theorem sysTrans_app_Q (P : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)) {m n : ℕ} (h : n ≤ m)
    (K : CochainComplex (coefficientSequenceModules l E T) ℤ) :
    (P.evaluation m).map ((integralExceptionalCoordinates l E T).mapDerivedCategoryFactors.hom.app K) ≫
      (P.evaluationFactors m).hom.app
        (((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (P.strictTransition h) (.up ℤ)).app
        (((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj K)) ≫
      (P.scalar h).restrictionFactors.inv.app
        (((coefficientEvaluation (J := Scheme.ProEt.topology T)
          (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E)
            n).mapHomologicalComplex (.up ℤ)).obj
          (((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj K)) =
    (P.transition h).app ((coordinates l E T).functor.obj (DerivedCategory.Q.obj K)) ≫
      (P.scalar h).restriction.map
        ((P.evaluation n).map
          ((integralExceptionalCoordinates l E T).mapDerivedCategoryFactors.hom.app K) ≫
        (P.evaluationFactors n).hom.app
          (((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj K)) := by
  have hn : (P.transition h).app ((coordinates l E T).functor.obj (DerivedCategory.Q.obj K)) ≫
      (P.scalar h).restriction.map ((P.evaluation n).map
        ((integralExceptionalCoordinates l E T).mapDerivedCategoryFactors.hom.app K)) =
      (P.evaluation m).map
        ((integralExceptionalCoordinates l E T).mapDerivedCategoryFactors.hom.app K) ≫
      (P.transition h).app (DerivedCategory.Q.obj
        (((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj K)) :=
    ((P.transition h).naturality
      ((integralExceptionalCoordinates l E T).mapDerivedCategoryFactors.hom.app K)).symm
  have hr := P.transition_rep h
    (((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj K)
  rw [Functor.map_comp, ← Category.assoc ((P.transition h).app _), hn, Category.assoc,
    ← reassoc_of% hr]
  simp

theorem coordinates_transition_square
    (P : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)) {m n : ℕ} (h : n ≤ m)
    (K : CochainComplex (coefficientSequenceModules l E T) ℤ) :
    (integralExceptionalLevel l E T m).mapDerivedCategory.map
        (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (coefficientSequenceTransition l E T h) (.up ℤ)).app K ≫
          (Functor.mapHomologicalComplexCompIso
            (Iso.refl (coefficientSequenceEvaluation l E T n ⋙ normalizedDVRModuleRes l E T h))
            (.up ℤ)).inv.app K) ≫
        (normalizedDVRModuleRes l E T h).mapDerivedCategoryFactors.inv.app
          (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex (.up ℤ)).obj K)) ≫
      (resIsoOf (normalizedDVRModuleRes l E T h) (integralExceptionalLevel l E T m)
        (integralExceptionalLevel l E T n)
        (coefficientRestriction (J := Scheme.ProEt.topology T)
          (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) h)
        (integralExceptionalLevelComp l E T h) (P.scalar h).restriction
        (P.scalar h).restrictionFactors).hom.app (DerivedCategory.Q.obj
        (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex (.up ℤ)).obj K)) ≫
      (P.scalar h).restriction.map
        ((integralExceptionalLevel l E T n).mapDerivedCategoryFactors.hom.app
          (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex (.up ℤ)).obj K)) =
    (integralExceptionalLevel l E T m).mapDerivedCategoryFactors.hom.app
        (((coefficientSequenceEvaluation l E T m).mapHomologicalComplex (.up ℤ)).obj K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (P.strictTransition h) (.up ℤ)).app
        (((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj K)) ≫
      (P.scalar h).restrictionFactors.inv.app
        (((coefficientEvaluation (J := Scheme.ProEt.topology T)
          (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E)
            n).mapHomologicalComplex (.up ℤ)).obj
          (((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj K)) := by
  refine resIsoOf_square _ _ _ _ _ _ _ _ _ ?_
  ext i
  simp [strictTransition_coordinates]


instance levelDerived_isEquivalence (k : ℕ) :
    (integralExceptionalLevel l E T k).mapDerivedCategory.IsEquivalence :=
  letI : (integralExceptionalLevel l E T k).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalLevel l E T k).Additive
  letI : (integralExceptionalLevel l E T k).asEquivalence.inverse.Additive :=
    Functor.additive_of_preserves_binary_products _
  inferInstanceAs
    ((integralExceptionalLevel l E T k).asEquivalence.mapDerivedCategory.functor.IsEquivalence)

theorem bijective_iff_isIso_transition
    (P : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)) {m n : ℕ} (h : n ≤ m) (N : System l E T) :
    (∀ X, Function.Bijective (fun f : (coefficientSequenceDerivedEvaluation l E T n).obj N ⟶ X ↦
        (coefficientSequenceDerivedTransition l E T h).app N ≫ (normalizedDVRRes l E T h).map f)) ↔
      IsIso (((P.scalar h).derivedAdj.homEquiv _ _).symm
        ((P.transition h).app ((coordinates l E T).functor.obj N))) := by
  rw [isIso_homEquiv_symm_iff_bijective]
  obtain ⟨K, ⟨e⟩⟩ : ∃ K, Nonempty (DerivedCategory.Q.obj K ≅ N) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso N⟩⟩
  refine (bijective_comp_map_iff_of_isos (normalizedDVRRes l E T h) _
      ((coefficientSequenceDerivedTransition l E T h).app (DerivedCategory.Q.obj K))
      ((coefficientSequenceDerivedEvaluation l E T m).mapIso e.symm)
      ((coefficientSequenceDerivedEvaluation l E T n).mapIso e.symm)
      ((coefficientSequenceDerivedTransition l E T h).naturality e.inv)).trans ?_
  refine (bijective_comp_map_iff_of_isos (normalizedDVRRes l E T h) _ _
      ((coefficientSequenceEvaluation l E T m).mapDerivedCategoryFactors.app K)
      ((coefficientSequenceEvaluation l E T n).mapDerivedCategoryFactors.app K)
      (seqTrans_app_Q l E T h K)).trans ?_
  refine Iff.trans ?_ (bijective_comp_map_iff_of_isos (P.scalar h).restriction _
      ((P.transition h).app ((coordinates l E T).functor.obj (DerivedCategory.Q.obj K)))
      ((P.evaluation m).mapIso ((coordinates l E T).functor.mapIso e.symm))
      ((P.evaluation n).mapIso ((coordinates l E T).functor.mapIso e.symm))
      ((P.transition h).naturality ((coordinates l E T).functor.map e.inv))).symm
  refine Iff.trans ?_ (bijective_comp_map_iff_of_isos (P.scalar h).restriction _ _
      ((P.evaluation m).mapIso
          ((integralExceptionalCoordinates l E T).mapDerivedCategoryFactors.app K) ≪≫
        (P.evaluationFactors m).app
          (((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj K))
      ((P.evaluation n).mapIso
          ((integralExceptionalCoordinates l E T).mapDerivedCategoryFactors.app K) ≪≫
        (P.evaluationFactors n).app
          (((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj K))
      (by simpa using sysTrans_app_Q l E T P h K)).symm
  exact bijective_transfer (normalizedDVRRes l E T h) (P.scalar h).restriction
    (integralExceptionalLevel l E T m).mapDerivedCategory
    (integralExceptionalLevel l E T n).mapDerivedCategory
    (resIsoOf (normalizedDVRModuleRes l E T h) (integralExceptionalLevel l E T m)
      (integralExceptionalLevel l E T n)
      (coefficientRestriction (J := Scheme.ProEt.topology T)
        (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) h)
      (integralExceptionalLevelComp l E T h) (P.scalar h).restriction
      (P.scalar h).restrictionFactors) _ _
    ((integralExceptionalLevel l E T m).mapDerivedCategoryFactors.app
      (((coefficientSequenceEvaluation l E T m).mapHomologicalComplex (.up ℤ)).obj K))
    ((integralExceptionalLevel l E T n).mapDerivedCategoryFactors.app
      (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex (.up ℤ)).obj K))
    (coordinates_transition_square l E T P h K)


/-- A strict coefficient sequence is normalized if and only if its image under the quotient
coordinate change is normalized for the derived evaluation package `P`. -/
theorem isNormalizedCoefficientSequence_iff_isNormalizedCoefficientSystem
    (P : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)) (N : System l E T) :
    IsNormalizedCoefficientSequence l E T N ↔
      IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ P
        ((coordinates l E T).functor.obj N) :=
  ⟨fun hN _ _ h ↦ (bijective_iff_isIso_transition l E T P h N).1 (hN h),
    fun hN _ _ h ↦ (bijective_iff_isIso_transition l E T P h N).2 (hN h)⟩


/-- Normalization of a system with respect to a derived evaluation package is invariant under
isomorphism. -/
theorem isNormalizedCoefficientSystem_of_iso
    (P : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E))
    {M M' : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology T)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))}
    (e : M ≅ M') (hM : IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ P M) :
    IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ P M' := by
  intro m n h
  have hh := hM h
  rw [isIso_homEquiv_symm_iff_bijective] at hh ⊢
  exact (bijective_comp_map_iff_of_isos _ _ _ ((P.evaluation m).mapIso e)
    ((P.evaluation n).mapIso e) ((P.transition h).naturality e.hom)).1 hh

end WeilConjectures.ExceptionalIntegralReconstruction
