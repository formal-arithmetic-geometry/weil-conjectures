/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.IntegralCriterionReductions
public import WeilConjectures.AlgebraicGeometry.InternalModuleOperationsTransport
public import WeilConjectures.SmoothPurity.PurCompactSupport.IntegralCompactSupportCoefficientData
import WeilConjectures.AlgebraicGeometry.IntegralConstantSectionProjection
import WeilConjectures.AlgebraicGeometry.FiniteDiscreteEncodingNaturality
import WeilConjectures.SixFunctors.Regular.RegularQuotientDirectImageScalar
import WeilConjectures.SixFunctors.ProEtale.IntegralSectionProjectionNormalization
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients
import WeilConjectures.SmoothPurity.Sf.SfDerivedDirectImage
import all WeilConjectures.AlgebraicGeometry.InternalModuleOperationsTransport
import all WeilConjectures.AlgebraicGeometry.IntegralCriterionReductions
import all WeilConjectures.SmoothPurity.PurCompactSupport.IntegralCompactSupportCoefficientData
import all WeilConjectures.AlgebraicGeometry.FiniteDiscreteEncodingPullbackFixed

/-!
# The section-ring comparison commutes with direct images

Let `E/ℚ_ℓ` be finite and let `g : U ⟶ V` be a morphism of schemes. The integral sections of
the condensed ring `𝒪̲_E` on `X_proét` form a sheaf of rings `B_X`, which is identified with the
completed ring `lim_n 𝒪_E/ϖ^{n+1}` by `integralSectionRingIso`. This file shows that this
identification is compatible with the two direct-image ring maps: the section-ring map
`B_V ⟶ g_* B_U` (`InternalModuleOperations.coefficientMap`) and the direct-image map of the
completed ring (`Scheme.proEtaleRingDirectImageMap` for `PurCompactSupport.completed`).

## Main statements

* `AlgebraicGeometry.ProEtale.integralSectionRingIso_inv_comp_coefficientMap`.

## Implementation details

Maps into the completed ring are determined by their finite projections. On the `n`-th
projection, `integralSectionRingIso` becomes the reduction `𝒪_E → 𝒪_E/ϖ^{n+1}` followed by a
finite discrete encoding (`IntegralPresentation.integral_section_projection_normalization`),
and both direct-image maps are compatible with these by the naturality of the condensed
direct-image map in the coefficients and of the constant sections. The elementwise steps go
through generic lemmas about functions, which keeps the kernel from unfolding the condensed
sheaves.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open WeilConjectures

attribute [local instance] WeilConjectures.instEssentiallySmallProEt_weilConjectures

attribute [-instance] SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules
  SheafOfModules.RingedCoefficientProjection.cachedSheafifyModules

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra ℚ_[l] E]
  [FiniteDimensional ℚ_[l] E] {U V : Scheme.{u}} (g : U ⟶ V)

/-- The `n`-th projection of `integralSectionRingIso` is the reduction `𝒪_E → 𝒪_E/ϖ^{n+1}` of
section rings followed by a finite discrete encoding. -/
private theorem integralSectionRingIso_hom_comp_projection (X : Scheme.{u}) (n : ℕ)
    (f : IntegralPresentation.FiniteEncoding l E X n) :
    letI := (Padic.coefficientExtensionAbsoluteValue l E).toNormedField
    (integralSectionRingIso l E X).hom ≫ completedIntegralCommRingProjectionUnrestricted l E X n =
      InternalAbelianSheafModule.sectionScalarMap.{u + 1, u + 1, u} (Scheme.ProEt.topology X)
        (AdicCompletion.quotient l E X n) ≫ f.ringIso.inv := by
  let := (Padic.coefficientExtensionAbsoluteValue l E).toNormedField
  rw [IntegralPresentation.integral_section_projection_normalization l E X
    (integralEncoding l E X) (integralLimitAbComparison l E X)
    (integralLimitAbComparison_existsUnique l E X).exists.choose_spec
    (integralSectionAbIdentifications l E X).1 (integralSectionAbIdentifications l E X).2
    (by simpa only [integralEncoding, integralSectionRingIso] using
      (integralSectionRingIso_existsUnique l E X).exists.choose_spec) n f]
  simp [integralEncoding]

/-- The direct-image map of the completed coefficients is `sfCompletedCoefficientMap`. -/
private theorem proEtaleRingDirectImageMap_completed :
    Scheme.proEtaleRingDirectImageMap g (completedIntegralCommRingSheafUnrestricted l E V)
      (completedIntegralCommRingSheafUnrestricted l E U)
        ((PurCompactSupport.completed l E).pull g) =
      sfCompletedCoefficientMap l E g := by
  have h := ((Scheme.proEtaleSheafAdjunction g CommRingCat.{u + 1}).homEquiv _ _
    ).apply_symm_apply (sfCompletedCoefficientMap l E g)
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- A chain of elementwise equalities, stated for plain functions so that instantiating it with
maps of condensed sheaves does not make the kernel unfold them. -/
private theorem chain_apply {B Xc X Y Xu : Type*} (tsC : B → Xc) (fVh : Xc → X) (canV : B → X)
    (η cond : X → Y) (cdm : Xc → Xu) (tsU : B → Xu) (fUh : Xu → Y) (canU : B → Y)
    (h1 : ∀ a, fVh (tsC a) = canV a) (hη : ∀ x, η x = cond x)
    (h2 : ∀ a, cond (canV a) = canU a)
    (h3 : ∀ a, cdm (tsC a) = tsU a) (h4 : ∀ a, fUh (tsU a) = canU a) (a : B) :
    η (fVh (tsC a)) = fUh (cdm (tsC a)) := by
  rw [h1, hη, h2, h3, h4]

/-- The constant-section comparison of a finite discrete encoding commutes with direct image. -/
private theorem encoding_ringIso_hom_comp_coefficientMap (A : Type u) [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] (fV : FiniteDiscreteOrdinary.Encoding.{u} A V)
    (fU : FiniteDiscreteOrdinary.Encoding.{u} A U) :
    (sheafCompose (Scheme.ProEt.topology V) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
        fV.ringIso.hom ≫
      InternalModuleOperations.coefficientMap
        (FiniteDiscreteOrdinary.coefficient A) g =
    (sheafCompose (Scheme.ProEt.topology V) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
        (Scheme.proEtaleCoefficientDirectImageMap g A) ≫
      (ProEtale.lowerStar RingCat.{u + 1} g).map
        ((sheafCompose (Scheme.ProEt.topology U)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map fU.ringIso.hom) := by
  let FV := sheafCompose (Scheme.ProEt.topology V) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
  let P := Scheme.proEtaleSheafDirectImage g CommRingCat.{u + 1}
  let SU := FiniteDiscreteOrdinary.sectionRing.{u} A U
  let η : FiniteDiscreteOrdinary.sectionRing.{u} A V ⟶ P.obj SU :=
    FV.preimage (InternalModuleOperations.coefficientMap
        (FiniteDiscreteOrdinary.coefficient A) g)
  have hη : FV.map η =
      InternalModuleOperations.coefficientMap
        (FiniteDiscreteOrdinary.coefficient A) g :=
    FV.map_preimage _
  rw [← hη, ← FV.map_comp]
  change FV.map (fV.ringIso.hom ≫ η) =
    FV.map (Scheme.proEtaleCoefficientDirectImageMap g A ≫ P.map fU.ringIso.hom)
  congr 1
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (Scheme.ProEt.topology V) _ _ (P.obj SU).property
  ext W a
  have h1 (a) : ((fV.ringIso.hom.hom.app W).hom
      ((toSheafify (Scheme.ProEt.topology V) ((Functor.const V.ProEtᵒᵖ).obj
        (CommRingCat.of (ULift.{u + 1} A)))).app W |>.hom a)) =
      ((toSheafify (Scheme.ProEt.topology V) ((Functor.const V.ProEtᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u + 1} A))) ≫
          (FiniteDiscreteOrdinary.canonicalAbelianMap A V).hom).app W).hom a :=
    (fV.normalization W a).trans (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply]; rfl)
  have h4 (a) : ((fU.ringIso.hom.hom.app ((Scheme.proEtaleBaseChange g).op.obj W)).hom
      ((toSheafify (Scheme.ProEt.topology U) ((Functor.const U.ProEtᵒᵖ).obj
        (CommRingCat.of (ULift.{u + 1} A)))).app ((Scheme.proEtaleBaseChange g).op.obj W)
          |>.hom a)) =
      ((toSheafify (Scheme.ProEt.topology U) ((Functor.const U.ProEtᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u + 1} A))) ≫
          (FiniteDiscreteOrdinary.canonicalAbelianMap A U).hom).app
            ((Scheme.proEtaleBaseChange g).op.obj W)).hom a :=
    (fU.normalization _ a).trans (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply]; rfl)
  have h3 (a) := ConcreteCategory.congr_hom
    (toSheafify_comp_proEtaleConstantDirectImageMap_app g CommRingCat.{u + 1}
      (CommRingCat.of (ULift.{u + 1} A)) W) a
  have hη' (y) : (η.hom.app W).hom y =
      ((condensedPushforwardHom (FiniteDiscreteOrdinary.coefficient A) g).hom.app W).hom y :=
    (congrArg (fun t ↦ (t.hom.app W).hom y) hη).trans
      (InternalModuleOperations.coefficientMap_apply (FiniteDiscreteOrdinary.coefficient A) g W y)
  have h2 (a) := FiniteDiscreteOrdinary.canonicalPushforward_apply A V U g W a
  rw [NatTrans.comp_app, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
    CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply]
  exact chain_apply _ _ _ _ _ _ _ _ _ h1 hη' h2 h3 h4 a

/-- An equality of composites of morphisms of abelian sheaves, evaluated at a section. -/
private theorem sheaf_comp_apply_eq {C : Type*} [Category C] {J : GrothendieckTopology C}
    {P Q Q' R : Sheaf J Ab.{u + 1}} (f : P ⟶ Q) (g' : Q ⟶ R) (f' : P ⟶ Q') (g'' : Q' ⟶ R)
    (h : f ≫ g' = f' ≫ g'') (W : Cᵒᵖ) (x : P.obj.obj W) :
    (g'.hom.app W).hom ((f.hom.app W).hom x) = (g''.hom.app W).hom ((f'.hom.app W).hom x) :=
  congrArg (fun t : P ⟶ R ↦ (t.hom.app W).hom x) h

/-- The section-ring map induced by a morphism of ring objects acts on sections by that
morphism. -/
private theorem sectionScalarMap_apply {C : Type (u + 1)} [Category.{u} C]
    (J : GrothendieckTopology C)
    [HasSheafify J Ab.{u + 1}] [(J.W (A := Ab.{u + 1})).IsMonoidal]
    {R S : Sheaf J Ab.{u + 1}} [MonObj R] [MonObj S] [IsCommMonObj R] [IsCommMonObj S]
    (a : R ⟶ S) [IsMonHom a] (W : Cᵒᵖ) (x : R.obj.obj W) :
    ((InternalAbelianSheafModule.sectionScalarMap.{u + 1, u + 1, u} J a).hom.app W).hom x =
      (a.hom.app W).hom x :=
  rfl

/-- A square of elementwise equalities, stated for plain functions (see `chain_apply`). -/
private theorem chain_naturality {X Y X' Y' : Type*} (c cond : X → Y) (c' cond' : X' → Y')
    (s q : Y → Y') (s' q' : X → X') (hc : ∀ x, c x = cond x) (hc' : ∀ x, c' x = cond' x)
    (hs : ∀ y, s y = q y) (hs' : ∀ x, s' x = q' x) (hn : ∀ x, q (cond x) = cond' (q' x))
    (x : X) : s (c x) = c' (s' x) := by
  rw [hc, hs, hn, hs', hc']

/-- The section-ring map `B_Y → f_* B_X` is natural in the condensed coefficient ring. -/
private theorem coefficientMap_comp_sectionScalarMap
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] :
    InternalModuleOperations.coefficientMap Λ g ≫
      (ProEtale.lowerStar RingCat.{u + 1} g).map
        ((sheafCompose (Scheme.ProEt.topology U)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (InternalAbelianSheafModule.sectionScalarMap.{u + 1, u + 1, u} (Scheme.ProEt.topology U)
            (coefficientMap a U))) =
    (sheafCompose (Scheme.ProEt.topology V) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
        (InternalAbelianSheafModule.sectionScalarMap.{u + 1, u + 1, u} (Scheme.ProEt.topology V)
          (coefficientMap a V)) ≫
      InternalModuleOperations.coefficientMap Λ' g := by
  apply Sheaf.hom_ext
  ext W x
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, RingCat.comp_apply, RingCat.comp_apply]
  exact chain_naturality _ _ _ _ _ _ _ _
    (InternalModuleOperations.coefficientMap_apply Λ g W)
    (InternalModuleOperations.coefficientMap_apply Λ' g W)
    (fun y ↦ sectionScalarMap_apply (Scheme.ProEt.topology U) (coefficientMap a U) _ y)
    (fun y ↦ sectionScalarMap_apply (Scheme.ProEt.topology V) (coefficientMap a V) W y)
    (sheaf_comp_apply_eq _ _ _ _ (condensedPushforwardHom_comp_map_coefficientMap a g) W) x

/-- The identification `integralSectionRingIso` of the section ring of `𝒪̲_E` with the completed
ring `lim_n 𝒪_E/ϖ^{n+1}` is compatible with direct images: it carries the section-ring map
`B_V ⟶ g_* B_U` to the direct-image map of the completed coefficients. -/
theorem integralSectionRingIso_inv_comp_coefficientMap :
    (sheafCompose (Scheme.ProEt.topology V) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
        (integralSectionRingIso l E V).inv ≫
      InternalModuleOperations.coefficientMap (DerivedNakayama.integerRing l E) g =
    (sheafCompose (Scheme.ProEt.topology V) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
        (Scheme.proEtaleRingDirectImageMap g (completedIntegralCommRingSheafUnrestricted l E V)
          (completedIntegralCommRingSheafUnrestricted l E U)
            ((PurCompactSupport.completed l E).pull g)) ≫
      (ProEtale.lowerStar RingCat.{u + 1} g).map
        ((sheafCompose (Scheme.ProEt.topology U)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
            (integralSectionRingIso l E U).inv) := by
  let Λ := DerivedNakayama.integerRing l E
  let FV : Sheaf (Scheme.ProEt.topology V) CommRingCat.{u + 1} ⥤
      Sheaf (Scheme.ProEt.topology V) RingCat.{u + 1} :=
    sheafCompose (Scheme.ProEt.topology V) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
  let P : Sheaf (Scheme.ProEt.topology U) CommRingCat.{u + 1} ⥤
      Sheaf (Scheme.ProEt.topology V) CommRingCat.{u + 1} :=
    Scheme.proEtaleSheafDirectImage g CommRingCat.{u + 1}
  let SU : Sheaf (Scheme.ProEt.topology U) CommRingCat.{u + 1} :=
    InternalAbelianSheafModule.sectionRingSheaf.{u + 1, u + 1, u} (Scheme.ProEt.topology U)
      (AdicCompletion.ring l E U)
  let SV : Sheaf (Scheme.ProEt.topology V) CommRingCat.{u + 1} :=
    InternalAbelianSheafModule.sectionRingSheaf.{u + 1, u + 1, u} (Scheme.ProEt.topology V)
      (AdicCompletion.ring l E V)
  let η : SV ⟶ P.obj SU := FV.preimage (InternalModuleOperations.coefficientMap Λ g)
  have hη : FV.map η = InternalModuleOperations.coefficientMap Λ g := FV.map_preimage _
  have key : η ≫ P.map (integralSectionRingIso l E U).hom =
      (integralSectionRingIso l E V).hom ≫ sfCompletedCoefficientMap l E g := by
    let adj := Scheme.proEtaleSheafAdjunction g CommRingCat.{u + 1}
    apply (adj.homEquiv _ _).symm.injective
    apply PurCompactSupport.completed_hom_ext l E
    intro n
    rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm]
    congr 1
    let := (Padic.coefficientExtensionAbsoluteValue l E).toNormedField
    have := Padic.finite_coefficientExtensionRing l E (n + 1) (Nat.succ_pos n)
    have := finiteTopology_discrete l E n
    obtain ⟨fU⟩ := FiniteDiscreteOrdinary.encoding_exists
      (Padic.coefficientExtensionRing l E (n + 1)) U
    obtain ⟨fV⟩ := FiniteDiscreteOrdinary.encoding_exists
      (Padic.coefficientExtensionRing l E (n + 1)) V
    have hs : sfCompletedCoefficientMap l E g ≫ P.map
        (completedIntegralCommRingProjectionUnrestricted l E U n) =
        completedIntegralCommRingProjectionUnrestricted l E V n ≫
          Scheme.proEtaleCoefficientDirectImageMap g
            (Padic.coefficientExtensionRing l E (n + 1)) :=
      (sfCompletedCoefficientMap_existsUnique l E g).exists.choose_spec n
    rw [Category.assoc, ← P.map_comp, integralSectionRingIso_hom_comp_projection l E U n fU,
      Category.assoc, hs, ← Category.assoc, integralSectionRingIso_hom_comp_projection l E V n fV]
    apply FV.map_injective
    have hnat := coefficientMap_comp_sectionScalarMap g (DerivedNakayama.reductionRing l E (n + 1))
    have hc := encoding_ringIso_hom_comp_coefficientMap g
      (Padic.coefficientExtensionRing l E (n + 1)) fV fU
    rw [FV.map_comp, hη, FV.map_comp, FV.map_comp]
    have hc' : InternalModuleOperations.coefficientMap
          (DerivedNakayama.quotientRing l E (n + 1)) g ≫
        (ProEtale.lowerStar RingCat.{u + 1} g).map
          ((sheafCompose (Scheme.ProEt.topology U)
            (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map fU.ringIso.inv) =
        FV.map fV.ringIso.inv ≫
          FV.map (Scheme.proEtaleCoefficientDirectImageMap g
            (Padic.coefficientExtensionRing l E (n + 1))) := by
      rw [← cancel_epi (FV.map fV.ringIso.hom), ← Category.assoc]
      erw [hc]
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      erw [Category.comp_id]
      rw [← Category.assoc, ← FV.map_comp, Iso.hom_inv_id, FV.map_id, Category.id_comp]
    rw [P.map_comp, FV.map_comp, ← Category.assoc]
    erw [hnat]
    rw [Category.assoc]
    erw [hc']
    rw [Category.assoc]
  rw [proEtaleRingDirectImageMap_completed, ← hη, ← FV.map_comp]
  change FV.map ((integralSectionRingIso l E V).inv ≫ η) =
    FV.map (sfCompletedCoefficientMap l E g ≫ P.map (integralSectionRingIso l E U).inv)
  congr 1
  rw [← cancel_mono (P.map (integralSectionRingIso l E U).hom), Category.assoc, key,
    Iso.inv_hom_id_assoc, Category.assoc, ← P.map_comp, Iso.inv_hom_id, P.map_id,
    Category.comp_id]

end AlgebraicGeometry.ProEtale
