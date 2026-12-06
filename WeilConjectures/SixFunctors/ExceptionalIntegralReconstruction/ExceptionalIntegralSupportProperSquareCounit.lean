/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelProperCounit
public import WeilConjectures.AlgebraicGeometry.Canonical.CanonicalCompactSupportSiteComparisonSplit
public import WeilConjectures.AlgebraicGeometry.UnboundedDirectImageComparisonMap
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelProperCounit
import all WeilConjectures.AlgebraicGeometry.UnboundedDirectImageBoundedBelow
import WeilConjectures.AlgebraicGeometry.FixedComparisonDirectImageMate

/-!
# Counit compatibilities of derived direct-image realizations

A derived direct-image realization fixed by the right-derived units is the mate of a derived
inverse-image realization fixed on representatives, provided the underlying realizations are
compatible with the counits (`realized_eq_mateEquiv`). On bounded below objects, the canonical
direct-image mate `fixedComparisonDirectImageMateι` is the unbounded comparison
`unboundedDirectImageComparisonMap` (`fixedComparisonDirectImageMateι_app_eq`). Components of
mates are transposes of counit composites (`mateEquiv_app_eq_homEquiv`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.ExceptionalIntegralReconstruction

section RealizedCounit

variable {A B A' B' : Type*} [Category A] [Category B] [Category A'] [Category B']
  [Abelian A] [Abelian B] [Abelian A'] [Abelian B']
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory A'] [HasDerivedCategory B']
  [Abelian.HasKInjectiveResolutions B] [Abelian.HasKInjectiveResolutions B']
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] {adj : F ⊣ G}
  {rA : A ⥤ A'} {rB : B ⥤ B'} [rA.Additive] [rB.Additive]
  [PreservesFiniteLimits rA] [PreservesFiniteColimits rA]
  [PreservesFiniteLimits rB] [PreservesFiniteColimits rB]
  {F' : A' ⥤ B'} {G' : B' ⥤ A'} [F'.Additive] [G'.Additive]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

omit [Abelian.HasKInjectiveResolutions B] [Abelian.HasKInjectiveResolutions B'] in
/-- The derived counit on the image of a cochain complex. -/
private theorem realizedCounit_transpose (D : SheafOfModules.CoefficientDerivedImage F G adj)
    (I : CochainComplex B ℤ) :
    D.inverse.map (D.directUnit.app I) ≫ D.adjunction.counit.app (DerivedCategory.Q.obj I) =
      D.inverseFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj I) ≫
        DerivedCategory.Q.map ((adj.mapHomologicalComplex (.up ℤ)).counit.app I) := by
  have ht := D.transpose ((G.mapHomologicalComplex (.up ℤ)).obj I) I
    ((adj.mapHomologicalComplex (.up ℤ)).counit.app I)
  have := congrArg (D.adjunction.homEquiv _ _).symm ht
  simpa [Adjunction.homEquiv_counit, Adjunction.homEquiv_unit] using this.symm

/-- A derived direct-image realization `τ` fixed by the right-derived units is compatible with the
counits of the derived adjunctions, through a derived inverse-image realization `iD` fixed on
representatives, when the underlying realizations are compatible with the counits. -/
theorem realizedCounit (D : SheafOfModules.CoefficientDerivedImage F G adj) (adj' : F' ⊣ G')
    {right₀ : G ⋙ rA ≅ rB ⋙ G'} {inv₀ : F ⋙ rB ≅ rA ⋙ F'}
    (h₀ : ∀ N, inv₀.hom.app (G.obj N) ≫ F'.map (right₀.hom.app N) ≫
      adj'.counit.app (rB.obj N) = rB.map (adj.counit.app N))
    {iD : D.inverse ⋙ rB.mapDerivedCategory ≅ rA.mapDerivedCategory ⋙ F'.mapDerivedCategory}
    (hiD : ∀ J, iD.hom.app (DerivedCategory.Q.obj J) ≫
        F'.mapDerivedCategory.map (rA.mapDerivedCategoryFactors.hom.app J) ≫
        F'.mapDerivedCategoryFactors.hom.app ((rA.mapHomologicalComplex (.up ℤ)).obj J) =
      rB.mapDerivedCategory.map (D.inverseFactors.hom.app J) ≫
        rB.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex inv₀.hom (.up ℤ)).app J))
    {τ : D.direct ⋙ rA.mapDerivedCategory ≅ rB.mapDerivedCategory ⋙ G'.rightDerivedFunctor}
    (hτ : ∀ J, rA.mapDerivedCategory.map (D.directUnit.app J) ≫
        τ.hom.app (DerivedCategory.Q.obj J) ≫
        G'.rightDerivedFunctor.map (rB.mapDerivedCategoryFactors.hom.app J) =
      rA.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex right₀.hom (.up ℤ)).app J) ≫
        G'.rightDerivedFunctorUnitComplexes.app ((rB.mapHomologicalComplex (.up ℤ)).obj J))
    (V : DerivedCategory B) :
    iD.hom.app (D.direct.obj V) ≫ F'.mapDerivedCategory.map (τ.hom.app V) ≫
      adj'.mapDerivedCategoryRightDerivedAdjunction.counit.app (rB.mapDerivedCategory.obj V) =
    rB.mapDerivedCategory.map (D.adjunction.counit.app V) := by
  have hord (I : CochainComplex B ℤ) :
      DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex inv₀.hom (.up ℤ)).app
          ((G.mapHomologicalComplex (.up ℤ)).obj I)) ≫
        DerivedCategory.Q.map ((F'.mapHomologicalComplex (.up ℤ)).map
            ((NatTrans.mapHomologicalComplex right₀.hom (.up ℤ)).app I)) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex adj'.counit (.up ℤ)).app
            ((rB.mapHomologicalComplex (.up ℤ)).obj I)) =
      DerivedCategory.Q.map ((rB.mapHomologicalComplex (.up ℤ)).map
          ((adj.mapHomologicalComplex (.up ℤ)).counit.app I)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    refine HomologicalComplex.Hom.ext (funext fun i ↦ ?_)
    simpa using h₀ (I.X i)
  have hQ (I : CochainComplex B ℤ) [I.IsKInjective] :
      iD.hom.app (D.direct.obj (DerivedCategory.Q.obj I)) ≫
        F'.mapDerivedCategory.map (τ.hom.app (DerivedCategory.Q.obj I)) ≫
        adj'.mapDerivedCategoryRightDerivedAdjunction.counit.app
          (rB.mapDerivedCategory.obj (DerivedCategory.Q.obj I)) =
      rB.mapDerivedCategory.map (D.adjunction.counit.app (DerivedCategory.Q.obj I)) := by
    have : IsIso (D.directUnit.app I) := D.computes I inferInstance
    apply (cancel_epi (rB.mapDerivedCategory.map (D.inverse.map (D.directUnit.app I)))).1
    apply (cancel_mono (rB.mapDerivedCategoryFactors.hom.app I)).1
    simp only [Category.assoc]
    have m₁ := comp_naturality iD.hom (D.directUnit.app I)
    have m₂ := congrArg F'.mapDerivedCategory.map (hτ I)
    have hu : G'.rightDerivedFunctorUnitComplexes.app
        ((rB.mapHomologicalComplex (.up ℤ)).obj I) =
        G'.rightDerivedFunctorUnitQ ((rB.mapHomologicalComplex (.up ℤ)).obj I) := rfl
    rw [hu] at m₂
    simp only [Functor.map_comp] at m₂
    have m₃ := adj'.mapDerivedCategoryRightDerivedAdjunction.counit_naturality
      (rB.mapDerivedCategoryFactors.hom.app I)
    have m₄ := exact_const_unit adj' ((rB.mapHomologicalComplex (.up ℤ)).obj I)
    have m₅ := F'.mapDerivedCategoryFactors_hom_naturality
      ((NatTrans.mapHomologicalComplex right₀.hom (.up ℤ)).app I)
    have hl := counitLeft_chase m₁ m₂ m₃ m₄ m₅
    have hm := counitMiddle_chase (hiD ((G.mapHomologicalComplex (.up ℤ)).obj I)) (hord I)
    have m₈ := congrArg rB.mapDerivedCategory.map (realizedCounit_transpose D I)
    simp only [Functor.map_comp] at m₈
    have m₉ := rB.mapDerivedCategoryFactors_hom_naturality
      ((adj.mapHomologicalComplex (.up ℤ)).counit.app I)
    exact hl.trans (hm.trans (counitRight_chase m₈ m₉).symm)
  obtain ⟨I, hI, q, _, hq⟩ :=
    Abelian.HasKInjectiveResolutions.exists_isKInjective (DerivedCategory.Q.objPreimage V)
  have : IsIso (DerivedCategory.Q.map q) := by
    have := hq
    infer_instance
  let e : V ⟶ DerivedCategory.Q.obj I := (DerivedCategory.Q.objObjPreimageIso V).inv ≫
    DerivedCategory.Q.map q
  have n₁ := comp_naturality iD.hom (D.direct.map e)
  have n₂ := congrArg F'.mapDerivedCategory.map (comp_naturality τ.hom e)
  simp only [Functor.map_comp] at n₂
  have n₃ := adj'.mapDerivedCategoryRightDerivedAdjunction.counit_naturality
    (rB.mapDerivedCategory.map e)
  have n₄ := congrArg rB.mapDerivedCategory.map (D.adjunction.counit_naturality e)
  simp only [Functor.map_comp] at n₄
  apply (cancel_mono (rB.mapDerivedCategory.map e)).1
  exact counitIso_chase n₁ n₂ n₃ n₄ (hQ I)

/-- A derived direct-image realization `τ` fixed by the right-derived units is the mate of the
inverse of a derived inverse-image realization `iD` fixed on representatives, when the underlying
realizations are compatible with the counits. -/
theorem realized_eq_mateEquiv (D : SheafOfModules.CoefficientDerivedImage F G adj)
    (adj' : F' ⊣ G') {right₀ : G ⋙ rA ≅ rB ⋙ G'} {inv₀ : F ⋙ rB ≅ rA ⋙ F'}
    (h₀ : ∀ N, inv₀.hom.app (G.obj N) ≫ F'.map (right₀.hom.app N) ≫
      adj'.counit.app (rB.obj N) = rB.map (adj.counit.app N))
    {iD : D.inverse ⋙ rB.mapDerivedCategory ≅ rA.mapDerivedCategory ⋙ F'.mapDerivedCategory}
    (hiD : ∀ J, iD.hom.app (DerivedCategory.Q.obj J) ≫
        F'.mapDerivedCategory.map (rA.mapDerivedCategoryFactors.hom.app J) ≫
        F'.mapDerivedCategoryFactors.hom.app ((rA.mapHomologicalComplex (.up ℤ)).obj J) =
      rB.mapDerivedCategory.map (D.inverseFactors.hom.app J) ≫
        rB.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex inv₀.hom (.up ℤ)).app J))
    {τ : D.direct ⋙ rA.mapDerivedCategory ≅ rB.mapDerivedCategory ⋙ G'.rightDerivedFunctor}
    (hτ : ∀ J, rA.mapDerivedCategory.map (D.directUnit.app J) ≫
        τ.hom.app (DerivedCategory.Q.obj J) ≫
        G'.rightDerivedFunctor.map (rB.mapDerivedCategoryFactors.hom.app J) =
      rA.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex right₀.hom (.up ℤ)).app J) ≫
        G'.rightDerivedFunctorUnitComplexes.app ((rB.mapHomologicalComplex (.up ℤ)).obj J))
    (V : DerivedCategory B) :
    τ.hom.app V = (mateEquiv D.adjunction adj'.mapDerivedCategoryRightDerivedAdjunction
      (.mk _ _ _ _ iD.inv)).app V := by
  apply (adj'.mapDerivedCategoryRightDerivedAdjunction.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, mateEquiv_counit,
    ← realizedCounit D adj' h₀ hiD hτ V, Iso.inv_hom_id_app_assoc]


/-- A component of a mate, as the transpose of the corresponding counit composite. -/
theorem mateEquiv_app_eq_homEquiv {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D] {F : A ⥤ B} {R : B ⥤ A} {G : A ⥤ C} {H : B ⥤ D} {K : C ⥤ D} {S : D ⥤ C}
    (a : F ⊣ R) (b : K ⊣ S) (θ : G ⋙ K ⟶ F ⋙ H) (X : B) :
    (mateEquiv a b (TwoSquare.mk _ _ _ _ θ)).app X =
      b.homEquiv _ _ (θ.app (R.obj X) ≫ H.map (a.counit.app X)) := by
  apply (b.homEquiv _ _).symm.injective
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  exact mateEquiv_counit a b (TwoSquare.mk _ _ _ _ θ) X
end RealizedCounit

end WeilConjectures.ExceptionalIntegralReconstruction

universe u

namespace AlgebraicGeometry.ProEtale

/-- On a bounded below object, the canonical direct-image mate is the unbounded comparison. -/
theorem fixedComparisonDirectImageMateι_app_eq (A : Type (u + 1)) [CommRing A]
    {X Y : Scheme.{u}} (g : X ⟶ Y)
    (Kp : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A))) :
    (fixedComparisonDirectImageMateι A g).app Kp =
      unboundedDirectImageComparisonMap A g Kp.obj := by
  let E := Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) g
  let P := upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) g
  let F := (comparisonUpperStar (ModuleCat.{u + 1} A) Y).mapDerivedCategory
  let G := (comparisonUpperStar (ModuleCat.{u + 1} A) X).mapDerivedCategory
  let R := (Etale.lowerStar (ModuleCat.{u + 1} A) g).rightDerivedFunctor
  let L := (upperStar (ModuleCat.{u + 1} A) g).mapDerivedCategory
  let re := (Etale.lowerStar (ModuleCat.{u + 1} A) g).rightDerivedFunctorPlusCompatibility
  let rp := (lowerStar (ModuleCat.{u + 1} A) g).rightDerivedFunctorPlusCompatibility
  let b := (fixedComparisonDirectImageMatePlus A g).app Kp
  have hc := congrArg (fun z ↦ DerivedCategory.Plus.ι.map z)
    (fixedComparisonDirectImageMatePlus_counit A g Kp)
  simp only [Functor.map_comp, derivedUpperStarLowerStarAdjunctionPlus,
    Etale.derivedUpperStarLowerStarAdjunctionPlus,
    Adjunction.derivedAdjunctionPlus_eq_derivedPlus] at hc
  replace hc : DerivedCategory.Plus.ι.map
      ((fixedComparisonPullbackPlus A g).hom.app
        ((Etale.rightDerivedLowerStarPlus (ModuleCat.{u + 1} A) g).obj Kp)) ≫
      L.map (DerivedCategory.Plus.ι.map b) ≫
      DerivedCategory.Plus.ι.map (P.derivedPlus.counit.app
        ((comparisonUpperStar (ModuleCat.{u + 1} A) X).mapDerivedCategoryPlus.obj Kp)) =
      G.map (DerivedCategory.Plus.ι.map (E.derivedPlus.counit.app Kp)) := hc
  rw [included_pullback, included_counit, included_counit] at hc
  have hn := (unboundedDirectImagePullbackIso A g).hom.naturality (re.hom.app Kp)
  simp only [Functor.comp_map] at hn
  have ht : F.map (re.hom.app Kp) ≫ unboundedDirectImageComparisonMap A g Kp.obj =
      DerivedCategory.Plus.ι.map b ≫ rp.hom.app
        ((comparisonUpperStar (ModuleCat.{u + 1} A) X).mapDerivedCategoryPlus.obj Kp) := by
    apply (P.mapDerivedCategoryRightDerivedAdjunction.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_naturality_left_symm]
    dsimp only [P]
    rw [unboundedDirectImageComparisonMap]
    simp only [F, Functor.comp_obj, ObjectProperty.ι,
      inducedFunctor, Equiv.symm_apply_apply]
    refine Eq.trans (b := L.map (F.map (re.hom.app Kp)) ≫
        (unboundedDirectImagePullbackIso A g).hom.app (R.obj Kp.obj) ≫
          G.map (E.mapDerivedCategoryRightDerivedAdjunction.counit.app Kp.obj)) rfl ?_
    erw [reassoc_of% hn]
    simp only [Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc]
    have hc' := hc
    simp only [Functor.map_comp] at hc'
    have hh := congrArg (fun z ↦
      (unboundedDirectImagePullbackIso A g).hom.app
        ((Etale.rightDerivedLowerStarPlus (ModuleCat.{u + 1} A) g).obj Kp).obj ≫ z) hc'
    simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] at hh
    simpa only [F, G, L, E, P, re, rp, Functor.comp_obj, Functor.comp_map,
      DerivedCategory.Plus.ι, ObjectProperty.ι, inducedFunctor, Functor.mapDerivedCategoryPlus,
      ObjectProperty.lift, ObjectProperty.homMk, Functor.id_obj,
      Etale.rightDerivedLowerStarPlus, Category.assoc] using hh.symm
  rw [← cancel_epi (F.map (re.hom.app Kp)), ht]
  simp only [fixedComparisonDirectImageMateι, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.comp_obj, ← Category.assoc]
  simp [F, re, b]
  rfl

end AlgebraicGeometry.ProEtale
