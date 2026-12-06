/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackSteps
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullbackUnitComponent
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullbackLineComponent

/-! # Realization of the base change of completed diagonal arrows

Let `f : X ⟶ S`. A completed arrow `z : M ⟶ N[2]` on `S` is pulled back to `X` through completed
comparisons `cM`, `cN`. When these are normalized by the condensed realizations (equations with
`endpointComposite`), the realization of the pulled-back arrow is the derived inverse image of the
realization of `z`, through the pull endpoints.

## Main statements

* `exists_completedPullbackNormalization`: the normalized completed comparisons exist.
* `pullback_arrow_of_cones`: pasting of a characterizing equation along compatible functors.
* `realization_pullback_of_comparison`: the realization of an inverse image, for an arbitrary
  exact square of realizations.
* `completedArrow_realization_pullback`: the realization of the pulled-back completed arrow.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

-- Hom types are elaborated through `CategoryStruct.toQuiver`, as in the realization files.
attribute [-instance] CategoryTheory.catToReflQuiver

variable (l : ℕ) [Fact l.Prime]

/-- A completed pullback comparison normalized by the condensed realizations exists. -/
theorem exists_completedPullbackNormalization {X S : Scheme.{u}} (f : X ⟶ S)
    (eX : CompletedRealization l X) (eS : CompletedRealization l S)
    {M : DiagonalCompleted l S} {N : DiagonalCompleted l X}
    {A : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) S}
    {B : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) X}
    (s : eS.F.obj M ≅ A) (t : eX.F.obj N ≅ B) {m : (upperStar Ab.{u + 1} f).obj A.X ⟶ B.X}
    (e : PullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) f A B m) :
    ∃ c : (diagonalRealizationPull l f).obj M ≅ N,
      endpointComposite (Scheme.proEtaleRingModulePullback f (Scheme.purTwistZlCompletion S l)
          (Scheme.purTwistZlCompletion X l) (diagonalPullbackCoefficientIso l f)) eX.F eS.F
        (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
        (diagonalPullbackOrdinaryComparison l f eX eS) M s e.iso = eX.F.map c.hom ≫ t.hom := by
  refine ⟨eX.F.preimageIso (asIso (endpointComposite
    (Scheme.proEtaleRingModulePullback f (Scheme.purTwistZlCompletion S l)
      (Scheme.purTwistZlCompletion X l) (diagonalPullbackCoefficientIso l f)) eX.F eS.F
    (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
    (diagonalPullbackOrdinaryComparison l f eX eS) M s e.iso) ≪≫ t.symm), ?_⟩
  rw [Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Transport of an arrow through a natural isomorphism `H ⋙ F ≅ E ⋙ P` with prescribed
endpoint components. -/
theorem arrow_comp_eq_of_components
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (H : A ⥤ B) (F : B ⥤ C) (E : A ⥤ D) (P : D ⥤ C)
    (e : H ⋙ F ≅ E ⋙ P)
    {U L : A} {U' L' : B} {V W : D} {V' W' : C}
    (t₀ : H.obj U ≅ U') (t₁ : H.obj L ≅ L')
    (s₀ : E.obj U ≅ V) (s₀' : F.obj U' ≅ V')
    (s₁ : E.obj L ⟶ W) (s₁' : F.obj L' ⟶ W')
    (p₀ : P.obj V ⟶ V') (p₁ : P.obj W ⟶ W')
    (h₀ : e.hom.app U ≫ P.map s₀.hom ≫ p₀ = F.map t₀.hom ≫ s₀'.hom)
    (h₁ : e.hom.app L ≫ P.map s₁ ≫ p₁ = F.map t₁.hom ≫ s₁')
    (z : U ⟶ L) :
    P.map (s₀.inv ≫ E.map z ≫ s₁) ≫ p₁ =
      p₀ ≫ s₀'.inv ≫ F.map (t₀.inv ≫ H.map z ≫ t₁.hom) ≫ s₁' := by
  apply (cancel_epi (e.hom.app U ≫ P.map s₀.hom)).mp
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₀]
  simp only [Iso.hom_inv_id_assoc]
  rw [← F.map_comp_assoc, t₀.hom_inv_id, F.map_id, Category.id_comp]
  rw [← P.map_comp_assoc, s₀.hom_inv_id, P.map_id, Category.id_comp]
  have hn : F.map (H.map z) ≫ e.hom.app L =
      e.hom.app U ≫ P.map (E.map z) := e.hom.naturality z
  rw [← reassoc_of% hn]
  exact congrArg (fun k ↦ F.map (H.map z) ≫ k) h₁

/-- Pasting of a characterizing equation along compatible functors: if `z` satisfies
`F(z) ≫ b = a ≫ J(θ)`, the tower arrows `θ`, `θ'` are compatible under `G`, and the cones `a`, `b`
are compatible with the cones `a'`, `b'` through `T` and `M`, then the transport of `z` through
`H` and the endpoint isomorphisms satisfies `F'(z') ≫ b' = a' ≫ J'(θ')`. -/
theorem pullback_arrow_of_cones
    {A B C D E E' : Type*}
    [Category A] [Category B] [Category C] [Category D] [Category E] [Category E']
    (H : A ⥤ B) (F : A ⥤ C) (F' : B ⥤ D) (P : C ⥤ D)
    (J : E ⥤ C) (G : E ⥤ E') (J' : E' ⥤ D)
    (T : F ⋙ P ≅ H ⋙ F') (M : J ⋙ P ⟶ G ⋙ J')
    {U L : A} {U' L' : B} {V W : E} {V' W' : E'}
    (cu : H.obj U ≅ U') (cl : H.obj L ≅ L')
    (a : F.obj U ⟶ J.obj V) (b : F.obj L ⟶ J.obj W)
    (a' : F'.obj U' ⟶ J'.obj V') (b' : F'.obj L' ⟶ J'.obj W')
    (q : G.obj V ⟶ V') (t : G.obj W ⟶ W')
    (z : U ⟶ L) (θ : V ⟶ W) (θ' : V' ⟶ W')
    (hz : F.map z ≫ b = a ≫ J.map θ)
    (hθ : G.map θ ≫ t = q ≫ θ')
    (hu : T.inv.app U ≫ P.map a ≫ M.app V ≫ J'.map q = F'.map cu.hom ≫ a')
    (hl : T.inv.app L ≫ P.map b ≫ M.app W ≫ J'.map t = F'.map cl.hom ≫ b') :
    F'.map (cu.inv ≫ H.map z ≫ cl.hom) ≫ b' = a' ≫ J'.map θ' := by
  have hn := T.inv.naturality z
  have hm := M.naturality θ
  simp only [Functor.comp_map] at hn hm
  calc
    _ = F'.map cu.inv ≫ F'.map (H.map z) ≫ (F'.map cl.hom ≫ b') := by
      simp only [Functor.map_comp, Category.assoc]
    _ = F'.map cu.inv ≫ F'.map (H.map z) ≫ T.inv.app L ≫
        P.map b ≫ M.app W ≫ J'.map t := by rw [← hl]
    _ = F'.map cu.inv ≫ T.inv.app U ≫ P.map (F.map z) ≫
        P.map b ≫ M.app W ≫ J'.map t := by rw [reassoc_of% hn]
    _ = F'.map cu.inv ≫ T.inv.app U ≫ P.map a ≫
        P.map (J.map θ) ≫ M.app W ≫ J'.map t := by
      rw [← P.map_comp_assoc, hz, P.map_comp]
      simp only [Category.assoc]
    _ = F'.map cu.inv ≫ T.inv.app U ≫ P.map a ≫
        M.app V ≫ J'.map (G.map θ) ≫ J'.map t := by rw [reassoc_of% hm]
    _ = F'.map cu.inv ≫ (T.inv.app U ≫ P.map a ≫ M.app V ≫ J'.map q) ≫
        J'.map θ' := by
      rw [← J'.map_comp, hθ, J'.map_comp]
      simp only [Category.assoc]
    _ = _ := by
      rw [hu]
      simp only [Category.assoc, ← F'.map_comp_assoc, Iso.inv_hom_id, F'.map_id,
        Category.id_comp]

/-- A single-to-shifted-single arrow realized through an exact functor and endpoint
isomorphisms, written with `SpTowerClasses.mapSingleArrow`. -/
theorem mapSingleArrow_endpoints
    {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : C} {X' Y' : D} (s : F.obj X ≅ X') (t : F.obj Y ≅ Y')
    (z : (DerivedCategory.singleFunctor C 0).obj X ⟶
      ((DerivedCategory.singleFunctor C 0).obj Y)⟦(2 : ℤ)⟧) :
    ((F.mapDerivedCategorySingleFunctor 0).app X ≪≫
        (DerivedCategory.singleFunctor D 0).mapIso s).inv ≫ F.mapDerivedCategory.map z ≫
      (F.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        (((F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
          (DerivedCategory.singleFunctor D 0).map t.hom)⟦(2 : ℤ)⟧') =
    (DerivedCategory.singleFunctor D 0).map s.inv ≫
      SpTowerClasses.mapSingleArrow F (2 : ℤ) z ≫
      ((DerivedCategory.singleFunctor D 0).map t.hom)⟦(2 : ℤ)⟧' := by
  simp [SpTowerClasses.mapSingleArrow]


attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- Realization of the inverse image of a single-to-shifted-single arrow `z : M ⟶ N[2]`: given
an exact square `e : Pl ⋙ FX ≅ FS ⋙ Up` of realizations and inverse images, a functor `Ld`
identified with the derived functor of `Up` by `q`, and endpoint identifications compatible
with `e` (`hM`, `hN`), the image under `Ld` of the realization of `z` is the realization of the
inverse image of `z`, conjugated by the endpoint identifications. -/
theorem realization_pullback_of_comparison
    {A A' B B' : Type*} [Category A] [Category A'] [Category B] [Category B']
    [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
    [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B]
    [HasDerivedCategory B']
    (Pl : A ⥤ A') (FX : A' ⥤ B') (FS : A ⥤ B) (Up : B ⥤ B')
    [Pl.Additive] [FX.Additive] [FS.Additive] [Up.Additive]
    [PreservesFiniteLimits Pl] [PreservesFiniteColimits Pl]
    [PreservesFiniteLimits FX] [PreservesFiniteColimits FX]
    [PreservesFiniteLimits FS] [PreservesFiniteColimits FS]
    [PreservesFiniteLimits Up] [PreservesFiniteColimits Up]
    (e : Pl ⋙ FX ≅ FS ⋙ Up) (Ld : DerivedCategory B ⥤ DerivedCategory B') {_ : Ld.CommShift ℤ}
    (q : Ld ≅ Up.mapDerivedCategory)
    (Φ : Pl.mapDerivedCategory ⋙ FX.mapDerivedCategory ≅ FS.mapDerivedCategory ⋙ Ld)
    (hΦ : Φ = Functor.mapDerivedCategorySquareIso e ≪≫
      Functor.isoWhiskerLeft FS.mapDerivedCategory q.symm)
    [NatTrans.CommShift Φ.hom ℤ]
    {M N : A} {M' N' : A'} {P Q : B} {P' Q' : B'}
    (sM : FS.obj M ≅ P) (sN : FS.obj N ≅ Q) (sM' : FX.obj M' ≅ P') (sN' : FX.obj N' ≅ Q')
    (uM : Up.obj P ≅ P') (uN : Up.obj Q ≅ Q') (cM : Pl.obj M ≅ M') (cN : Pl.obj N ≅ N')
    (hM : e.hom.app M ≫ Up.map sM.hom ≫ uM.hom = FX.map cM.hom ≫ sM'.hom)
    (hN : e.hom.app N ≫ Up.map sN.hom ≫ uN.hom = FX.map cN.hom ≫ sN'.hom)
    (z : (DerivedCategory.singleFunctor A 0).obj M ⟶
      ((DerivedCategory.singleFunctor A 0).obj N)⟦(2 : ℤ)⟧)
    (spP : Ld.obj ((DerivedCategory.singleFunctor B 0).obj P) ≅
      (DerivedCategory.singleFunctor B' 0).obj (Up.obj P))
    (hspP : spP = q.app ((DerivedCategory.singleFunctor B 0).obj P) ≪≫
      (Up.mapDerivedCategorySingleFunctor 0).app P)
    (spQ : Ld.obj ((DerivedCategory.singleFunctor B 0).obj Q) ≅
      (DerivedCategory.singleFunctor B' 0).obj (Up.obj Q))
    (hspQ : spQ = q.app ((DerivedCategory.singleFunctor B 0).obj Q) ≪≫
      (Up.mapDerivedCategorySingleFunctor 0).app Q)
    (dM : Ld.obj ((DerivedCategory.singleFunctor B 0).obj P) ⟶
      (DerivedCategory.singleFunctor B' 0).obj P')
    (hdM : dM = spP.hom ≫ (DerivedCategory.singleFunctor B' 0).map uM.hom)
    (dN : Ld.obj ((DerivedCategory.singleFunctor B 0).obj Q) ⟶
      (DerivedCategory.singleFunctor B' 0).obj Q')
    (hdN : dN = spQ.hom ≫ (DerivedCategory.singleFunctor B' 0).map uN.hom)
    (shN : Ld.obj (((DerivedCategory.singleFunctor B 0).obj Q)⟦(2 : ℤ)⟧) ⟶
      ((DerivedCategory.singleFunctor B' 0).obj Q')⟦(2 : ℤ)⟧)
    (hshN : shN = (Ld.commShiftIso (2 : ℤ)).hom.app _ ≫ dN⟦(2 : ℤ)⟧')
    (pM : Pl.mapDerivedCategory.obj ((DerivedCategory.singleFunctor A 0).obj M) ≅
      (DerivedCategory.singleFunctor A' 0).obj M')
    (hpM : pM = (Pl.mapDerivedCategorySingleFunctor 0).app M ≪≫
      (DerivedCategory.singleFunctor A' 0).mapIso cM)
    (pN : Pl.mapDerivedCategory.obj (((DerivedCategory.singleFunctor A 0).obj N)⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor A' 0).obj N')⟦(2 : ℤ)⟧)
    (hpN : pN = (Pl.mapDerivedCategory.commShiftIso (2 : ℤ)).app _ ≪≫
      (shiftFunctor (DerivedCategory A') (2 : ℤ)).mapIso
        ((Pl.mapDerivedCategorySingleFunctor 0).app N ≪≫
          (DerivedCategory.singleFunctor A' 0).mapIso cN)) :
    Ld.map ((DerivedCategory.singleFunctor B 0).map sM.inv ≫
          SpTowerClasses.mapSingleArrow FS (2 : ℤ) z ≫
          ((DerivedCategory.singleFunctor B 0).map sN.hom)⟦(2 : ℤ)⟧') ≫ shN =
      dM ≫ (DerivedCategory.singleFunctor B' 0).map sM'.inv ≫
          SpTowerClasses.mapSingleArrow FX (2 : ℤ)
            (pM.inv ≫ Pl.mapDerivedCategory.map z ≫ pN.hom) ≫
          ((DerivedCategory.singleFunctor B' 0).map sN'.hom)⟦(2 : ℤ)⟧' := by
  subst hshN hdM hdN hspP hspQ hpM hpN
  have h₀ := derived_endpoint_square Pl FX FS Up e M cM sM sM' uM Ld q hM
  have hN₀ := derived_endpoint_square Pl FX FS Up e N cN sN sN' uN Ld q hN
  rw [← hΦ] at h₀ hN₀
  have h₁ := shifted_endpoint_square Pl.mapDerivedCategory FX.mapDerivedCategory
    FS.mapDerivedCategory Ld Φ.hom 2 _ _ _ _ hN₀
  have key := arrow_comp_eq_of_components Pl.mapDerivedCategory FX.mapDerivedCategory
    FS.mapDerivedCategory Ld Φ
    ((Pl.mapDerivedCategorySingleFunctor 0).app M ≪≫
      (DerivedCategory.singleFunctor A' 0).mapIso cM)
    ((Pl.mapDerivedCategory.commShiftIso (2 : ℤ)).app _ ≪≫
      (shiftFunctor (DerivedCategory A') (2 : ℤ)).mapIso
        ((Pl.mapDerivedCategorySingleFunctor 0).app N ≪≫
          (DerivedCategory.singleFunctor A' 0).mapIso cN))
    ((FS.mapDerivedCategorySingleFunctor 0).app M ≪≫
      (DerivedCategory.singleFunctor B 0).mapIso sM)
    ((FX.mapDerivedCategorySingleFunctor 0).app M' ≪≫
      (DerivedCategory.singleFunctor B' 0).mapIso sM')
    _ _ _ _ h₀ h₁ z
  rw [mapSingleArrow_endpoints, mapSingleArrow_endpoints] at key
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc] at key ⊢
  exact key

variable {l}

/-- The realization of the inverse image along `f` of a completed arrow `z : M ⟶ N[2]`, through
completed comparisons `cM`, `cN` normalized by the realizations, is the derived inverse image of
the realization of `z`, composed with the pull endpoints `eM`, `eN`. -/
theorem completedArrow_realization_pullback {X S : Scheme.{u}} (f : X ⟶ S)
    [DiagonalTraceLocalizations l X] [DiagonalTraceLocalizations l S]
    (eX : CompletedRealization l X) (eS : CompletedRealization l S)
    {M N : DiagonalCompleted l S} {M' N' : DiagonalCompleted l X}
    {A B : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) S}
    {A' B' : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) X}
    (sM : eS.F.obj M ≅ A) (sN : eS.F.obj N ≅ B) (sM' : eX.F.obj M' ≅ A')
    (sN' : eX.F.obj N' ≅ B')
    {mM : (upperStar Ab.{u + 1} f).obj A.X ⟶ A'.X} {mN : (upperStar Ab.{u + 1} f).obj B.X ⟶ B'.X}
    (eM : PullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) f A A' mM)
    (eN : PullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) f B B' mN)
    (cM : (diagonalRealizationPull l f).obj M ≅ M') (cN : (diagonalRealizationPull l f).obj N ≅ N')
    (hM : endpointComposite (Scheme.proEtaleRingModulePullback f
        (Scheme.purTwistZlCompletion S l) (Scheme.purTwistZlCompletion X l)
        (diagonalPullbackCoefficientIso l f)) eX.F eS.F
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
      (diagonalPullbackOrdinaryComparison l f eX eS) M sM eM.iso = eX.F.map cM.hom ≫ sM'.hom)
    (hN : endpointComposite (Scheme.proEtaleRingModulePullback f
        (Scheme.purTwistZlCompletion S l) (Scheme.purTwistZlCompletion X l)
        (diagonalPullbackCoefficientIso l f)) eX.F eS.F
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
      (diagonalPullbackOrdinaryComparison l f eX eS) N sN eN.iso = eX.F.map cN.hom ≫ sN'.hom)
    (z : (DerivedCategory.singleFunctor (DiagonalCompleted l S) 0).obj M ⟶
      ((DerivedCategory.singleFunctor (DiagonalCompleted l S) 0).obj N)⟦(2 : ℤ)⟧) :
    (derivedUpper (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).map
        ((DerivedCategory.singleFunctor
            (Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) S) 0).map sM.inv ≫
          SpTowerClasses.mapSingleArrow eS.F (2 : ℤ) z ≫
          ((DerivedCategory.singleFunctor
            (Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) S) 0).map sN.hom)⟦(2 : ℤ)⟧') ≫
        eN.shift =
      eM.derived ≫
        (DerivedCategory.singleFunctor
          (Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) X) 0).map sM'.inv ≫
          SpTowerClasses.mapSingleArrow eX.F (2 : ℤ)
            ((diagonalRealizationPullSingle l f cM).inv ≫
              (diagonalRealizationPull l f).mapDerivedCategory.map z ≫
              (diagonalRealizationPullShift l f cN 2).hom) ≫
          ((DerivedCategory.singleFunctor
            (Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) X) 0).map sN'.hom)⟦(2 : ℤ)⟧' := by
  have := derived_comparison_shift l f eX eS
  exact realization_pullback_of_comparison (diagonalRealizationPull l f) eX.F eS.F
    (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
    (diagonalPullbackOrdinaryComparison l f eX eS)
    (derivedUpper (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
    (CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
      (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
    (diagonalPullbackDerivedComparison l f eX eS) (derived_comparison_eq l f eX eS)
    sM sN sM' sN' eM.iso eN.iso cM cN hM hN z _ (single_pullback_eq _ f A) _
    (single_pullback_eq _ f B) _ (by rw [PullEndpoint.derived]) eN.derived
    (by rw [PullEndpoint.derived]) _ (by rw [PullEndpoint.shift]) _
    (by rw [diagonalRealizationPullSingle]) _
    (by rw [diagonalRealizationPullShift, diagonalRealizationPullSingle])

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
