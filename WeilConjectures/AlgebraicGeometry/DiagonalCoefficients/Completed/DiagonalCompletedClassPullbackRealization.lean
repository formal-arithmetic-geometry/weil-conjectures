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

Let `g : Y' ⟶ Y`. A completed arrow `z : Δ_* ℤ_ℓ ⟶ ℤ_ℓ(1)[2]` on `W = ℙ¹_Y ×_Y ℙ¹_Y` is pulled back
to `W'` along `baseW g` through completed source and line comparisons `cs`, `cl`. When these are
normalized by the condensed realizations (`CompletedSourcePullbackNormalization`,
`CompletedLinePullbackNormalization`), the realization of the pulled-back arrow is the derived
inverse image of the realization of `z`, through the ordinary supported-source comparison and the
positive-line endpoint.

## Main statements

* `exists_completedSourcePullbackNormalization`, `exists_completedLinePullbackNormalization`:
  the normalized completed comparisons exist.
* `diagonalCompletedArrow_realization_pullback`: the realization of the pulled-back arrow.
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

/-- A characterizing equation `R(δ) ≫ target = source ≫ J(f)`, where `source` and `target` end
with the inverses of identifications `a`, `b`, is equivalent to `R(δ) ≫ t = s ≫ J(θ)` for the
conjugate `θ = a⁻¹ ≫ f ≫ b` of `f`. -/
theorem comp_map_eq_iff_of_conj {C D E : Type*} [Category C] [Category D] [Category E]
    (R : C ⥤ D) (J : E ⥤ D) {P Q : C} {K₁ K₂ V W : E} (δ : P ⟶ Q) (f : K₁ ⟶ K₂)
    (a : K₁ ≅ V) (b : K₂ ≅ W) (θ : V ⟶ W) (s : R.obj P ⟶ J.obj V) (t : R.obj Q ⟶ J.obj W)
    (source : R.obj P ⟶ J.obj K₁) (target : R.obj Q ⟶ J.obj K₂)
    (hs : source = s ≫ J.map a.inv) (ht : target = t ≫ J.map b.inv)
    (hθ : θ = a.inv ≫ f ≫ b.hom) :
    R.map δ ≫ target = source ≫ J.map f ↔ R.map δ ≫ t = s ≫ J.map θ := by
  subst hs ht hθ
  constructor
  · intro h
    have h' := h =≫ J.map b.hom
    simp only [Category.assoc, ← J.map_comp, Iso.inv_hom_id, J.map_id, Category.comp_id] at h'
    rw [h']
  · intro h
    rw [← Category.assoc, h]
    simp only [Category.assoc, ← J.map_comp, Iso.hom_inv_id, Category.comp_id]

/-- Naturality of `Ext` classes under an exact functor `G`, read in the derived categories:
`σ ∘ c' = G(c) ∘ ρ` gives the corresponding square of derived morphisms. -/
theorem _root_.CategoryTheory.Abelian.Ext.mapExactFunctor_naturality_hom
    {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasExt C] [HasExt D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {X Y : C} {X' Y' : D} {n : ℕ} (c : Ext X Y n) (c' : Ext X' Y' n)
    (σ : G.obj X ⟶ X') (ρ : G.obj Y ⟶ Y')
    (h : (Ext.mk₀ σ).comp c' (zero_add n) =
      (c.mapExactFunctor G).comp (Ext.mk₀ ρ) (add_zero n)) :
    G.mapDerivedCategory.map c.hom ≫
        (G.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app _ ≫
        (((G.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
          (DerivedCategory.singleFunctor D 0).map ρ)⟦(n : ℤ)⟧') =
      ((G.mapDerivedCategorySingleFunctor 0).hom.app X ≫
        (DerivedCategory.singleFunctor D 0).map σ) ≫ c'.hom := by
  have h' := congrArg Ext.hom h
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    Ext.mapExactFunctor_hom] at h'
  rw [Category.assoc, h']
  simp [ShiftedHom.map]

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

variable {l}

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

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
  have h₀ := derived_endpoint_square
    (Scheme.proEtaleRingModulePullback f (Scheme.purTwistZlCompletion S l)
      (Scheme.purTwistZlCompletion X l) (diagonalPullbackCoefficientIso l f))
    eX.F eS.F (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
    (diagonalPullbackOrdinaryComparison l f eX eS) M cM sM sM' eM.iso
    (derivedUpper (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
    (CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
      (Profinite.continuousMapRingObj.{u} ℤ_[l]) f) hM
  have hN₀ := derived_endpoint_square
    (Scheme.proEtaleRingModulePullback f (Scheme.purTwistZlCompletion S l)
      (Scheme.purTwistZlCompletion X l) (diagonalPullbackCoefficientIso l f))
    eX.F eS.F (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
    (diagonalPullbackOrdinaryComparison l f eX eS) N cN sN sN' eN.iso
    (derivedUpper (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
    (CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
      (Profinite.continuousMapRingObj.{u} ℤ_[l]) f) hN
  rw [← derived_comparison_eq] at h₀ hN₀
  have := derived_comparison_shift l f eX eS
  have h₁ := shifted_endpoint_square
    (diagonalRealizationPull l f).mapDerivedCategory eX.F.mapDerivedCategory
    eS.F.mapDerivedCategory (derivedUpper (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
    (diagonalPullbackDerivedComparison l f eX eS).hom 2 _ _ _ _ hN₀
  have key := arrow_comp_eq_of_components
    (diagonalRealizationPull l f).mapDerivedCategory
    eX.F.mapDerivedCategory eS.F.mapDerivedCategory
    (derivedUpper (Profinite.continuousMapRingObj.{u} ℤ_[l]) f)
    (diagonalPullbackDerivedComparison l f eX eS)
    (diagonalRealizationPullSingle l f cM) (diagonalRealizationPullShift l f cN 2)
    ((eS.F.mapDerivedCategorySingleFunctor 0).app M ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso sM)
    ((eX.F.mapDerivedCategorySingleFunctor 0).app M' ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso sM')
    _ _ _ _ h₀ h₁ z
  rw [mapSingleArrow_endpoints, mapSingleArrow_endpoints] at key
  simp only [PullEndpoint.shift, PullEndpoint.derived, single_pullback_eq, Iso.trans_hom,
    Iso.app_hom, Functor.map_comp, Category.assoc] at key ⊢
  convert key using 3


end AlgebraicGeometry.ProEtale.DiagonalCoefficients
