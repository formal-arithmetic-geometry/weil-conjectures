/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.PoincareDuality.ProjectionFormulaCompositionIntegral
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionExchange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTensorIso
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTensorUnit
public import WeilConjectures.SmoothPurity.EtaleReductionChosenComparison
public import WeilConjectures.SmoothPurity.EtaleReductionExceptionalProjection
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMate
public import WeilConjectures.SmoothPurity.IntegralUpperShriekTensorMapComp
public import WeilConjectures.Tactic.TransportExact

/-!
# The reduction modulo `ℓⁿ` of the integral tensor maps `Rf^! 𝒪_E ⊗ f^* K ⟶ Rf^! K`

Write `red_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ D(X_ét, 𝒪_E ⧸ ℓⁿ)` for the reduction modulo `ℓⁿ` read on the small
étale site. This file shows:

* `ProEtale.CondensedRing.etaleReduction_map_boundedConstructibleExceptionalProjectionMorphism`:
  through the canonical comparisons of `red` with `Rf_!`
  (`etaleReductionLowerShriekIsoOfCompactification`),
  the pullbacks and the tensor products, the reduction of the exceptional projection morphism
  `Rf_! T ⊗ B ⟶ Rf_!(T ⊗ f^* B)` of bounded constructible `𝒪_E`-complexes is the projection map
  of étale sheaves of `𝒪_E ⧸ ℓⁿ`-modules (`Etale.projectionMap`);
* `ProEtale.CondensedRing.etaleReduction_map_upperShriekTensorMap`: the reduction of the integral
  tensor map `θ_f(K) : Rf^! 𝒪_E ⊗ f^* K ⟶ Rf^! K`
  (`ProEtale.CondensedRing.PadicIntegersRingObj.upperShriekTensorMap`) is the canonical tensor
  map `ω_f ⊗ᴸ Lf^* K' ⟶ Rf^! K'` of étale sheaves (`Etale.dualizingComplexTensorMap`).

The first statement is proved along a compactification `X ⟶[i] P ⟶[p] Y`, from the reductions of
the projection morphism of `Rp_*` and of the projection comparison of `i_!`
(`ProEtale.CondensedRing.etaleReduction_map_projectionMorphism`,
`ProEtale.CondensedRing.etaleReduction_map_projectionComparison`); the second one follows by
transposition (`CategoryTheory.Adjunction.map_projectionTensorMap`).
-/

@[expose] public section

universe u

namespace CategoryTheory.Adjunction

open MonoidalCategory

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D']
  {TC : C ⥤ C'} {TD : D ⥤ D'}
  (τC : ∀ A B : C, TC.obj (A ⊗ B) ≅ TC.obj A ⊗ TC.obj B)
  (τD : ∀ A B : D, TD.obj (A ⊗ B) ≅ TD.obj A ⊗ TD.obj B)
  {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'} (adj : L ⊣ R) (adj' : L' ⊣ R')
  {F : D ⥤ C} {F' : D' ⥤ C'} {ιL : L ⋙ TD ≅ TC ⋙ L'} {ιR : R ⋙ TC ≅ TD ⋙ R'}
  {ιF : F ⋙ TC ≅ TD ⋙ F'}
  (π : ∀ (M : C) (N : D), L.obj M ⊗ N ⟶ L.obj (M ⊗ F.obj N)) [iπ : ∀ M N, IsIso (π M N)]
  (π' : ∀ (M : C') (N : D'), L'.obj M ⊗ N ⟶ L'.obj (M ⊗ F'.obj N)) [iπ' : ∀ M N, IsIso (π' M N)]

/-- `CategoryTheory.Adjunction.map_projectionTensorMap` at the unit, followed by the left
unitor: if `T` carries the left unitor to the left unitor through `τ` and a comparison
`u : T 𝟙 ⟶ 𝟙`, then `ιR` and `ιF` intertwine the tensor maps `R 𝟙 ⊗ F N ⟶ R N` and
`R' 𝟙 ⊗ F' N' ⟶ R' N'`. -/
theorem map_projectionTensorMap_comp_leftUnitor (h : adj.IsMateSquare adj' ιL ιR)
    (hτD : ∀ {A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B'),
      TD.map (f ⊗ₘ g) ≫ (τD A' B').hom = (τD A B).hom ≫ (TD.map f ⊗ₘ TD.map g))
    (hπ' : ∀ {M M' : C'} (φ : M ⟶ M') (N : D'),
      L'.map φ ▷ N ≫ π' M' N = π' M N ≫ L'.map (φ ▷ F'.obj N))
    (hπ : ∀ (M : C) (N : D), TD.map (π M N) ≫ ιL.hom.app (M ⊗ F.obj N) ≫
        L'.map ((τC M (F.obj N)).hom ≫ TC.obj M ◁ ιF.hom.app N) =
      (τD (L.obj M) N).hom ≫ ιL.hom.app M ▷ TD.obj N ≫ π' (TC.obj M) (TD.obj N))
    (N : D) (u : TD.obj (𝟙_ D) ⟶ 𝟙_ D')
    (hl : TD.map (λ_ N).hom = (τD (𝟙_ D) N).hom ≫ u ▷ TD.obj N ≫ (λ_ (TD.obj N)).hom) :
    TC.map (adj.projectionTensorMap π (𝟙_ D) N ≫ R.map (λ_ N).hom) ≫ ιR.hom.app N =
      (τC (R.obj (𝟙_ D)) (F.obj N)).hom ≫ ((ιR.hom.app (𝟙_ D) ≫ R'.map u) ⊗ₘ ιF.hom.app N) ≫
        adj'.projectionTensorMap π' (𝟙_ D') (TD.obj N) ≫ R'.map (λ_ (TD.obj N)).hom := by
  have hR := ιR.hom.naturality (λ_ N).hom
  dsimp only [Functor.comp_map] at hR
  rw [Functor.map_comp, Category.assoc, hR, hl, Functor.map_comp, Functor.map_comp,
    reassoc_of% (map_projectionTensorMap τC τD adj adj' π π' h hτD hπ' hπ (𝟙_ D) N),
    ← projectionTensorMap_naturality_left_assoc adj' π' hπ', tensorHom_comp_whiskerRight_assoc]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Etale

open CategoryTheory MonoidalCategory

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {S T : Scheme.{u}} (g : S ⟶ T)
  [HasCompactification g]

/-- The components `Rg_! M ⊗ᴸ N ⟶ Rg_!(M ⊗ᴸ Lg^* N)` of the projection map of `g`, for finite
coefficients. -/
noncomputable def projectionMapComponent
    (M : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(g)_![ModuleCat.{u + 1} Λ]).obj M ⊗ N ⟶
      (R(g)_![ModuleCat.{u + 1} Λ]).obj
        (M ⊗ (upperStar (ModuleCat.{u + 1} Λ) g).leftDerivedFunctor.obj N) :=
  ((projectionMap (ModuleCat.{u + 1} Λ) g).app M).app N

instance (M : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsIso (projectionMapComponent Λ g M N) := by
  rw [projectionMapComponent]
  infer_instance

omit [Finite Λ] in
/-- The components of the projection map are natural in the first variable. -/
lemma projectionMapComponent_naturality
    {M M' : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : M ⟶ M') (N : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(g)_![ModuleCat.{u + 1} Λ]).map φ ▷ N ≫ projectionMapComponent Λ g M' N =
      projectionMapComponent Λ g M N ≫
        (R(g)_![ModuleCat.{u + 1} Λ]).map
          (φ ▷ (upperStar (ModuleCat.{u + 1} Λ) g).leftDerivedFunctor.obj N) :=
  NatTrans.congr_app ((projectionMap _ g).naturality φ) N

/-- The tensor map `ω_g ⊗ᴸ Lg^* K ⟶ Rg^! K` is the tensor map of `Rg_! ⊣ Rg^!` for the components
of the projection map, followed by the left unitor. -/
lemma dualizingComplexTensorMap_eq_projectionTensorMap
    (K : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    dualizingComplexTensorMap Λ g K =
      (rightDerivedUpperShriekAdjunction Λ g).projectionTensorMap (projectionMapComponent Λ g)
          (𝟙_ _) K ≫ (R(g)^![Λ]).map (λ_ K).hom :=
  rfl

end AlgebraicGeometry.Etale

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

attribute [local instance high] HasCompactification.of_over quasiCompact_left_of_over

/-- **The reduction modulo `ℓⁿ` of the exceptional projection morphism**: through the canonical
comparison of `red` with `Rf_!` (`etaleReductionLowerShriekIsoOfCompactification` of the chosen
compactification), the comparison of `red` with the pullback and the tensor isomorphisms of
`red`, the reduction of the exceptional projection morphism `Rf_! T ⊗ B ⟶ Rf_!(T ⊗ f^* B)` of
bounded constructible `𝒪_E`-complexes is the projection map of étale sheaves. -/
theorem etaleReduction_map_boundedConstructibleExceptionalProjectionMorphism (f : X ⟶ Y)
    (T : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (etaleReduction ℓ E.val n Y).map
        (PadicIntegersRingObj.boundedConstructibleExceptionalProjectionMorphism ℓ E.val f T B) ≫
      (etaleReductionLowerShriekIsoOfCompactification ℓ E.val n
        (compactificationOverField f)).hom.app _ ≫
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
          f.left).map
        ((etaleReductionTensorIso ℓ E.val n _ _).hom ≫
          (etaleReduction ℓ E.val n X).obj T ◁ (etaleReductionUpperStarIso ℓ E.val n f).hom.app B) =
    (etaleReductionTensorIso ℓ E.val n _ _).hom ≫
      (etaleReductionLowerShriekIsoOfCompactification ℓ E.val n
        (compactificationOverField f)).hom.app T ▷ (etaleReduction ℓ E.val n Y).obj B ≫
      ((Etale.projectionMap (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) f.left).app
        _).app _ := by
  have hc := etaleReduction_map_exceptionalProjectionMorphismOfCompactification ℓ E n
    (compactificationOverField f) T B
  rw [← PadicIntegersRingObj.boundedConstructibleExceptionalProjectionMorphism_eq_homMk] at hc
  have hx : ((Etale.projectionMapOfCompactification
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) (compactificationOverField f)).app
          ((etaleReduction ℓ E.val n X).obj T)).app ((etaleReduction ℓ E.val n Y).obj B) ≫
      (Etale.rightDerivedLowerShriekOfCompactificationIso (integersModPowCoeff.{u} ℓ E.val n)
        (compactificationOverField f) (HasCompactification.compactification f.left)).hom.app
        ((etaleReduction ℓ E.val n X).obj T ⊗ (etaleReduction ℓ E.val n Y ⋙
          (Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            f.left).leftDerivedFunctor).obj B) =
      (Etale.rightDerivedLowerShriekOfCompactificationIso (integersModPowCoeff.{u} ℓ E.val n)
        (compactificationOverField f) (HasCompactification.compactification f.left)).hom.app
          ((etaleReduction ℓ E.val n X).obj T) ▷ (etaleReduction ℓ E.val n Y).obj B ≫
      ((Etale.projectionMap (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) f.left).app
        ((etaleReduction ℓ E.val n X).obj T)).app ((etaleReduction ℓ E.val n Y).obj B) := by
    transport_exact
      Etale.projectionMapOfCompactification_rightDerivedLowerShriekOfCompactificationIso
        (integersModPowCoeff.{u} ℓ E.val n) (compactificationOverField f)
        (HasCompactification.compactification f.left) ((etaleReduction ℓ E.val n X).obj T)
        ((etaleReduction ℓ E.val n Y).obj B)
  rw [etaleReductionLowerShriekIsoOfCompactification_eq_chosenShriekIso]
  simp only [etaleReductionChosenShriekIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.assoc,
    Etale.unboundedCompactSupportFormalism_shriekIso, comp_whiskerRight]
  erw [← NatTrans.naturality]
  rw [← hx]
  have hc' := hc =≫
    (Etale.rightDerivedLowerShriekOfCompactificationIso (integersModPowCoeff.{u} ℓ E.val n)
      (compactificationOverField f) (HasCompactification.compactification f.left)).hom.app
        ((etaleReduction ℓ E.val n X).obj T ⊗ (etaleReduction ℓ E.val n Y ⋙
          (Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            f.left).leftDerivedFunctor).obj B)
  simp only [Category.assoc] at hc'
  transport_exact hc'
/-- `etaleReduction_map_boundedConstructibleExceptionalProjectionMorphism`, with the projection
map written through its components `Etale.projectionMapComponent` for the coefficient ring
`𝒪_E ⧸ ℓⁿ`. -/
theorem etaleReduction_map_boundedConstructibleExceptionalProjectionMorphism_component
    (f : X ⟶ Y) (T : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (etaleReduction ℓ E.val n Y).map
        (PadicIntegersRingObj.boundedConstructibleExceptionalProjectionMorphism ℓ E.val f T B) ≫
      (etaleReductionLowerShriekIsoOfCompactification ℓ E.val n
        (compactificationOverField f)).hom.app _ ≫
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
          f.left).map
        ((etaleReductionTensorIso ℓ E.val n _ _).hom ≫
          (etaleReduction ℓ E.val n X).obj T ◁ (etaleReductionUpperStarIso ℓ E.val n f).hom.app B) =
    (etaleReductionTensorIso ℓ E.val n _ _).hom ≫
      (etaleReductionLowerShriekIsoOfCompactification ℓ E.val n
        (compactificationOverField f)).hom.app T ▷ (etaleReduction ℓ E.val n Y).obj B ≫
      Etale.projectionMapComponent (integersModPowCoeff.{u} ℓ E.val n) f.left
        ((etaleReduction ℓ E.val n X).obj T) ((etaleReduction ℓ E.val n Y).obj B) := by
  have hc := etaleReduction_map_exceptionalProjectionMorphismOfCompactification ℓ E n
    (compactificationOverField f) T B
  rw [← PadicIntegersRingObj.boundedConstructibleExceptionalProjectionMorphism_eq_homMk] at hc
  have hx : ((Etale.projectionMapOfCompactification
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) (compactificationOverField f)).app
          ((etaleReduction ℓ E.val n X).obj T)).app ((etaleReduction ℓ E.val n Y).obj B) ≫
      (Etale.rightDerivedLowerShriekOfCompactificationIso (integersModPowCoeff.{u} ℓ E.val n)
        (compactificationOverField f) (HasCompactification.compactification f.left)).hom.app
        ((etaleReduction ℓ E.val n X).obj T ⊗ (etaleReduction ℓ E.val n Y ⋙
          (Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            f.left).leftDerivedFunctor).obj B) =
      (Etale.rightDerivedLowerShriekOfCompactificationIso (integersModPowCoeff.{u} ℓ E.val n)
        (compactificationOverField f) (HasCompactification.compactification f.left)).hom.app
          ((etaleReduction ℓ E.val n X).obj T) ▷ (etaleReduction ℓ E.val n Y).obj B ≫
      Etale.projectionMapComponent (integersModPowCoeff.{u} ℓ E.val n) f.left
        ((etaleReduction ℓ E.val n X).obj T) ((etaleReduction ℓ E.val n Y).obj B) := by
    transport_exact
      Etale.projectionMapOfCompactification_rightDerivedLowerShriekOfCompactificationIso
        (integersModPowCoeff.{u} ℓ E.val n) (compactificationOverField f)
        (HasCompactification.compactification f.left) ((etaleReduction ℓ E.val n X).obj T)
        ((etaleReduction ℓ E.val n Y).obj B)
  rw [etaleReductionLowerShriekIsoOfCompactification_eq_chosenShriekIso]
  simp only [etaleReductionChosenShriekIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.assoc,
    Etale.unboundedCompactSupportFormalism_shriekIso, comp_whiskerRight]
  erw [← NatTrans.naturality]
  rw [← hx]
  have hc' := hc =≫
    (Etale.rightDerivedLowerShriekOfCompactificationIso (integersModPowCoeff.{u} ℓ E.val n)
      (compactificationOverField f) (HasCompactification.compactification f.left)).hom.app
        ((etaleReduction ℓ E.val n X).obj T ⊗ (etaleReduction ℓ E.val n Y ⋙
          (Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            f.left).leftDerivedFunctor).obj B)
  simp only [Category.assoc] at hc'
  transport_exact hc'

/-- **The reduction modulo `ℓⁿ` of the integral tensor map**: through the canonical comparisons
of `red` with `Rf^!` (`etaleReductionUpperShriekIso`), with the pullback and with the unit, and
the tensor isomorphisms of `red`, the reduction of the tensor map
`θ_f(K) : Rf^! 𝒪_E ⊗ f^* K ⟶ Rf^! K` of bounded constructible `𝒪_E`-complexes is the canonical
tensor map `ω_f ⊗ᴸ Lf^* K' ⟶ Rf^! K'` of étale sheaves of `𝒪_E ⧸ ℓⁿ`-modules. -/
theorem etaleReduction_map_upperShriekTensorMap (f : X ⟶ Y)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (etaleReduction ℓ E.val n X).map (PadicIntegersRingObj.upperShriekTensorMap ℓ E f K) ≫
      (etaleReductionUpperShriekIso ℓ E.val n f).hom.app K =
    (etaleReductionTensorIso ℓ E.val n _ _).hom ≫
      (((etaleReductionUpperShriekIso ℓ E.val n f).hom.app (𝟙_ _) ≫
          (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n) f.left).map
            (etaleReductionUnitIso ℓ E.val n Y).hom) ⊗ₘ
        (etaleReductionUpperStarIso ℓ E.val n f).hom.app K) ≫
      Etale.dualizingComplexTensorMap _ f.left ((etaleReduction ℓ E.val n Y).obj K) := by
  have h : (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f).IsMateSquare
      (Etale.rightDerivedUpperShriekAdjunction _ f.left)
      (etaleReductionLowerShriekIsoOfCompactification ℓ E.val n (compactificationOverField f))
      (etaleReductionUpperShriekIso ℓ E.val n f) := by
    rw [Adjunction.isMateSquare_iff, etaleReductionUpperShriekIso_hom]
  have hτD {A A' B B' : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧} (g₁ : A ⟶ A')
      (g₂ : B ⟶ B') :
      (etaleReduction ℓ E.val n Y).map (g₁ ⊗ₘ g₂) ≫ (etaleReductionTensorIso ℓ E.val n A' B').hom =
        (etaleReductionTensorIso ℓ E.val n A B).hom ≫
          ((etaleReduction ℓ E.val n Y).map g₁ ⊗ₘ (etaleReduction ℓ E.val n Y).map g₂) := by
    rw [MonoidalCategory.tensorHom_def, Functor.map_comp, Category.assoc,
      etaleReductionTensorIso_hom_natural_right,
      etaleReductionTensorIso_hom_natural_left_assoc, MonoidalCategory.tensorHom_def]
  rw [PadicIntegersRingObj.upperShriekTensorMap,
    Etale.dualizingComplexTensorMap_eq_projectionTensorMap]
  have key := Adjunction.map_projectionTensorMap_comp_leftUnitor
    (fun A B ↦ etaleReductionTensorIso ℓ E.val n (Y := X) A B)
    (fun A B ↦ etaleReductionTensorIso ℓ E.val n (Y := Y) A B)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (Etale.rightDerivedUpperShriekAdjunction _ f.left)
    (PadicIntegersRingObj.boundedConstructibleExceptionalProjectionMorphism ℓ E.val f)
    (Etale.projectionMapComponent _ f.left) h hτD (Etale.projectionMapComponent_naturality _ f.left)
    (etaleReduction_map_boundedConstructibleExceptionalProjectionMorphism_component ℓ E n f) K
    _ (etaleReduction_map_leftUnitor_hom ℓ E.val n K)
  transport_exact key


end AlgebraicGeometry.ProEtale.CondensedRing
