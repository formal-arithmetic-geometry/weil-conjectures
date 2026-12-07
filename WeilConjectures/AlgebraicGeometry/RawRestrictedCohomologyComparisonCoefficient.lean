/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RawRestrictedCohomologyComparisonIsIso

/-!
# Naturality of the raw restricted comparison in the coefficient sheaf

For `h : Y ⟶ S`, an étale `S`-scheme `U` and a sheaf `F` on `Y_ét`, the evaluation comparison
`rawRestrictedCohomologyComparison h p F U` identifies the raw derived `Hom` presentation of
`Hᵖ(U ×_S Y, F)` with the cohomology of the restriction of `F` to `U ×_S Y`. It is natural in
`F`.

## Main definitions

- `AlgebraicGeometry.Etale.abelianHigherDirectImageRawPresheafMap`: the map of raw cohomology
  presheaves induced by a map of coefficient sheaves.
- `AlgebraicGeometry.Etale.rawRestrictedCohomologyComparisonIso`: the evaluation comparison, as
  an isomorphism.

## Main statements

- `AlgebraicGeometry.Etale.rawRestrictedCohomologyComparison_naturality_coefficient`: the
  evaluation comparison is natural in the coefficient sheaf.

## References

* Stacks Project, Tag 03Q8
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace AlgebraicGeometry.Etale

namespace RawRestrictedComparison.Evaluation

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives D]
  [HasKInjectiveResolutions D]
  (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (R : D ⥤ AddCommGrpCat.{u + 1}) [R.Additive] [PreservesFiniteLimits R]

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives D]
  [HasKInjectiveResolutions D] [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [R.Additive] [PreservesFiniteLimits R] in
/-- Evaluation at `x` sends a composite `f ≫ g` to the image under `T.map g` of the value at
`f`. -/
lemma evaluate_comp_apply {E : Type*} [Category.{u + 1} E] [Preadditive E]
    (T : E ⥤ AddCommGrpCat.{u + 1}) [T.Additive] {A B B' : E} (x : T.obj A) (f : A ⟶ B)
    (g : B ⟶ B') : evaluate T x (f ≫ g) = T.map g (evaluate T x f) := by
  simp [evaluate]

omit [EnoughInjectives D] [PreservesFiniteLimits R] in
/-- The comparison `singleIso` is natural in the sheaf. -/
lemma singleIso_hom_naturality {F G : C} (φ : F ⟶ G) :
    (functor L R).map ((DerivedCategory.Plus.singleFunctor C 0).map φ) ≫
        (singleIso L R G).hom =
      (singleIso L R F).hom ≫ R.rightDerivedFunctor.map
        (DerivedCategory.Q.map ((CochainComplex.singleFunctor D 0).map (L.map φ))) := by
  simp only [singleIso, Functor.mapIso_hom, Iso.trans_hom, Iso.app_hom, Functor.comp_map,
    ← Functor.map_comp, Category.assoc]
  congr 1
  have h₁ : DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.singleFunctor C 0).map φ) ≫
      (DerivedCategory.Plus.singleFunctorιIso C 0).hom.app G =
      (DerivedCategory.Plus.singleFunctorιIso C 0).hom.app F ≫
        (DerivedCategory.singleFunctor C 0).map φ :=
    (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality φ
  have h₂ : L.mapDerivedCategory.map ((DerivedCategory.singleFunctor C 0).map φ) ≫
      (L.mapDerivedCategorySingleFunctor 0).hom.app G =
      (L.mapDerivedCategorySingleFunctor 0).hom.app F ≫
        (DerivedCategory.singleFunctor D 0).map (L.map φ) :=
    (L.mapDerivedCategorySingleFunctor 0).hom.naturality φ
  have h₃ : (DerivedCategory.singleFunctor D 0).map (L.map φ) ≫
      (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (L.obj G) =
      (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (L.obj F) ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor D 0).map (L.map φ)) :=
    (DerivedCategory.singleFunctorIsoCompQ D 0).hom.naturality (L.map φ)
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, reassoc_of% h₂, h₃]

omit [EnoughInjectives D] [PreservesFiniteLimits R] in
/-- The comparison `shiftIso` is natural in the sheaf. -/
lemma shiftIso_hom_naturality (p : ℕ) {F G : C} (φ : F ⟶ G) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} 0).map
        ((functor L R).map (((DerivedCategory.Plus.singleFunctor C 0).map φ)⟦(p : ℤ)⟧')) ≫
        (shiftIso L R p G).hom =
      (shiftIso L R p F).hom ≫ (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} (p : ℤ)).map
        (R.rightDerivedFunctor.map
          (DerivedCategory.Q.map ((CochainComplex.singleFunctor D 0).map (L.map φ)))) := by
  let H₀ := DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} 0
  let H := DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} (p : ℤ)
  let s := (DerivedCategory.Plus.singleFunctor C 0).map φ
  have h₁ := (functor L R).commShiftIso_hom_naturality s (p : ℤ)
  have h₂ : H₀.map (((functor L R).map s)⟦(p : ℤ)⟧') ≫
      (H₀.shiftIso (p : ℤ) 0 (p : ℤ) (by simp)).hom.app _ =
      (H₀.shiftIso (p : ℤ) 0 (p : ℤ) (by simp)).hom.app _ ≫ H.map ((functor L R).map s) :=
    (H₀.shiftIso (p : ℤ) 0 (p : ℤ) (by simp)).hom.naturality ((functor L R).map s)
  change H₀.map ((functor L R).map (s⟦(p : ℤ)⟧')) ≫
      H₀.map (((functor L R).commShiftIso (p : ℤ)).hom.app _) ≫
      (H₀.shiftIso (p : ℤ) 0 (p : ℤ) (by simp)).hom.app _ ≫ H.map (singleIso L R G).hom =
    (H₀.map (((functor L R).commShiftIso (p : ℤ)).hom.app _) ≫
      (H₀.shiftIso (p : ℤ) 0 (p : ℤ) (by simp)).hom.app _ ≫ H.map (singleIso L R F).hom) ≫
      H.map (R.rightDerivedFunctor.map
        (DerivedCategory.Q.map ((CochainComplex.singleFunctor D 0).map (L.map φ))))
  rw [← H₀.map_comp_assoc, h₁, H₀.map_comp_assoc]
  erw [reassoc_of% h₂]
  have h₃ := congrArg H.map (singleIso_hom_naturality L R φ)
  rw [H.map_comp, H.map_comp] at h₃
  exact congrArg (fun t ↦ H₀.map (((functor L R).commShiftIso (p : ℤ)).hom.app _) ≫
    (H₀.shiftIso (p : ℤ) 0 (p : ℤ) (by simp)).hom.app ((functor L R).obj _) ≫ t) h₃

end RawRestrictedComparison.Evaluation

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation comparison `rawRestrictedCohomologyComparison` is natural in the coefficient
sheaf. -/
theorem rawRestrictedCohomologyComparison_naturality_coefficient {S Y : Scheme.{u}}
    (h : Y ⟶ S) (p : ℕ) {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ G)
    (U : S.Etale) (t : (abelianHigherDirectImageRawPresheaf h p F).obj (op U)) :
    (cohomology AddCommGrpCat.{u + 1} (pullback U.hom h) (p : ℤ)).map
        (DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map
          ((upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom h)).map φ)))
        (rawRestrictedCohomologyComparison h p F U t) =
      rawRestrictedCohomologyComparison h p G U
        (t ≫ ((DerivedCategory.Plus.singleFunctor _ 0).map φ)⟦(p : ℤ)⟧') := by
  dsimp only [rawRestrictedCohomologyComparison]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  erw [RawRestrictedComparison.Evaluation.evaluate_comp_apply]
  exact (ConcreteCategory.congr_hom (RawRestrictedComparison.Evaluation.shiftIso_hom_naturality
    (upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom h))
    (Sheaf.Γ (pullback U.hom h).smallEtaleTopology AddCommGrpCat.{u + 1}) p φ) _).symm

/-- The map of raw cohomology presheaves `U ↦ Hᵠ(U ×_S Y, -)` induced by a map of coefficient
sheaves on `Y_ét`. -/
noncomputable def abelianHigherDirectImageRawPresheafMap {S Y : Scheme.{u}} (h : Y ⟶ S)
    (p : ℕ) {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ G) :
    abelianHigherDirectImageRawPresheaf h p F ⟶ abelianHigherDirectImageRawPresheaf h p G :=
  Functor.whiskerLeft _
    (preadditiveYoneda.map (((DerivedCategory.Plus.singleFunctor _ 0).map φ)⟦(p : ℤ)⟧'))

/-- The evaluation comparison `rawRestrictedCohomologyComparison` intertwines the maps induced
by a map of coefficient sheaves. -/
theorem abelianHigherDirectImageRawPresheafMap_app_comp_rawRestrictedCohomologyComparison
    {S Y : Scheme.{u}} (h : Y ⟶ S) (p : ℕ)
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ G) (U : S.Etale) :
    (abelianHigherDirectImageRawPresheafMap h p φ).app (op U) ≫
        rawRestrictedCohomologyComparison h p G U =
      rawRestrictedCohomologyComparison h p F U ≫
        (cohomology AddCommGrpCat.{u + 1} (pullback U.hom h) (p : ℤ)).map
          (DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map
            ((upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom h)).map φ))) := by
  ext t
  exact (rawRestrictedCohomologyComparison_naturality_coefficient h p φ U t).symm

/-- The evaluation comparison `rawRestrictedCohomologyComparison`, as an isomorphism. -/
noncomputable def rawRestrictedCohomologyComparisonIso {S Y : Scheme.{u}} (h : Y ⟶ S)
    (p : ℕ) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) (U : S.Etale) :
    (abelianHigherDirectImageRawPresheaf h p F).obj (op U) ≅
      rawAffineRestrictedCohomology h p F U :=
  haveI := isIso_rawRestrictedCohomologyComparison h p F U
  asIso (rawRestrictedCohomologyComparison h p F U)

end AlgebraicGeometry.Etale
