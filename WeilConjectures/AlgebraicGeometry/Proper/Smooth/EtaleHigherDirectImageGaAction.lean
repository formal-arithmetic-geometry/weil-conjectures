/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RawRestrictedCohomologyComparisonIsIso
public import WeilConjectures.AlgebraicGeometry.Sites.GaFrobenius

/-!
# Functions on the base act on the raw cohomology presheaf of `𝔾ₐ`

TODO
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

end AlgebraicGeometry.Etale

namespace AlgebraicGeometry.Etale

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

section Action

open Scheme

variable {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Etale)

instance etale_pullback_snd : Etale (pullback.snd U.hom f) := by
  have := U.prop
  infer_instance

instance : IsIso (upperStarGaSheafToGaSheaf (pullback.snd U.hom f)) :=
  isIso_upperStarGaSheafToGaSheaf _

/-- Multiplication by a function `a ∈ Γ(U, 𝒪)` on the restriction of `𝔾ₐ` to the étale
`X`-scheme `U ×_S X`: under `snd^* 𝔾ₐ ≅ 𝔾ₐ` it is multiplication by `fst^* a`. -/
noncomputable def gaRestrictedMul (a : Γ(U.left, ⊤)) :
    (upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).obj X.gaSheaf ⟶
      (upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).obj X.gaSheaf :=
  upperStarGaSheafToGaSheaf (pullback.snd U.hom f) ≫ gaMul ((pullback.fst U.hom f).appTop a) ≫
    inv (upperStarGaSheafToGaSheaf (pullback.snd U.hom f))

/-- The Frobenius of `𝔾ₐ`, restricted to `U ×_S X`, is semilinear for `gaRestrictedMul`. -/
lemma gaRestrictedMul_comp_upperStar_map_gaFrobenius (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) (a : Γ(U.left, ⊤)) :
    gaRestrictedMul f U a ≫
        (upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).map (X.gaFrobenius p hp) =
      (upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).map (X.gaFrobenius p hp) ≫
        gaRestrictedMul f U (a ^ p) := by
  have hF : (upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).map (X.gaFrobenius p hp) =
      upperStarGaSheafToGaSheaf (pullback.snd U.hom f) ≫
        (pullback U.hom f).gaFrobenius p ((pullback.snd U.hom f).natCast_eq_zero_of_base hp) ≫
        inv (upperStarGaSheafToGaSheaf (pullback.snd U.hom f)) := by
    rw [← upperStar_map_gaFrobenius_comp_upperStarGaSheafToGaSheaf_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  simp only [hF, gaRestrictedMul, Category.assoc, IsIso.inv_hom_id_assoc,
    reassoc_of% gaMul_comp_gaFrobenius, map_pow]

variable (q : ℕ)

/-- The evaluation comparison `rawRestrictedCohomologyComparison`, as an isomorphism. -/
noncomputable def rawRestrictedCohomologyComparisonIso (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (abelianHigherDirectImageRawPresheaf f q F).obj (op U) ≅
      rawAffineRestrictedCohomology f q F U :=
  haveI := isIso_rawRestrictedCohomologyComparison f q F U
  asIso (rawRestrictedCohomologyComparison f q F U)

/-- **Functions on the base act on the raw cohomology of `𝔾ₐ`.** For an étale `S`-scheme `U`, a
function `a ∈ Γ(U, 𝒪)` acts on `Hᵠ(U ×_S X, 𝔾ₐ)`, presented as raw derived `Hom`, by the map
induced on cohomology by multiplication by `a` on `𝔾ₐ` over `U ×_S X`. -/
noncomputable def higherDirectImageGaSMul (a : Γ(U.left, ⊤)) :
    (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U) ⟶
      (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U) :=
  (rawRestrictedCohomologyComparisonIso f U q X.gaSheaf).hom ≫
    (cohomology AddCommGrpCat.{u + 1} (pullback U.hom f) (q : ℤ)).map
      (DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map (gaRestrictedMul f U a))) ≫
    (rawRestrictedCohomologyComparisonIso f U q X.gaSheaf).inv

/-- The map induced by the Frobenius of `𝔾ₐ` on the raw cohomology presheaf is semilinear for
the action `higherDirectImageGaSMul` of functions on the base: `F (a x) = aᵖ F x`. -/
lemma higherDirectImageGaSMul_comp_frobenius (p : ℕ) [Fact p.Prime] (hp : (p : Γ(X, ⊤)) = 0)
    (a : Γ(U.left, ⊤)) :
    higherDirectImageGaSMul f U q a ≫
        (abelianHigherDirectImageRawPresheafMap f q (X.gaFrobenius p hp)).app (op U) =
      (abelianHigherDirectImageRawPresheafMap f q (X.gaFrobenius p hp)).app (op U) ≫
        higherDirectImageGaSMul f U q (a ^ p) := by
  let e := rawRestrictedCohomologyComparisonIso f U q X.gaSheaf
  let ρ := (abelianHigherDirectImageRawPresheafMap f q (X.gaFrobenius p hp)).app (op U)
  let Φ : rawAffineRestrictedCohomology f q X.gaSheaf U ⟶ rawAffineRestrictedCohomology f q X.gaSheaf U :=
    (cohomology AddCommGrpCat.{u + 1} (pullback U.hom f) (q : ℤ)).map
    (DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map
      ((upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).map (X.gaFrobenius p hp))))
  let M (b : Γ(U.left, ⊤)) :
      rawAffineRestrictedCohomology f q X.gaSheaf U ⟶ rawAffineRestrictedCohomology f q X.gaSheaf U :=
    (cohomology AddCommGrpCat.{u + 1} (pullback U.hom f) (q : ℤ)).map
    (DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map (gaRestrictedMul f U b)))
  have hR : ρ ≫ e.hom = e.hom ≫ Φ :=
    abelianHigherDirectImageRawPresheafMap_app_comp_rawRestrictedCohomologyComparison f q _ U
  have hR' : e.inv ≫ ρ = Φ ≫ e.inv := by
    simp only [Iso.inv_comp_eq, ← reassoc_of% hR, Iso.hom_inv_id, Category.comp_id]
  have hM : M a ≫ Φ = Φ ≫ M (a ^ p) := by
    have h := congrArg (CochainComplex.singleFunctor _ 0 ⋙ DerivedCategory.Q ⋙
      cohomology AddCommGrpCat.{u + 1} (pullback U.hom f) (q : ℤ)).map
      (gaRestrictedMul_comp_upperStar_map_gaFrobenius f U p hp a)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  change (e.hom ≫ M a ≫ e.inv) ≫ ρ = ρ ≫ e.hom ≫ M (a ^ p) ≫ e.inv
  simp only [Category.assoc, hR', reassoc_of% hM, reassoc_of% hR]

end Action

end AlgebraicGeometry.Etale
