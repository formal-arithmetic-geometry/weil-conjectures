/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionTensorMap
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdier
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekCanonicalMapsCoherence
public import WeilConjectures.SixFunctors.Etale.Derived.WeilOperations
import WeilConjectures.Tactic.TransportExact

/-!
# The transpose of the exceptional Künneth isomorphism

For `a : X ⟶ Spec k`, `b : Y ⟶ Spec k` and `M ∈ D(X_ét, Λ)`, the inverse of the exceptional
Künneth isomorphism `α : Rp_X^! M ≅ M ⊠ ω_Y`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekPullbackFstIso`) is the transpose along
`Rp_X_! ⊣ Rp_X^!` of
```
Rp_X_!(Lp_X^* M ⊗ᴸ Lp_Y^* ω_Y) ≅ Rp_X_!(Lp_Y^* ω_Y ⊗ᴸ Lp_X^* M) ≅ Rp_X_! Lp_Y^* ω_Y ⊗ᴸ M
  ≅ La^* Rb_! ω_Y ⊗ᴸ M ⟶ La^* Λ ⊗ᴸ M ≅ M,
```
the symmetry, the inverse projection formula of `p_X`, the inverse compact-support base change
isomorphism, the counit of `Rb_! ⊣ Rb^!` and the unitors.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {k : Type u} [Field k]
  [HasInvertibleExponent Λ (Spec (.of k))]

omit [Finite Λ] in
/-- The transpose of a morphism followed by the tensor map of an adjunction. -/
private lemma map_comp_projectionTensorMap_comp_counit {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {F : D ⥤ C} {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (π : ∀ (M : C) (N : D), L.obj M ⊗ N ⟶ L.obj (M ⊗ F.obj N)) [∀ M N, IsIso (π M N)]
    {A₁ A₂ A₃ A₄ : C} {M N P₁ P₂ P₃ : D} (y₁ : A₁ ⟶ A₂) (y₂ : A₂ ⟶ A₃) (y₃ : A₃ ⟶ A₄)
    (y₄ : A₄ ⟶ R.obj M ⊗ F.obj N) (u₁ : M ⊗ N ⟶ P₁) (u₂ : P₁ ⟶ P₂) (u₃ : P₂ ⟶ P₃) :
    L.map (y₁ ≫ y₂ ≫ (y₃ ≫ y₄ ≫ adj.projectionTensorMap π M N) ≫ R.map (u₁ ≫ u₂ ≫ u₃)) ≫
        adj.counit.app _ =
      L.map (y₁ ≫ y₂ ≫ y₃ ≫ y₄) ≫ inv (π _ _) ≫ adj.counit.app M ▷ N ≫ u₁ ≫ u₂ ≫ u₃ := by
  have h := adj.counit_naturality (u₁ ≫ u₂ ≫ u₃)
  simp only [Functor.map_comp, Category.assoc] at h ⊢
  rw [h, Adjunction.map_projectionTensorMap_comp_counit_assoc]

omit [HasInvertibleExponent Λ (Spec (.of k))] in
/-- The inverse of the one-sided exceptional Künneth isomorphism, written out. -/
lemma rightDerivedUpperShriekDerivedTensorIso_inv {T S W P Q : Scheme.{u}}
    (b : S ⟶ Spec (.of k)) (c : W ⟶ Spec (.of k)) [LocallyOfFiniteType b] [QuasiCompact b]
    [LocallyOfFiniteType c] [QuasiCompact c] {q : P ⟶ S} {r : P ⟶ W} (sqP : IsPullback q r b c)
    (g : T ⟶ S) [HasCompactification g] [QuasiCompact g] {q' : Q ⟶ T} {h : Q ⟶ P}
    (sq : IsPullback q' h g q) [HasCompactification h] [QuasiCompact h]
    (N : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (M : _root_.DerivedCategory (Sheaf W.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    [HasInvertibleExponent Λ (Spec (.of k))] :
    (rightDerivedUpperShriekDerivedTensorIso Λ b c sqP g sq N M).inv =
      ((derivedTensor _ Q).obj _).map ((leftDerivedUpperStarComp _ h r).hom.app M) ≫
        ((derivedTensor _ Q).map ((rightDerivedUpperShriekBaseChangeMap Λ sq).app N)).app _ ≫
        lowerShriekRightAdjointTensorMapOfDerivedTensor
          (rightDerivedUpperShriekAdjunction Λ h) _ _ := by
  unfold rightDerivedUpperShriekDerivedTensorIso
  simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom, Functor.mapIso_inv, Iso.app_inv]
  refine (Category.assoc _ _ _).trans ?_
  congr 1

omit [HasInvertibleExponent Λ (Spec (.of k))] in
/-- The inverse of the exceptional Künneth isomorphism `α`, written out. -/
lemma rightDerivedUpperShriekPullbackFstIso_inv [HasInvertibleExponent Λ (Spec (.of k))]
    {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k))
    (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    [HasCompactification b] [QuasiCompact b] [HasCompactification (pullback.fst a b)]
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv =
      (((derivedTensorBraiding _ (pullback a b)).app _).app _).inv ≫
        ((derivedTensor _ (pullback a b)).obj _).map (eqToHom (by rw [Category.comp_id])) ≫
        (rightDerivedUpperShriekDerivedTensorIso Λ (𝟙 (Spec (.of k))) a
          (IsPullback.id_vert a) b (IsPullback.of_hasPullback a b).flip (𝟙_ _) M).inv ≫
        (R(pullback.fst a b)^![Λ]).map
          (((derivedTensor _ X).map (leftDerivedUpperStarUnitIso _ a).hom).app _ ≫
            (derivedTensorLeftUnitor _ _ _).hom ≫ (leftDerivedUpperStarId _ X).hom.app M) := by
  unfold rightDerivedUpperShriekPullbackFstIso
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Functor.mapIso_hom, Iso.trans_hom,
    Iso.app_hom, Category.assoc]
  congr 1


variable {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
  [LocallyOfFiniteType a] [QuasiCompact a] [HasCompactification b] [QuasiCompact b]
  [HasCompactification (pullback.fst a b)]
  (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The transpose of the inverse exceptional Künneth isomorphism along `Rp_X_! ⊣ Rp_X^!`, before
the base change map is transposed. -/
theorem map_rightDerivedUpperShriekPullbackFstIso_inv_comp_counit :
    (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).map
        (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv ≫
      (rightDerivedUpperShriekAdjunction Λ (pullback.fst a b)).counit.app M =
    (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).map
        ((((derivedTensorBraiding _ (pullback a b)).app _).app _).inv ≫
          ((derivedTensor _ (pullback a b)).obj _).map (eqToHom (by rw [Category.comp_id])) ≫
          ((derivedTensor _ (pullback a b)).obj _).map
            ((leftDerivedUpperStarComp _ (pullback.fst a b) (𝟙 X)).hom.app M) ≫
          ((derivedTensor _ (pullback a b)).map
            ((rightDerivedUpperShriekBaseChangeMap Λ (IsPullback.of_hasPullback a b).flip).app
              (𝟙_ _))).app _) ≫
      inv (((projectionMap (ModuleCat.{u + 1} Λ) (pullback.fst a b)).app _).app _) ≫
      (rightDerivedUpperShriekAdjunction Λ (pullback.fst a b)).counit.app _ ▷ _ ≫
      ((derivedTensor _ X).map (leftDerivedUpperStarUnitIso _ a).hom).app _ ≫
      (derivedTensorLeftUnitor _ _ _).hom ≫ (leftDerivedUpperStarId _ X).hom.app M := by
  rw [rightDerivedUpperShriekPullbackFstIso_inv, rightDerivedUpperShriekDerivedTensorIso_inv]
  exact map_comp_projectionTensorMap_comp_counit _
    (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) (pullback.fst a b)).app M).app N) _ _ _ _ _ _ _


omit [Finite Λ] in
/-- Moving a whiskered morphism across the inverse of a natural projection map, and replacing it
by its transpose. -/
private lemma map_comp_inv_comp_counit_whiskerRight {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {F : D ⥤ C} {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (π : ∀ (M : C) (N : D), L.obj M ⊗ N ⟶ L.obj (M ⊗ F.obj N)) [∀ M N, IsIso (π M N)]
    {A₁ A₂ A₃ A : C} {M P : D} (N : D) (y₁ : A₁ ⟶ A₂) (y₂ : A₂ ⟶ A₃) (y₃ : A₃ ⟶ A ⊗ F.obj N)
    (φ : A ⟶ R.obj M) (ψ : L.obj A ⟶ M) (u : M ⊗ N ⟶ P)
    (hπ : L.map φ ▷ N ≫ π (R.obj M) N = π A N ≫ L.map (φ ▷ F.obj N))
    (hφ : L.map φ ≫ adj.counit.app M = ψ) :
    L.map (y₁ ≫ y₂ ≫ y₃ ≫ φ ▷ F.obj N) ≫ inv (π (R.obj M) N) ≫ adj.counit.app M ▷ N ≫ u =
      L.map (y₁ ≫ y₂ ≫ y₃) ≫ inv (π A N) ≫ ψ ▷ N ≫ u := by
  have h' : L.map (φ ▷ F.obj N) ≫ inv (π (R.obj M) N) = inv (π A N) ≫ L.map φ ▷ N := by
    rw [IsIso.eq_inv_comp, ← reassoc_of% hπ, IsIso.hom_inv_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h', ← comp_whiskerRight_assoc, hφ]

/-- **The transpose of the inverse exceptional Künneth isomorphism** along `Rp_X_! ⊣ Rp_X^!`:
`Rp_X_!(Lp_X^* M ⊗ᴸ Lp_Y^* ω_Y) ≅ Rp_X_!(Lp_Y^* ω_Y ⊗ᴸ Lp_X^* M) ≅ Rp_X_! Lp_Y^* ω_Y ⊗ᴸ M
≅ La^* Rb_! ω_Y ⊗ᴸ M ⟶ La^* Λ ⊗ᴸ M ≅ M`, through the symmetry, the inverse of the projection map
of `p_X`, the inverse compact-support base change isomorphism, the counit of `Rb_! ⊣ Rb^!` and the
unitors. -/
theorem map_rightDerivedUpperShriekPullbackFstIso_inv_comp_counit_eq :
    (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).map
        (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv ≫
      (rightDerivedUpperShriekAdjunction Λ (pullback.fst a b)).counit.app M =
    (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).map
        ((((derivedTensorBraiding _ (pullback a b)).app _).app _).inv ≫
          ((derivedTensor _ (pullback a b)).obj _).map (eqToHom (by rw [Category.comp_id])) ≫
          ((derivedTensor _ (pullback a b)).obj _).map
            ((leftDerivedUpperStarComp _ (pullback.fst a b) (𝟙 X)).hom.app M)) ≫
      inv (((projectionMap (ModuleCat.{u + 1} Λ) (pullback.fst a b)).app _).app _) ≫
      ((rightDerivedLowerShriekBaseChangeNatIso Λ (IsPullback.of_hasPullback a b).flip).inv.app
          _ ≫
        (L((a)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedUpperShriekAdjunction Λ b).counit.app (𝟙_ _))) ▷ _ ≫
      ((derivedTensor _ X).map (leftDerivedUpperStarUnitIso _ a).hom).app _ ≫
      (derivedTensorLeftUnitor _ _ _).hom ≫ (leftDerivedUpperStarId _ X).hom.app M := by
  rw [map_rightDerivedUpperShriekPullbackFstIso_inv_comp_counit]
  transport_exact map_comp_inv_comp_counit_whiskerRight
    (rightDerivedUpperShriekAdjunction Λ (pullback.fst a b))
    (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) (pullback.fst a b)).app M).app N)
    ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M)
    (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a b)).app
      ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).app
        ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)).inv
    (((derivedTensor _ (pullback a b)).obj
      ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).map
        (eqToHom (by rw [Category.comp_id])))
    (((derivedTensor _ (pullback a b)).obj
      ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).map
        ((leftDerivedUpperStarComp _ (pullback.fst a b) (𝟙 X)).hom.app M))
    ((rightDerivedUpperShriekBaseChangeMap Λ (IsPullback.of_hasPullback a b).flip).app (𝟙_ _))
    ((rightDerivedLowerShriekBaseChangeNatIso Λ (IsPullback.of_hasPullback a b).flip).inv.app
        _ ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ b).counit.app (𝟙_ _)))
    (((derivedTensor _ X).map (leftDerivedUpperStarUnitIso _ a).hom).app _ ≫
      (derivedTensorLeftUnitor _ _ _).hom ≫ (leftDerivedUpperStarId _ X).hom.app M)
    (projectionMap_app_app_naturality_left (pullback.fst a b)
      ((rightDerivedUpperShriekBaseChangeMap Λ (IsPullback.of_hasPullback a b).flip).app (𝟙_ _))
      ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M))
    (map_rightDerivedUpperShriekBaseChangeMap_app_counit (IsPullback.of_hasPullback a b).flip
      (𝟙_ _))

end AlgebraicGeometry.Etale
