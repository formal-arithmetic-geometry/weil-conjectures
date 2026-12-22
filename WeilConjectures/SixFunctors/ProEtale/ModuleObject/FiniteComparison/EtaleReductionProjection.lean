/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.KunnethMap
public import WeilConjectures.PoincareDuality.Abstract
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMate
public import WeilConjectures.SixFunctors.Etale.Derived.LowerStarProjection
public import WeilConjectures.SixFunctors.Etale.Derived.OpenImmersionLowerShriekProjection
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionMates
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarTensor
public import WeilConjectures.Tactic.ExactModProofs

/-!
# The reduction modulo `ℓⁿ` and the projection formulas of `Rp_*` and `j_!`

Write `red_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ D(X_ét, 𝒪_E ⧸ ℓⁿ)` for the reduction modulo `ℓⁿ` read on the small
étale site (`ProEtale.CondensedRing.etaleReduction`). Through its canonical comparisons with the
pullbacks, the pushforwards and the extensions by zero, and its canonical tensor isomorphisms,
`red` carries:

* the projection morphism `Rp_* A ⊗ B ⟶ Rp_*(A ⊗ p^* B)` of bounded constructible
  `𝒪_E`-complexes to the projection map of étale sheaves
  (`ProEtale.CondensedRing.etaleReduction_map_projectionMorphism`);
* the projection comparison `j_!(K ⊗ j^* N) ⟶ j_! K ⊗ N` of an open immersion `j` to the
  projection map of étale sheaves
  (`ProEtale.CondensedRing.etaleReduction_map_projectionComparison`).

Both follow from the monoidality of the pullback comparison
(`ProEtale.CondensedRing.etaleReduction_map_δ_comp_etaleReductionUpperStarIso`), the other
comparisons being its mates (`CategoryTheory.Adjunction.map_homEquiv_δ_comp_counit`,
`CategoryTheory.Adjunction.map_homEquiv_symm_unit_μ`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)

section TensorIso

variable {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom]

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- The tensor isomorphisms of `red` are natural in both variables. -/
lemma etaleReductionTensorIso_hom_natural
    {K K' M M' : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧} (f : K ⟶ K') (g : M ⟶ M') :
    (etaleReduction ℓ E n Y).map (f ⊗ₘ g) ≫ (etaleReductionTensorIso ℓ E n K' M').hom =
      (etaleReductionTensorIso ℓ E n K M).hom ≫
        ((etaleReduction ℓ E n Y).map f ⊗ₘ (etaleReduction ℓ E n Y).map g) := by
  rw [MonoidalCategory.tensorHom_def, Functor.map_comp, Category.assoc,
    etaleReductionTensorIso_hom_natural_right,
    etaleReductionTensorIso_hom_natural_left_assoc, MonoidalCategory.tensorHom_def]

end TensorIso

section LowerStar

variable {Z Y : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (p : Z ⟶ Y)

/-- **The reduction of the projection morphism of `Rp_*`**: through the comparisons of `red` with
the pullbacks (`etaleReductionUpperStarIso`), the pushforwards (`etaleReductionLowerStarMateIso`)
and the tensor products (`etaleReductionTensorIso`), the reduction of the projection morphism
`Rp_* A ⊗ B ⟶ Rp_*(A ⊗ p^* B)` of bounded constructible `𝒪_E`-complexes is the projection map
`Rp_* A' ⊗ B' ⟶ Rp_*(A' ⊗ p^* B')` of étale sheaves of `𝒪_E ⧸ ℓⁿ`-modules. -/
theorem etaleReduction_map_projectionMorphism
    (A : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)
    (B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReduction ℓ E n Y).map
        ((PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E
          p).projectionMorphism A B) ≫
      (etaleReductionLowerStarMateIso ℓ E n p).hom.app _ ≫
      (R(Etale.lowerStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)).map
        ((etaleReductionTensorIso ℓ E n _ _).hom ≫
          (etaleReduction ℓ E n Z).obj A ◁ (etaleReductionUpperStarIso ℓ E n p).hom.app B) =
    (etaleReductionTensorIso ℓ E n _ _).hom ≫
      (etaleReductionLowerStarMateIso ℓ E n p).hom.app A ▷ (etaleReduction ℓ E n Y).obj B ≫
      ((Etale.rightDerivedLowerStarProjectionMap
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left).app _).app _ := by
  have hmate : (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E
      p).IsMateSquare (Etale.derivedUpperStarLowerStarAdjunction
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)
      (etaleReductionUpperStarIso ℓ E n p) (etaleReductionLowerStarMateIso ℓ E n p) :=
    Adjunction.IsMateSquare.of_unit fun K ↦ by
      simpa using etaleReduction_map_unit_comp_etaleReductionLowerStarMateIso ℓ E n p K
  have key := Adjunction.map_homEquiv_δ_comp_counit (etaleReductionTensorIso ℓ E n)
    (etaleReductionTensorIso ℓ E n) _ _ (fun M N ↦ δ _ M N)
    (fun M N ↦ ((Etale.leftDerivedUpperStarTensorComparison
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left).app M).app N) hmate
    (etaleReductionTensorIso_hom_natural ℓ E n)
    (fun φ N ↦ Etale.leftDerivedUpperStarTensorIso_hom_naturality_left p.left φ N)
    (fun M N ↦ by
      exact_mod_proofs etaleReduction_map_δ_comp_etaleReductionUpperStarIso ℓ E n p M N) A B
  exact key

end LowerStar

section UpperStarμ

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The pullback comparison of `red` is compatible with the lax monoidal structures `μ`: the
inverse form of `etaleReduction_map_δ_comp_etaleReductionUpperStarIso`. -/
lemma etaleReduction_map_μ_comp_etaleReductionUpperStarIso (f : X ⟶ Y)
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReduction ℓ E n X).map
        (Functor.LaxMonoidal.μ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E)
          ℓ f) K M) ≫
      (etaleReductionUpperStarIso ℓ E n f).hom.app (K ⊗ M) ≫
      (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)).map
        (etaleReductionTensorIso ℓ E n K M).hom =
    (etaleReductionTensorIso ℓ E n _ _).hom ≫
      ((etaleReductionUpperStarIso ℓ E n f).hom.app K ⊗ₘ
        (etaleReductionUpperStarIso ℓ E n f).hom.app M) ≫
      inv (((Etale.leftDerivedUpperStarTensorComparison
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left).app _).app _) := by
  rw [← cancel_epi ((etaleReduction ℓ E n X).map
    (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) K M)),
    Functor.Monoidal.δ_μ_map_assoc,
    reassoc_of% (etaleReduction_map_δ_comp_etaleReductionUpperStarIso ℓ E n f K M),
    IsIso.hom_inv_id, Category.comp_id]

end UpperStarμ

section OpenImmersion

variable {U X : Over (Spec (.of k))} [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
  [IsSeparated U.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (j : U ⟶ X) [IsOpenImmersion j.left]

/-- **The reduction of the projection comparison of `j_!`**: through the comparisons of `red`
with the pullbacks (`etaleReductionUpperStarIso`), the extensions by zero
(`etaleReductionOpenImmersionLowerShriekIso`) and the tensor products
(`etaleReductionTensorIso`), the reduction of the projection comparison
`j_!(K ⊗ j^* N) ⟶ j_! K ⊗ N` of bounded constructible `𝒪_E`-complexes is the projection map
`j_!(K' ⊗ j^* N') ⟶ j_! K' ⊗ N'` of étale sheaves of `𝒪_E ⧸ ℓⁿ`-modules. -/
theorem etaleReduction_map_projectionComparison
    (K : Dᵇc(U.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)
    (N : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReduction ℓ E n X).map
        ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
          (Profinite.padicIntegersRingObj ℓ E) ℓ j).projectionComparison K N) ≫
      (etaleReductionTensorIso ℓ E n _ _).hom ≫
      (etaleReductionOpenImmersionLowerShriekIso ℓ E n j).hom.app K ▷
        (etaleReduction ℓ E n X).obj N =
    (etaleReductionOpenImmersionLowerShriekIso ℓ E n j).hom.app _ ≫
      (Etale.openImmersionLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          j.left).mapDerivedCategory.map
        ((etaleReductionTensorIso ℓ E n _ _).hom ≫
          (etaleReduction ℓ E n U).obj K ◁ (etaleReductionUpperStarIso ℓ E n j).hom.app N) ≫
      ((Etale.derivedOpenImmersionLowerShriekProjectionMap
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) j.left).app _).app _ := by
  have hmate : (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
      (Profinite.padicIntegersRingObj ℓ E) ℓ j).IsMateSquare
      (Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
        (integersModPowCoeff.{u} ℓ E n)) j.left).mapDerivedCategoryAdjunction
      (etaleReductionOpenImmersionLowerShriekIso ℓ E n j)
      (etaleReductionMapDerivedUpperStarIso ℓ E n j) :=
    (Adjunction.isMateSquare_iff _ _ _ _).2 ((mateEquiv _ _).apply_symm_apply _)
  have key := Adjunction.map_homEquiv_symm_unit_μ (etaleReductionTensorIso ℓ E n)
    (etaleReductionTensorIso ℓ E n) _ _ (fun M N ↦ Functor.LaxMonoidal.μ _ M N)
    (fun M N ↦ _ ◁ (Etale.leftDerivedUpperStarIsoMapDerivedCategory
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) j.left).inv.app N ≫
      ((Etale.mapDerivedCategoryUpperStarDerivedTensorIso
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) j.left).hom.app M).app N) hmate
    (etaleReductionTensorIso_hom_natural ℓ E n)
    (fun φ N ↦ by
      have h := NatTrans.congr_app ((Etale.mapDerivedCategoryUpperStarDerivedTensorIso
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) j.left).hom.naturality φ) N
      rw [NatTrans.comp_app, NatTrans.comp_app] at h
      rw [← whisker_exchange_assoc, Category.assoc]
      exact whisker_eq _ h)
    (fun M N ↦ by
      rw [etaleReductionMapDerivedUpperStarIso_hom_app,
        etaleReductionMapDerivedUpperStarIso_hom_app,
        etaleReductionMapDerivedUpperStarIso_hom_app, Category.assoc, ← NatTrans.naturality,
        reassoc_of% (etaleReduction_map_μ_comp_etaleReductionUpperStarIso ℓ E n j M N),
        Etale.mapDerivedCategoryUpperStarDerivedTensorIso_hom_app_app,
        ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_def_assoc
          ((Etale.leftDerivedUpperStarIsoMapDerivedCategory _ _).hom.app _),
        ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app]
      erw [MonoidalCategory.whiskerLeft_id, Category.id_comp,
        ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id_app,
        MonoidalCategory.id_whiskerRight, Category.id_comp]) K N
  have hproj : (Etale.openImmersionLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
      j.left).mapDerivedCategory.map ((etaleReduction ℓ E n U).obj K ◁
        (Etale.leftDerivedUpperStarIsoMapDerivedCategory
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) j.left).hom.app
          ((etaleReduction ℓ E n X).obj N)) ≫
      ((Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
        (integersModPowCoeff.{u} ℓ E n)) j.left).mapDerivedCategoryAdjunction.homEquiv _ _).symm
        ((Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
          (integersModPowCoeff.{u} ℓ E n)) j.left).mapDerivedCategoryAdjunction.unit.app
            ((etaleReduction ℓ E n U).obj K) ▷ _ ≫
          _ ◁ (Etale.leftDerivedUpperStarIsoMapDerivedCategory
            (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) j.left).inv.app
            ((etaleReduction ℓ E n X).obj N) ≫
          ((Etale.mapDerivedCategoryUpperStarDerivedTensorIso
            (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) j.left).hom.app _).app
            ((etaleReduction ℓ E n X).obj N)) =
      ((Etale.derivedOpenImmersionLowerShriekProjectionMap
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) j.left).app _).app _ := by
    rw [← Adjunction.homEquiv_naturality_left_symm,
      Etale.derivedOpenImmersionLowerShriekProjectionMap,
      Adjunction.projectionMap_app_app, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app]
    erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  refine key.trans ?_
  rw [etaleReductionMapDerivedUpperStarIso_hom_app, MonoidalCategory.whiskerLeft_comp]
  simp only [Functor.map_comp, Category.assoc]
  exact whisker_eq _ (whisker_eq _ (whisker_eq _ hproj))

end OpenImmersion

end AlgebraicGeometry.ProEtale.CondensedRing
