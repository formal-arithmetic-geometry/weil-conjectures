/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionUpperStarTensor
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReadingUpperStarTensor
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarReading

/-!
# The pullback comparison of the reduction modulo `ℓⁿ` and the tensor products

The canonical pullback comparison of the reduction modulo `ℓⁿ` read on the étale site,
`(f^* K)_{𝒪_E ⧸ ℓⁿ} ≅ f^* (K_{𝒪_E ⧸ ℓⁿ})` (`ProEtale.CondensedRing.etaleReductionUpperStarIso`),
is compatible with the comparisons `δ` of the pullbacks, through the canonical tensor
isomorphisms of the reduction (`ProEtale.CondensedRing.etaleReductionTensorIso`)
(`ProEtale.CondensedRing.etaleReduction_map_δ_comp_etaleReductionUpperStarIso`).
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
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom] in
/-- Naturality of the pullback comparison `Lf^* ρ_Y A ⟶ ρ_X Lf^* A` of the étale reading. -/
@[reassoc]
lemma ambientEtaleReadingUpperStarMap_naturality (f : X ⟶ Y)
    {A A' : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) Y.left))} (g : A ⟶ A') :
    (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)).map
        ((ambientEtaleReading ℓ E n Y).map g) ≫ ambientEtaleReadingUpperStarMap ℓ E n f A' =
      ambientEtaleReadingUpperStarMap ℓ E n f A ≫ (ambientEtaleReading ℓ E n X).map
        ((L((f.left)^*⟦Profinite.integersModPowRingObj ℓ E n⟧)).map g) := by
  rw [ambientEtaleReadingUpperStarMap, ambientEtaleReadingUpperStarMap]
  erw [(rightDerivedComparisonBaseChange _ _).naturality_assoc]
  rw [Category.assoc]
  dsimp only [ambientEtaleReading, Functor.comp_map]
  rw [← Functor.map_comp, ← Functor.map_comp]
  erw [(leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f.left
    (PadicAlgCl.integersModPow ℓ E n)).inv.naturality g]
  rfl

/-- The pullback comparison `finiteEtaleReadingUpperStarIso` of the étale reading, followed by
the pullback comparison `ambientEtaleReadingUpperStarMap` of the ambient étale reading, is the
image under `ρ_X` of the compatibility of the inclusion with the pullbacks. -/
@[reassoc]
lemma finiteEtaleReadingUpperStarIso_hom_app_comp_ambientEtaleReadingUpperStarMap (f : X ⟶ Y)
    (M : Dᵇc(Y.left)⟦Profinite.integersModPowRingObj ℓ E n⟧) :
    (finiteEtaleReadingUpperStarIso ℓ E n f).hom.app M ≫
        ambientEtaleReadingUpperStarMap ℓ E n f ((boundedConstructible _).ι.obj M) =
      (ambientEtaleReading ℓ E n X).map ((boundedConstructibleUpperStarCompatibility
        (Profinite.integersModPowRingObj ℓ E n) ℓ f).hom.app M) := by
  rw [← cancel_epi ((finiteEtaleReadingUpperStarIso ℓ E n f).inv.app M),
    Iso.inv_hom_id_app_assoc, finiteEtaleReadingUpperStarIso_inv_app]
  dsimp only [ambientEtaleReading, Functor.comp_map]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The pullback comparison of the étale reading is invertible on bounded constructible
complexes. -/
instance isIso_ambientEtaleReadingUpperStarMap_ι (f : X ⟶ Y)
    (M : Dᵇc(Y.left)⟦Profinite.integersModPowRingObj ℓ E n⟧) :
    IsIso (ambientEtaleReadingUpperStarMap ℓ E n f ((boundedConstructible _).ι.obj M)) := by
  have : IsIso ((finiteEtaleReadingUpperStarIso ℓ E n f).hom.app M ≫
      ambientEtaleReadingUpperStarMap ℓ E n f ((boundedConstructible _).ι.obj M)) := by
    rw [finiteEtaleReadingUpperStarIso_hom_app_comp_ambientEtaleReadingUpperStarMap]
    infer_instance
  exact IsIso.of_isIso_comp_left ((finiteEtaleReadingUpperStarIso ℓ E n f).hom.app M) _

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- Naturality of `ambientEtaleReadingTensorMap` in both variables. -/
@[reassoc]
lemma ambientEtaleReadingTensorMap_naturality
    {A A' B B' : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X.left))}
    (g : A ⟶ A') (h : B ⟶ B') :
    ((ambientEtaleReading ℓ E n X).map g ⊗ₘ (ambientEtaleReading ℓ E n X).map h) ≫
        ambientEtaleReadingTensorMap ℓ E n X A' B' =
      ambientEtaleReadingTensorMap ℓ E n X A B ≫ (ambientEtaleReading ℓ E n X).map (g ⊗ₘ h) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ambientEtaleReadingTensorMap_natural_right,
    ambientEtaleReadingTensorMap_natural_left_assoc, ← Functor.map_comp,
    ← MonoidalCategory.tensorHom_def]

/-- **The pullback comparison of the reduction modulo `ℓⁿ` is monoidal**: the canonical
isomorphism `(f^* K)_{𝒪_E ⧸ ℓⁿ} ≅ f^* (K_{𝒪_E ⧸ ℓⁿ})` intertwines the comparison
`f^*(K ⊗ M) ≅ f^* K ⊗ f^* M` of bounded constructible `𝒪_E`-complexes with the one of the
derived pullback of étale sheaves of `𝒪_E ⧸ ℓⁿ`-modules, through the tensor isomorphisms
`etaleReductionTensorIso`. -/
theorem etaleReduction_map_δ_comp_etaleReductionUpperStarIso (f : X ⟶ Y)
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReduction ℓ E n X).map
        (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) K M) ≫
      (etaleReductionTensorIso ℓ E n _ _).hom ≫
      ((etaleReductionUpperStarIso ℓ E n f).hom.app K ⊗ₘ
        (etaleReductionUpperStarIso ℓ E n f).hom.app M) =
    (etaleReductionUpperStarIso ℓ E n f).hom.app (K ⊗ M) ≫
      (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)).map
        (etaleReductionTensorIso ℓ E n K M).hom ≫
      ((Etale.leftDerivedUpperStarTensorComparison
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left).app _).app _ := by
  have : IsIso (ambientEtaleReadingTensorMap ℓ E n X
      ((L((f.left)^*⟦Profinite.integersModPowRingObj ℓ E n⟧)).obj ((boundedConstructible _).ι.obj
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K)))
      ((L((f.left)^*⟦Profinite.integersModPowRingObj ℓ E n⟧)).obj ((boundedConstructible _).ι.obj
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj M)))) := by
    rw [← isIso_comp_left_iff ((ambientEtaleReading ℓ E n X).map
        ((boundedConstructible _).ι.map
          ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n f).hom.app K) ≫
        (boundedConstructibleUpperStarCompatibility (Profinite.integersModPowRingObj ℓ E n) ℓ
          f).hom.app _) ⊗ₘ (ambientEtaleReading ℓ E n X).map ((boundedConstructible _).ι.map
          ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n f).hom.app M) ≫
        (boundedConstructibleUpperStarCompatibility (Profinite.integersModPowRingObj ℓ E n) ℓ
          f).hom.app _))]
    erw [ambientEtaleReadingTensorMap_naturality]
    exact IsIso.comp_isIso' (isIso_ambientEtaleReadingTensorMap_reduction ℓ E n _ _)
      inferInstance
  have hb : ((Etale.leftDerivedUpperStarTensorComparison
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left).app
          ((etaleReduction ℓ E n Y).obj K)).app ((etaleReduction ℓ E n Y).obj M) ≫
      (ambientEtaleReadingUpperStarMap ℓ E n f ((boundedConstructible _).ι.obj
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K)) ⊗ₘ
        ambientEtaleReadingUpperStarMap ℓ E n f ((boundedConstructible _).ι.obj
          ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj M))) ≫
      ambientEtaleReadingTensorMap ℓ E n X _ _ =
      (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)).map
        (ambientEtaleReadingTensorMap ℓ E n Y _ _) ≫
      ambientEtaleReadingUpperStarMap ℓ E n f _ ≫
      (ambientEtaleReading ℓ E n X).map
        (((leftDerivedUpperStarTensor (Profinite.integersModPowRingObj ℓ E n) f.left).app _).app
          _) :=
    (ambientEtaleReadingTensorMap_upperStar ℓ E n f _ _).symm
  have hfin {A B : Dᵇc(X.left)⟦Profinite.integersModPowRingObj ℓ E n⟧} (g : A ⟶ B) :
      (finiteEtaleReading ℓ E n X).map g =
        (ambientEtaleReading ℓ E n X).map ((boundedConstructible _).ι.map g) := rfl
  have hred : (etaleReduction ℓ E n X).map
      (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) K M) =
      (ambientEtaleReading ℓ E n X).map ((boundedConstructible _).ι.map
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).map
          (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) K M))) :=
    rfl
  rw [← cancel_mono ((ambientEtaleReadingUpperStarMap ℓ E n f ((boundedConstructible _).ι.obj
      ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K)) ⊗ₘ
    ambientEtaleReadingUpperStarMap ℓ E n f ((boundedConstructible _).ι.obj
      ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj M))) ≫
    ambientEtaleReadingTensorMap ℓ E n X _ _)]
  simp only [Category.assoc]
  rw [hb, etaleReductionTensorIso_hom, etaleReductionTensorIso_hom, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc _ (inv _), IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp,
    ambientEtaleReadingUpperStarMap_naturality_assoc, etaleReductionUpperStarIso_hom_app,
    etaleReductionUpperStarIso_hom_app, etaleReductionUpperStarIso_hom_app, Category.assoc,
    finiteEtaleReadingUpperStarIso_hom_app_comp_ambientEtaleReadingUpperStarMap_assoc,
    tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc,
    finiteEtaleReadingUpperStarIso_hom_app_comp_ambientEtaleReadingUpperStarMap,
    finiteEtaleReadingUpperStarIso_hom_app_comp_ambientEtaleReadingUpperStarMap,
    hfin, hfin, hfin, ← Functor.map_comp, ← Functor.map_comp]
  erw [ambientEtaleReadingTensorMap_naturality]
  erw [IsIso.inv_hom_id_assoc]
  rw [hred]
  simp only [← Functor.map_comp]
  exact congrArg _ (boundedConstructibleIntegersModPowReductionTensorIso_upperStar ℓ E n f K M)

end AlgebraicGeometry.ProEtale.CondensedRing
