/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Category.ModuleCat.CocontinuousMonoidalBraided
public import WeilConjectures.AlgebraicGeometry.CanonicalFiniteCoefficientTensor
public import WeilConjectures.AlgebraicGeometry.SixFunctors.EvaluationHomSiteComparison
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalStructure
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.FiniteCoefficients.Constant
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethMap
public import WeilConjectures.SixFunctors.ProEtale.Comparison.Flat
public import WeilConjectures.SixFunctors.ProEtale.Comparison.FullyFaithful
public import WeilConjectures.TraceFormula.PointFiberReduction

/-!
# Constant `𝒪_E ⧸ ℓⁿ`-modules on the separably closed point

Let `s = Spec k` with `k` separably closed and `T = 𝒪_E ⧸ ℓⁿ`. This file defines the constant
module objects functor `c : Mod_T ⥤ Mod_{T̲,s}`
(`ProEtale.CondensedRing.pointConstantModule`): the constant étale sheaf, pulled back to the
pro-étale site along `ν` and read as a module object over the condensed ring `T̲`. It is left
adjoint to the sections over the point (`ProEtale.CondensedRing.pointConstantModuleAdjunction`),
with invertible unit, and it is monoidal (`ProEtale.CondensedRing.pointConstantModuleMonoidal`).
Its left derived functor `D(T) ⥤ D(Mod_{T̲,s})` is therefore braided monoidal
(`ProEtale.CondensedRing.leftDerivedPointConstantModuleBraided`): a cocontinuous monoidal functor
out of modules is automatically compatible with the braidings
(`ModuleCat.map_braiding_hom_δ_of_preservesColimits`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] (E : FiniteIntermediateField ℓ) (n : ℕ)

/-- **The constant module objects on the point**: a `𝒪_E ⧸ ℓⁿ`-module `M` gives the constant étale
sheaf `M_s`, pulled back to the pro-étale site along `ν` and read as a module object over the
condensed ring `(𝒪_E ⧸ ℓⁿ)̲`. -/
noncomputable def pointConstantModule :
    ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n) ⥤ PointModIntegersModPow ℓ k E n :=
  constantSheaf (point k).left.smallEtaleTopology
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) ⋙
    ν^*((point k).left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)] ⋙
      (pointModIntegersModPowEquivalence ℓ k E n).inverse

/-- The sections over the point of module objects over `(𝒪_E ⧸ ℓⁿ)̲`, read through `ν_*` on the
étale site: the right adjoint of `pointConstantModule`. -/
noncomputable def pointModuleSections :
    PointModIntegersModPow ℓ k E n ⥤ ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n) :=
  (pointModIntegersModPowEquivalence ℓ k E n).functor ⋙
    ν_*((point k).left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)] ⋙
      (sheafSections (point k).left.smallEtaleTopology
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))).obj (Opposite.op (etalePoint k))

/-- The adjunction `c ⊣ Γ(s, -)` between constant module objects and sections over the point. -/
noncomputable def pointConstantModuleAdjunction :
    pointConstantModule ℓ k E n ⊣ pointModuleSections ℓ k E n :=
  (constantSheafAdj (point k).left.smallEtaleTopology
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) (isTerminalEtalePoint (k := k))).comp
    ((comparisonAdjunction (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
      (point k).left).comp (pointModIntegersModPowEquivalence ℓ k E n).symm.toAdjunction)

instance : (pointConstantModule ℓ k E n).IsLeftAdjoint :=
  (pointConstantModuleAdjunction ℓ k E n).isLeftAdjoint

instance : PreservesFiniteLimits (pointConstantModule ℓ k E n) := by
  unfold pointConstantModule
  infer_instance

instance : (pointConstantModule ℓ k E n).Additive :=
  Functor.additive_of_preserves_binary_products _

instance : PreservesFiniteColimits (pointConstantModule ℓ k E n) := by
  unfold pointConstantModule
  infer_instance

/-- The monoidal structure on the constant module objects: the constant sheaf functor and `ν^*`
are monoidal (`AlgebraicGeometry.ProEtale.siteComparisonMonoidal`), and so is the identification
of module objects with pro-étale sheaves of modules
(`AlgebraicGeometry.ProEtale.canonicalFiniteCoefficientTensor`). -/
@[instance_reducible]
noncomputable def pointConstantModuleMonoidal : (pointConstantModule ℓ k E n).Monoidal :=
  letI : (ν^*((point k).left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)]).Monoidal :=
    siteComparisonMonoidal _ _
  letI : (pointModIntegersModPowEquivalence ℓ k E n).functor.Monoidal :=
    (canonicalFiniteCoefficientTensor _ _).exists.choose
  letI := (pointModIntegersModPowEquivalence ℓ k E n).inverseMonoidal
  inferInstanceAs (Functor.Monoidal (_ ⋙ _ ⋙ _))

attribute [local instance] pointConstantModuleMonoidal

instance : (pointConstantModule ℓ k E n).PreservesFlat := by
  let : (ν^*((point k).left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)]).Monoidal :=
    siteComparisonMonoidal _ _
  let : (pointModIntegersModPowEquivalence ℓ k E n).functor.Monoidal :=
    (canonicalFiniteCoefficientTensor _ _).exists.choose
  let := (pointModIntegersModPowEquivalence ℓ k E n).inverseMonoidal
  have : (pointModIntegersModPowEquivalence ℓ k E n).inverse.PreservesFlat :=
    Functor.preservesFlat_of_isEquivalence _
  unfold pointConstantModule
  infer_instance

/-- The constant module objects are compatible with the braidings: they form a cocontinuous
monoidal functor out of modules. -/
lemma pointConstantModule_map_braiding_hom_δ
    (M N : ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) :
    (pointConstantModule ℓ k E n).map (β_ M N).hom ≫
        Functor.OplaxMonoidal.δ (pointConstantModule ℓ k E n) N M =
      Functor.OplaxMonoidal.δ (pointConstantModule ℓ k E n) M N ≫
        (β_ ((pointConstantModule ℓ k E n).obj M) ((pointConstantModule ℓ k E n).obj N)).hom :=
  ModuleCat.map_braiding_hom_δ_of_preservesColimits _ M N

attribute [local instance] DerivedCategory.braidedCategory'

/-- **The derived constant module objects are braided monoidal**: `Lc : D(T) ⥤ D(Mod_{T̲,s})`, for
the Koszul braidings. -/
@[instance_reducible]
noncomputable def leftDerivedPointConstantModuleBraided :
    (pointConstantModule ℓ k E n).leftDerivedFunctor.Braided :=
  (pointConstantModule ℓ k E n).leftDerivedFunctorBraided
    (pointConstantModule_map_braiding_hom_δ ℓ k E n)

section SepClosed

variable [IsSepClosed k]

/-- The unit `M ⟶ Γ(s, c M)` of the adjunction between constant module objects and sections is
an isomorphism: the constant sheaf functor on the separably closed point is an equivalence, `ν^*`
is fully faithful and module objects are equivalent to sheaves of modules. -/
instance isIso_pointConstantModuleAdjunction_unit :
    IsIso (pointConstantModuleAdjunction ℓ k E n).unit := by
  have : IsIso (constantSheafAdj (point k).left.smallEtaleTopology
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
        (isTerminalEtalePoint (k := k))).unit :=
    inferInstanceAs (IsIso (Etale.constantSheafEquivalenceOfIsSepClosed
      (integersModPowCoeff.{u} ℓ E.1 n) (k := k)).unitIso.hom)
  have := isIso_comparisonAdjunction_unit
    (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) (point k).left
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  simp only [pointConstantModuleAdjunction, Adjunction.comp_unit_app]
  infer_instance

/-- The constant module objects on the separably closed point are fully faithful. -/
noncomputable def pointConstantModuleFullyFaithful :
    (pointConstantModule ℓ k E n).FullyFaithful :=
  (pointConstantModuleAdjunction ℓ k E n).fullyFaithfulLOfIsIsoUnit

/-- The sections over the point, read on the étale site, are the sections over the point of the
corresponding pro-étale sheaf of modules. -/
noncomputable def pointModuleSectionsIso :
    pointModuleSections ℓ k E n ≅
      (pointModIntegersModPowEquivalence ℓ k E n).functor ⋙
        Sheaf.Γ (Scheme.ProEt.topology (point k).left)
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (Sheaf.ΓNatIsoSheafSections _ _ (isTerminalEtalePoint (k := k))).symm ≪≫
    comparisonLowerStarCompGlobalSectionsIso _ _)

instance : PreservesFiniteLimits (pointModuleSections ℓ k E n) := by
  have := (pointConstantModuleAdjunction ℓ k E n).isRightAdjoint
  infer_instance

instance : PreservesFiniteColimits (pointModuleSections ℓ k E n) :=
  preservesFiniteColimits_of_natIso (pointModuleSectionsIso ℓ k E n).symm

instance : (pointModuleSections ℓ k E n).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The counit of `c ⊣ Γ(s, -)` is an isomorphism on finitely presented module objects. -/
lemma isIso_pointConstantModuleAdjunction_counit_app {M : PointModIntegersModPow ℓ k E n}
    (hM : Mod.IsFinitelyPresented _ M) :
    IsIso ((pointConstantModuleAdjunction ℓ k E n).counit.app M) := by
  obtain ⟨p, q, g, ⟨e⟩⟩ := hM
  have h₁ (X : ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) :
      IsIso ((pointConstantModuleAdjunction ℓ k E n).counit.app
        ((pointConstantModule ℓ k E n).obj X)) := by
    have h := (pointConstantModuleAdjunction ℓ k E n).left_triangle_components X
    have : IsIso ((pointConstantModule ℓ k E n).map
        ((pointConstantModuleAdjunction ℓ k E n).unit.app X) ≫
          (pointConstantModuleAdjunction ℓ k E n).counit.app
            ((pointConstantModule ℓ k E n).obj X)) := by
      rw [h]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_left ((pointConstantModule ℓ k E n).map
        ((pointConstantModuleAdjunction ℓ k E n).unit.app X)) _
  have := h₁ (𝟙_ _)
  have h₀ : IsIso ((pointConstantModuleAdjunction ℓ k E n).counit.app (𝟙_ _)) :=
    NatTrans.isIso_app_of_iso _ (Functor.Monoidal.εIso (pointConstantModule ℓ k E n))
  have : IsIso ((pointConstantModuleAdjunction ℓ k E n).counit.app
      (Mod.regular (condensedRingObj (Profinite.integersModPowRingObj ℓ E.1 n) (point k).left))) :=
    h₀
  have := NatTrans.isIso_app_cokernel_biproduct_fin
    (pointConstantModuleAdjunction ℓ k E n).counit _ g
  exact NatTrans.isIso_app_of_iso _ e

/-- The derived constant module objects on the separably closed point are faithful: followed by
the derived sections they are the identity, the unit of `c ⊣ Γ(s, -)` being invertible. -/
instance faithful_leftDerivedPointConstantModule :
    (pointConstantModule ℓ k E n).leftDerivedFunctor.Faithful :=
  have : (pointConstantModule ℓ k E n).mapDerivedCategory.Faithful :=
    Functor.Faithful.of_comp_iso (G := (pointModuleSections ℓ k E n).mapDerivedCategory)
      (Functor.mapDerivedCategoryCompIso _ _ ≪≫
        Functor.mapDerivedCategoryNatIso
          (asIso (pointConstantModuleAdjunction ℓ k E n).unit).symm ≪≫
        Functor.mapDerivedCategoryIdIso _)
  Functor.Faithful.of_iso
    (pointConstantModule ℓ k E n).leftDerivedFunctorIsoMapDerivedCategory.symm

end SepClosed

end AlgebraicGeometry.ProEtale.CondensedRing
