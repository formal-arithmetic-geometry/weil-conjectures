/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.AlgebraicGeometry.Scheme
public import WeilConjectures.Compactification.Defs
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriek
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekIndependenceUnbounded
public import WeilConjectures.SixFunctors.Etale.LowerShriek.EtaleMap
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.FiniteEtale
public import WeilConjectures.AlgebraicGeometry.QuasiFiniteMorphism
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Category.ModuleCat.Basic

public import WeilConjectures.AlgebraicGeometry.ProperSupportSheafComposition
public import WeilConjectures.AlgebraicGeometry.EtaleSheaves
public import WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.Defs
public import WeilConjectures.AlgebraicGeometry.ReducedInducedClosedSubscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import WeilConjectures.SixFunctors.Etale.LowerShriek.Comparison
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import WeilConjectures.AlgebraicGeometry.ProperSupportSectionCalculus
public import WeilConjectures.AlgebraicGeometry.EtaleSectionProperSupport
public import WeilConjectures.AlgebraicGeometry.ClosedSubsetProperOverBase
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Stalk
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import WeilConjectures.AlgebraicGeometry.EtaleModuleSectionClosedSupport
public import WeilConjectures.Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import WeilConjectures.EtaleCohomology.EtaleSectionZeroOpen
public import WeilConjectures.AlgebraicGeometry.EtaleSectionsEqualOpenEtaleCriterion
public import WeilConjectures.AlgebraicGeometry.ProperSupportSectionLocality
public import WeilConjectures.AlgebraicGeometry.ClosedProperSupportLocality
public import Mathlib.AlgebraicGeometry.Pullbacks
public import WeilConjectures.AlgebraicGeometry.ClosedSubsetProperOverBaseProperties
public import WeilConjectures.AlgebraicGeometry.Morphisms.FpqcDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import WeilConjectures.AlgebraicGeometry.ProperMorphismFpqcDescent
public import WeilConjectures.Mathlib.AlgebraicGeometry.Sites.Fpqc
public import WeilConjectures.AlgebraicGeometry.FieldExtensionDescent
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import WeilConjectures.AlgebraicGeometry.ClosedSubsetProperOverBaseUnionPreimage
public import WeilConjectures.AlgebraicGeometry.ProperSupportCompositeRange
public import WeilConjectures.AlgebraicGeometry.ProperSupportSectionImage
public import WeilConjectures.AlgebraicGeometry.OpenExtensionProperSupportRange
public import WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.FiniteComparison
public import WeilConjectures.AlgebraicGeometry.ProperSupportExchangeRange
public import WeilConjectures.SixFunctors.BaseChange.Square
public import WeilConjectures.SecSmoothPurity.ProperSupportFibreRestrictionCompatibility
public import WeilConjectures.SecSmoothPurity.ProperSupportPullbackSectionMap
public import WeilConjectures.AlgebraicGeometry.ProperSupportGeometricStalk
public import WeilConjectures.AlgebraicGeometry.GeometricFibreExchangeGerms
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.GlobalSections
public import WeilConjectures.AlgebraicGeometry.InverseImageStalkGerm
public import WeilConjectures.Compactification.NagataCompactification
public import WeilConjectures.SixFunctors.OpenClosed.Complex
public import WeilConjectures.AlgebraicGeometry.ProperGeometricPointExchange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import WeilConjectures.AlgebraicGeometry.ProperStrictLocalFibreSections
public import WeilConjectures.Mathlib.RingTheory.Henselian
public import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.DegreeZero
public import WeilConjectures.AlgebraicGeometry.EtaleSectionsBaseFieldExtension
public import WeilConjectures.AlgebraicGeometry.EtaleModuleSetPullbackComparison
public import WeilConjectures.AlgebraicGeometry.QcqsGeometricExchangeFactorization
public import WeilConjectures.AlgebraicGeometry.StrictHenselizationStructuralMap
public import WeilConjectures.AlgebraicGeometry.StrictHenselizationExtension
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import WeilConjectures.AlgebraicGeometry.StrictHenselizationFunctoriality
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsSepClosed
public import WeilConjectures.AlgebraicGeometry.StrictHenselizationLocalStructure
public import WeilConjectures.AlgebraicGeometry.Sites.StrictHenselizationLocal
public import WeilConjectures.AlgebraicGeometry.StrictHenselizationPointedMap
public import WeilConjectures.AlgebraicGeometry.StrictHenselizationPointEvaluationPointed
public import WeilConjectures.AlgebraicGeometry.StrictHenselizationPointEvaluation
public import WeilConjectures.AlgebraicGeometry.StrictHenselizationPointEvaluationProperties
public import WeilConjectures.AlgebraicGeometry.StrictHenselizationPointEvaluationImage
public import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import WeilConjectures.AlgebraicGeometry.StrictHenselizationPointEvaluationComparison
public import WeilConjectures.AlgebraicGeometry.EtaleResidueTriples
public import WeilConjectures.AlgebraicGeometry.EtaleLocalRingTriples
public import WeilConjectures.RingTheory.StrictHenselizationTriples
public import WeilConjectures.AlgebraicGeometry.EtalePointedMapRigidity
public import WeilConjectures.AlgebraicGeometry.StrictHenselizationMapExists
public import WeilConjectures.AlgebraicGeometry.QcqsStrictLocalModuleComparison
public import WeilConjectures.AlgebraicGeometry.GeometricFibreExchangeRepresentative
public import WeilConjectures.AlgebraicGeometry.EtaleUnitSectionRestriction
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Coherence
public import WeilConjectures.AlgebraicGeometry.SetsPushforwardStalkStrictHenselization
public import WeilConjectures.AlgebraicGeometry.SmallStrictLocalSectionMaps
public import WeilConjectures.AlgebraicGeometry.Geometric.GeometricPointPullbackStalk
public import WeilConjectures.AlgebraicGeometry.Geometric.GeometricPointCanonicalGerm
public import WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.BaseChangeSquare
public import Mathlib.Algebra.Homology.Additive
public import WeilConjectures.AlgebraicGeometry.ProperSupportGeometricStalkCore
public import WeilConjectures.Compactification.BaseChange
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import WeilConjectures.SixFunctors.OpenClosed.Exact
public import WeilConjectures.SixFunctors.BaseChange.Pasting
public import WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedEtaleCompactSupportComparisonsSupplement
public import WeilConjectures.Compactification.RefinementCategory

import WeilConjectures.AlgebraicGeometry.Exact.ExactCompactificationUnitComposition
import WeilConjectures.AlgebraicGeometry.Exact.ExactCompactificationUnitIdentity
import WeilConjectures.AlgebraicGeometry.Etale.Support.EtaleSupportNestedSummands
import WeilConjectures.AlgebraicGeometry.Exact.ExactCompactificationUnitRefinement
import WeilConjectures.AlgebraicGeometry.EtaleCompactSupportGraphSheafNormalization
import WeilConjectures.AlgebraicGeometry.Etale.Compact.EtaleCompactSupportNormalizationDataSupplement
import WeilConjectures.SixFunctors.BaseChange.Etale
import WeilConjectures.ConstructibleSheaf.EtaleMorphismDescent
import WeilConjectures.AlgebraicGeometry.Etale.EtaleFiniteCompactificationSheafIso
import WeilConjectures.AlgebraicGeometry.QuasiFiniteMorphismComparison
import WeilConjectures.AlgebraicGeometry.Morphisms.QuasiFiniteFactorization
import WeilConjectures.SixFunctors.Finite.Exact

/-!
# Quasi-finite compact support is exact

## References

* Stacks Project, More on Étale Cohomology, Tag 0GKM, with Tags 0F4Y, 0F50, 0F7J and 0F5F
* Stacks Project, More on Étale Cohomology, Tags 0GKM, 0F4Y, 0F50, 0F7J and 0F5F
-/

@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
namespace AlgebraicGeometry.Etale

/-- The proper-support functors, inclusions and composition isomorphisms provided by
`properSupportSheafComposition`, with the properties used below. -/
private structure PSData (A : Type (u + 1)) [CommRing A] where
  L : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f],
    Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A) ⥤
      Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)
  ι : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f],
    L f ⟶ lowerStar (ModuleCat.{u + 1} A) f
  hp : ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [IsProper f]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)), IsIso ((ι f).app F)
  ho : ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [IsOpenImmersion f],
    ∃ o : openImmersionLowerShriek (ModuleCat.{u + 1} A) f ≅ L f,
      o.hom ≫ ι f = openImmersionLowerShriekToLowerStar (ModuleCat.{u + 1} A) f
  σ : ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsSeparated f] [LocallyOfFiniteType f] [IsSeparated g] [LocallyOfFiniteType g],
    L f ⋙ L g ≅ L (f ≫ g)
  hσ : ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsSeparated f] [LocallyOfFiniteType f] [IsSeparated g] [LocallyOfFiniteType g]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)),
    (σ X Y Z f g).hom.app F ≫ (ι (f ≫ g)).app F =
      (ι g).app ((L f).obj F) ≫
        (lowerStar (ModuleCat.{u + 1} A) g).map ((ι f).app F) ≫
        (lowerStarComp (ModuleCat.{u + 1} A) f g).hom.app F

/-- For a proper morphism the proper-support inclusion is an isomorphism. -/
private theorem ps_isIso {A : Type (u + 1)} [CommRing A] (P : PSData A) {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f] : IsIso (P.ι f) := by
  have : ∀ F, IsIso ((P.ι f).app F) := P.hp X Y f
  exact NatIso.isIso_of_isIso_app (P.ι f)

/-- Every compactification computes the proper-support functor. -/
private theorem ps_fac {A : Type (u + 1)} [CommRing A] (P : PSData A) {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsSeparated f] [LocallyOfFiniteType f] (c : Compactification f) :
    ∃ α : openImmersionLowerShriek (ModuleCat.{u + 1} A) c.i ⋙
        lowerStar (ModuleCat.{u + 1} A) c.g ≅ P.L f,
      α.hom ≫ P.ι f = compactificationSheafToDirectImage A c := by
  rcases c with ⟨Z, p, j, rfl, hpp, hj⟩
  have := hpp
  have := hj
  obtain ⟨oj, hoj⟩ := P.ho X Z j
  have := ps_isIso P p
  let α := Functor.isoWhiskerRight oj (lowerStar (ModuleCat.{u + 1} A) p) ≪≫
    Functor.isoWhiskerLeft (P.L j) (asIso (P.ι p)).symm ≪≫ P.σ X Z Y j p
  refine ⟨α, ?_⟩
  apply NatTrans.ext
  funext F
  dsimp only [α, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    NatTrans.comp_app]
  rw [Category.assoc, Category.assoc, P.hσ]
  have hcancel : (asIso (P.ι p)).inv.app ((P.L j).obj F) ≫
      (P.ι p).app ((P.L j).obj F) = 𝟙 _ := (asIso (P.ι p)).inv_hom_id_app _
  rw [reassoc_of% hcancel]
  rw [← Functor.map_comp_assoc]
  change (lowerStar (ModuleCat.{u + 1} A) p).map
    ((oj.hom ≫ P.ι j).app F) ≫ _ = _
  rw [hoj]
  rfl

/-- The proper-support functor of a locally quasi-finite morphism is exact. -/
private theorem ps_exact {A : Type (u + 1)} [CommRing A] (P : PSData A) {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f]
    [LocallyQuasiFinite f] :
    (P.L f).Additive ∧ PreservesFiniteLimits (P.L f) ∧
      PreservesFiniteColimits (P.L f) := by
  obtain ⟨Z, j, p, hj, hjq, hpf, hcomm⟩ :=
    f.exists_isOpenImmersion_isFinite_of_locallyQuasiFinite
  have := hj
  have := hpf
  let c : Compactification f := ⟨Z, p, j, hcomm.symm, inferInstance, hj⟩
  obtain ⟨α, _⟩ := ps_fac P f c
  have : (P.L f).Additive := Functor.additive_of_iso α
  exact ⟨this, preservesFiniteLimits_of_natIso α, preservesFiniteColimits_of_natIso α⟩

/-- Additivity of the quasi-finite proper-support functor. -/
private instance ps_additive {A : Type (u + 1)} [CommRing A] (P : PSData A) {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] [LocallyQuasiFinite f] : (P.L f).Additive :=
  (ps_exact P f).1

/-- Left exactness of the quasi-finite proper-support functor. -/
private instance ps_limits {A : Type (u + 1)} [CommRing A] (P : PSData A) {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] [LocallyQuasiFinite f] : PreservesFiniteLimits (P.L f) :=
  (ps_exact P f).2.1

/-- Right exactness of the quasi-finite proper-support functor. -/
private instance ps_colimits {A : Type (u + 1)} [CommRing A] (P : PSData A) {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] [LocallyQuasiFinite f] : PreservesFiniteColimits (P.L f) :=
  (ps_exact P f).2.2

/-- The chosen comparison of a compactification with the proper-support functor. -/
private noncomputable def psa {A : Type (u + 1)} [CommRing A] (P : PSData A)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]
    (c : Compactification f) :=
  (Classical.choose (ps_fac P f c)).symm

/-- The chosen comparison is compatible with the inclusions into the direct image. -/
private theorem psa_spec {A : Type (u + 1)} [CommRing A] (P : PSData A)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]
    (c : Compactification f) :
    (psa P f c).hom ≫ compactificationSheafToDirectImage A c = P.ι f := by
  rw [← Classical.choose_spec (ps_fac P f c)]
  exact (psa P f c).hom_inv_id_assoc _

/-- The exact compactification unit of the proper-support functor. -/
private noncomputable def psδ {A : Type (u + 1)} [CommRing A] [Finite A] (P : PSData A)
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [IsSeparated f]
    [LocallyOfFiniteType f]
    [QuasiCompact f] [LocallyQuasiFinite f] (c : Compactification f) :=
  exactCompactificationUnit A c (P.L f) (psa P f c)

/-- The exact compactification units are compatible with refinements. -/
private theorem psδ_refinement {A : Type (u + 1)} [CommRing A] [Finite A] (P : PSData A)
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [IsSeparated f]
    [LocallyOfFiniteType f]
    [QuasiCompact f] [LocallyQuasiFinite f] (c d : Compactification f) :
    psδ P f c ≫ (rightDerivedLowerShriekOfCompactificationIso A c d).hom = psδ P f d :=
  @exactCompactificationUnit_refinement A _ _ X Y _ _ f _ _ _
    (P.L f) _ _ _ c d (psa P f c) (psa P f d)
    ((psa_spec P f c).trans (psa_spec P f d).symm)

/-- The exact compactification units are isomorphisms. -/
private theorem psδ_isIso {A : Type (u + 1)} [CommRing A] [Finite A] (P : PSData A)
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [IsSeparated f]
    [LocallyOfFiniteType f]
    [QuasiCompact f] [LocallyQuasiFinite f] (c : Compactification f) :
    IsIso (psδ P f c) := by
  obtain ⟨Z, j, p, hj, hjq, hpf, hcomm⟩ :=
    f.exists_isOpenImmersion_isFinite_of_locallyQuasiFinite
  have := hj
  have := hpf
  let d : Compactification f := ⟨Z, p, j, hcomm.symm, inferInstance, hj⟩
  have hd : IsIso (psδ P f d) :=
    @isIso_exactCompactificationUnit_of_isFinite A _ X Y f d (P.L f)
      _ _ _ (psa P f d) hpf
  rw [← psδ_refinement P f d c]
  infer_instance

/-- The comparison of the derived compactification functor with the derived proper-support
functor. -/
private noncomputable def psC {A : Type (u + 1)} [CommRing A] [Finite A] (P : PSData A)
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [IsSeparated f]
    [LocallyOfFiniteType f]
    [QuasiCompact f] [LocallyQuasiFinite f] (c : Compactification f) :=
  letI := psδ_isIso P f c
  (asIso (psδ P f c)).symm

/-- The comparison `psC` is inverse to the exact compactification unit. -/
private theorem psC_inv {A : Type (u + 1)} [CommRing A] [Finite A] (P : PSData A) {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] [LocallyQuasiFinite f] (c : Compactification f) :
    (psC P f c).inv = exactCompactificationUnit A c (P.L f) (psa P f c) :=
  rfl

/-- The comparisons `psC` are compatible with changes of compactification. -/
private theorem psC_comp {A : Type (u + 1)} [CommRing A] [Finite A] (P : PSData A)
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [IsSeparated f]
    [LocallyOfFiniteType f]
    [QuasiCompact f] [LocallyQuasiFinite f] (c d : Compactification f) :
    (rightDerivedLowerShriekOfCompactificationIso A c d).hom ≫
      (psC P f d).hom = (psC P f c).hom := by
  have := psδ_isIso P f c
  have := psδ_isIso P f d
  change _ ≫ inv (psδ P f d) = inv (psδ P f c)
  apply (cancel_epi (psδ P f c)).1
  rw [← Category.assoc, psδ_refinement, IsIso.hom_inv_id, IsIso.hom_inv_id]

/-- Equal compactifications of `h` and of an identity give equal comparisons. -/
private theorem psC_heq {A : Type (u + 1)} [CommRing A] [Finite A] (P : PSData A) {V T : Scheme.{u}}
    [IsNoetherian V] [IsNoetherian T] (h : V ⟶ T) [IsSeparated h] [LocallyOfFiniteType h]
    [QuasiCompact h] [LocallyQuasiFinite h] (c : Compactification h)
    (d : Compactification (𝟙 V))
    (hcd : (⟨T, h, c⟩ : Σ Y : Scheme.{u}, Σ f : V ⟶ Y, Compactification f) = ⟨V, 𝟙 V, d⟩) :
    HEq (psC P h c) (psC P (𝟙 V) d) := by
  have ht := congrArg Sigma.fst hcd
  dsimp only at ht
  subst T
  have hf : h = 𝟙 V := (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hcd).2)).1
  subst h
  have hc : c = d := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hcd).2)).2
  subst c
  rfl

/-- For a separated quasi-compact étale map, the proper-support functor is extension by zero. -/
private theorem ps_etale {A : Type (u + 1)} [CommRing A] [Finite A] (P : PSData A)
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [Etale f] [IsSeparated f]
    [QuasiCompact f] :
    ∃ o : etaleLowerShriek (ModuleCat.{u + 1} A) f inferInstance ≅ P.L f,
      ∀ M, o.hom.app M ≫ (P.ι f).app M =
        etaleLowerShriekToLowerStar (ModuleCat.{u + 1} A) f M := by
  obtain ⟨Z, j, p, hj, hjq, hpf, hcomm⟩ :=
    f.exists_isOpenImmersion_isFinite_of_locallyQuasiFinite
  have := hj
  have := hpf
  let c : Compactification f := ⟨Z, p, j, hcomm.symm, inferInstance, hj⟩
  have := isIso_etaleCompactificationGraphMap_of_isFinite A f c
  obtain ⟨α, hα⟩ := ps_fac P f c
  refine ⟨asIso (etaleCompactificationGraphMap A f c) ≪≫ α, ?_⟩
  intro M
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  change (etaleCompactificationGraphMap A f c).app M ≫
    (α.hom.app M ≫ (P.ι f).app M) = _
  rw [← NatTrans.comp_app, hα]
  exact compactSupportGraphSheafComparison_normalization A f c M

/-- The chosen identification of extension by zero with the proper-support functor. -/
private noncomputable def pso {A : Type (u + 1)} [CommRing A] [Finite A] (P : PSData A)
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [Etale f] [IsSeparated f]
    [QuasiCompact f] :=
  Classical.choose (ps_etale P f)

/-- The chosen identification `pso` is normalized by the inclusions into the direct image. -/
private theorem pso_spec {A : Type (u + 1)} [CommRing A] [Finite A] (P : PSData A)
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] (f : X ⟶ Y) [Etale f] [IsSeparated f]
    [QuasiCompact f]
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)) :
    (pso P f).hom.app M ≫ (P.ι f).app M =
      etaleLowerShriekToLowerStar (ModuleCat.{u + 1} A) f M :=
  Classical.choose_spec (ps_etale P f) M

/-- Proper-support direct image for a separated quasi-finite finite-type map is exact and
agrees on all unbounded complexes with every compactification construction. The comparison
family is compatible with canonical compactification changes, composition, étale sum extension,
and identity normalization. Identity comparisons agree with the three comparison families
whenever their compactifications (with target scheme and morphism) coincide.
-/
theorem quasifiniteCompactSupportExact
    (A : Type (u + 1)) [CommRing A] [Finite A]
    {V T B : Scheme.{u}}
    [IsNoetherian V] [IsNoetherian T] [IsNoetherian B]
    (h : V ⟶ T) (e : T ⟶ B)
    [IsSeparated h] [LocallyOfFiniteType h] [QuasiCompact h]
    [IsSeparated e] [LocallyOfFiniteType e] [QuasiCompact e]
    (hhq : h.IsQuasiFinite) (ehq : e.IsQuasiFinite) :
    ∃ (L : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f]
        [LocallyOfFiniteType f],
        Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A) ⥤
          Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)),
      ∃ (ι : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f]
        [LocallyOfFiniteType f],
        L f ⟶ lowerStar (ModuleCat.{u + 1} A) f),
      ∃ (o : ∀ {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
          (f : X ⟶ Y) [Etale f] [IsSeparated f] [QuasiCompact f],
          etaleLowerShriek (ModuleCat.{u + 1} A) f inferInstance ≅ L f),
      ∃ (hA : (L h).Additive),
      ∃ (hL : PreservesFiniteLimits (L h)),
      ∃ (hC : PreservesFiniteColimits (L h)),
      ∃ (eA : (L e).Additive),
      ∃ (eL : PreservesFiniteLimits (L e)),
      ∃ (eC : PreservesFiniteColimits (L e)),
      ∃ (heA : (L (h ≫ e)).Additive),
      ∃ (heL : PreservesFiniteLimits (L (h ≫ e))),
      ∃ (heC : PreservesFiniteColimits (L (h ≫ e))),
      ∃ (c_h : ∀ c : Compactification h,
        rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} A) c ≅
          @Functor.mapDerivedCategory _ _ _ _ _ _ _ _ (L h) hA hL hC),
      ∃ (c_e : ∀ c : Compactification e,
        rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} A) c ≅
          @Functor.mapDerivedCategory _ _ _ _ _ _ _ _ (L e) eA eL eC),
      ∃ (c_he : ∀ c : Compactification (h ≫ e),
        rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} A) c ≅
          @Functor.mapDerivedCategory _ _ _ _ _ _ _ _ (L (h ≫ e)) heA heL heC),
      ∃ (idA : ∀ (X : Scheme.{u}) [IsNoetherian X], (L (𝟙 X)).Additive),
      ∃ (idL : ∀ (X : Scheme.{u}) [IsNoetherian X],
        PreservesFiniteLimits (L (𝟙 X))),
      ∃ (idC : ∀ (X : Scheme.{u}) [IsNoetherian X],
        PreservesFiniteColimits (L (𝟙 X))),
      ∃ (c_id : ∀ (X : Scheme.{u}) [IsNoetherian X] (c : Compactification (𝟙 X)),
        rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} A) c ≅
        @Functor.mapDerivedCategory _ _ _ _ _ _ _ _ (L (𝟙 X)) (idA X) (idL X) (idC X)),
      (∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [IsSeparated f]
        [LocallyOfFiniteType f]
        (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A))
        (V : Y.Etale),
        Function.Injective (((ι f).app F).hom.app (Opposite.op V)) ∧
        (∀ s : F.obj.obj (Opposite.op
            ((MorphismProperty.Over.pullback @Etale ⊤ f).obj V)),
          (∃ t, (((ι f).app F).hom.app (Opposite.op V)) t = s) ↔
          ∃ T₀ : TopologicalSpace.Closeds
              ((MorphismProperty.Over.pullback @Etale ⊤ f).obj V).left,
            (∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
              (v₀ : Spec (.of Ω) ⟶
                ((MorphismProperty.Over.pullback @Etale ⊤ f).obj V).left),
              v₀ default ∈ T₀ ↔
                (Scheme.pointSmallEtale
                  (v₀ ≫ ((MorphismProperty.Over.pullback @Etale ⊤ f).obj V).hom)).toPresheafFiber
                    ((MorphismProperty.Over.pullback @Etale ⊤ f).obj V)
                    (Over.homMk v₀) F.obj s ≠ 0) ∧
            IsProper ((Scheme.IdealSheafData.vanishingIdeal T₀).subschemeι ≫
              pullback.fst V.hom f))) ∧
      (∀ c d : Compactification h,
        (rightDerivedLowerShriekOfCompactificationIso A c d).hom ≫
            (c_h d).hom = (c_h c).hom) ∧
      (∀ c d : Compactification e,
        (rightDerivedLowerShriekOfCompactificationIso A c d).hom ≫
            (c_e d).hom = (c_e c).hom) ∧
      (∀ c d : Compactification (h ≫ e),
        (rightDerivedLowerShriekOfCompactificationIso A c d).hom ≫
            (c_he d).hom = (c_he c).hom) ∧
      (∀ (X : Scheme.{u}) [IsNoetherian X] (c d : Compactification (𝟙 X)),
        (rightDerivedLowerShriekOfCompactificationIso A c d).hom ≫
            (c_id X d).hom = (c_id X c).hom) ∧
      (∀ (c : Compactification h) (d : Compactification (𝟙 V)),
        (⟨T, h, c⟩ : Σ Y : Scheme.{u}, Σ f : V ⟶ Y, Compactification f) =
          ⟨V, 𝟙 V, d⟩ → HEq (c_h c) (c_id V d)) ∧
      (∀ (c : Compactification e) (d : Compactification (𝟙 T)),
        (⟨B, e, c⟩ : Σ Y : Scheme.{u}, Σ f : T ⟶ Y, Compactification f) =
          ⟨T, 𝟙 T, d⟩ → HEq (c_e c) (c_id T d)) ∧
      (∀ (c : Compactification (h ≫ e)) (d : Compactification (𝟙 V)),
        (⟨B, h ≫ e, c⟩ : Σ Y : Scheme.{u}, Σ f : V ⟶ Y, Compactification f) =
          ⟨V, 𝟙 V, d⟩ → HEq (c_he c) (c_id V d)) ∧
      (∃ σ : L h ⋙ L e ≅ L (h ≫ e),
        (∀ F : Sheaf V.smallEtaleTopology (ModuleCat.{u + 1} A),
          σ.hom.app F ≫ (ι (h ≫ e)).app F =
            (ι e).app ((L h).obj F) ≫
              (lowerStar (ModuleCat.{u + 1} A) e).map ((ι h).app F) ≫
              (lowerStarComp (ModuleCat.{u + 1} A) h e).hom.app F) ∧
        ((unboundedEtaleLowerShriekCompIso A h e ≪≫
          (rightDerivedLowerShriekIso A
            (HasCompactification.compactification (h ≫ e))).symm ≪≫
          c_he (HasCompactification.compactification (h ≫ e))) =
          (Functor.isoWhiskerRight
            ((rightDerivedLowerShriekIso A
                (HasCompactification.compactification h)).symm ≪≫
              c_h (HasCompactification.compactification h))
            (rightDerivedLowerShriek (ModuleCat.{u + 1} A) e) ≪≫
          Functor.isoWhiskerLeft
            (@Functor.mapDerivedCategory _ _ _ _ _ _ _ _ (L h) hA hL hC)
            ((rightDerivedLowerShriekIso A
                (HasCompactification.compactification e)).symm ≪≫
              c_e (HasCompactification.compactification e)) ≪≫
          Functor.mapDerivedCategoryCompIso (L h) (L e) ≪≫
          Functor.mapDerivedCategoryNatIso σ)) ∧
        (∀ [Etale h] [Etale e]
          (F : Sheaf V.smallEtaleTopology (ModuleCat.{u + 1} A)) (W : V.Etale),
          ((etaleLowerShriekRestrictionAdjunction (ModuleCat.{u + 1} A) h).unit.app F).hom.app
              (Opposite.op W) ≫
            ((o h).hom.app F).hom.app
              (Opposite.op ((MorphismProperty.Over.map ⊤ (inferInstance : Etale h)).obj W)) ≫
            ((etaleLowerShriekRestrictionAdjunction (ModuleCat.{u + 1} A) e).unit.app
              ((L h).obj F)).hom.app
              (Opposite.op ((MorphismProperty.Over.map ⊤ (inferInstance : Etale h)).obj W)) ≫
            ((o e).hom.app ((L h).obj F)).hom.app
              (Opposite.op ((MorphismProperty.Over.map ⊤ (inferInstance : Etale e)).obj
                ((MorphismProperty.Over.map ⊤ (inferInstance : Etale h)).obj W))) ≫
            (σ.hom.app F).hom.app
              (Opposite.op ((MorphismProperty.Over.map ⊤ (inferInstance : Etale e)).obj
                ((MorphismProperty.Over.map ⊤ (inferInstance : Etale h)).obj W))) =
          ((etaleLowerShriekRestrictionAdjunction (ModuleCat.{u + 1} A)
              (h ≫ e)).unit.app F).hom.app (Opposite.op W) ≫
            ((o (h ≫ e)).hom.app F).hom.app
              (Opposite.op
                ((MorphismProperty.Over.map ⊤ (inferInstance : Etale (h ≫ e))).obj W)) ≫
            ((L (h ≫ e)).obj F).obj.map
              ((MorphismProperty.Over.mapComp ⊤ (inferInstance : Etale h)
                (inferInstance : Etale e)).inv.app W).op)) ∧
      (∀ (X Y : Scheme.{u}) [IsNoetherian X] [IsNoetherian Y]
        (f : X ⟶ Y) [Etale f] [IsSeparated f] [QuasiCompact f]
        (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)),
        (o f).hom.app F ≫ (ι f).app F =
          etaleLowerShriekToLowerStar (ModuleCat.{u + 1} A) f F) ∧
      (∀ (X : Scheme.{u}) [IsNoetherian X], ∃ i_id : L (𝟙 X) ≅ 𝟭 (Sheaf X.smallEtaleTopology
        (ModuleCat.{u + 1} A)),
        i_id.hom = ι (𝟙 X) ≫ (lowerStarId (ModuleCat.{u + 1} A) X).hom ∧
        (rightDerivedLowerShriekIso A (Compactification.ofIsProper (𝟙 X))).symm ≪≫
          c_id X (Compactification.ofIsProper (𝟙 X)) ≪≫
          @Functor.mapDerivedCategoryNatIso _ _ _ _ _ _ _ _
            (F := L (𝟙 X))
            (G := 𝟭 (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)))
            (idA X) (by infer_instance) (idL X) (idC X)
            (by infer_instance) (by infer_instance) i_id ≪≫
          Functor.mapDerivedCategoryIdIso _ =
          unboundedEtaleLowerShriekId A X) := by
  classical
  have : LocallyQuasiFinite h := (Scheme.Hom.isQuasiFinite_iff h).mp hhq |>.1
  have : LocallyQuasiFinite e := (Scheme.Hom.isQuasiFinite_iff e).mp ehq |>.1
  obtain ⟨L, ι, hi, hp, ho, σ, -, hσ, -⟩ := properSupportSheafComposition A
  let P : PSData A := ⟨L, ι, hp, ho, σ, hσ⟩
  refine ⟨L, ι, pso P, ps_additive P h, ps_limits P h, ps_colimits P h,
    ps_additive P e, ps_limits P e, ps_colimits P e, ps_additive P (h ≫ e),
    ps_limits P (h ≫ e), ps_colimits P (h ≫ e), psC P h, psC P e, psC P (h ≫ e),
    fun X _ => ps_additive P (𝟙 X), fun X _ => ps_limits P (𝟙 X),
    fun X _ => ps_colimits P (𝟙 X), fun X _ => psC P (𝟙 X), hi, psC_comp P h, psC_comp P e,
    psC_comp P (h ≫ e), fun X _ => psC_comp P (𝟙 X), psC_heq P h, psC_heq P e,
    psC_heq P (h ≫ e), ?_, @pso_spec A _ _ P, ?_⟩
  · refine ⟨σ V T B h e, hσ V T B h e, ?_, ?_⟩
    · have := ps_additive P h
      have := ps_limits P h
      have := ps_colimits P h
      have := ps_additive P e
      have := ps_limits P e
      have := ps_colimits P e
      have := ps_additive P (h ≫ e)
      have := ps_limits P (h ≫ e)
      have := ps_colimits P (h ≫ e)
      exact exactCompactificationUnit_composition A h e (P.L h) (P.L e) (P.L (h ≫ e))
        (P.ι h) (P.ι e) (P.ι (h ≫ e)) (psa P h) (psa P e) (psa P (h ≫ e))
        (psa_spec P h) (psa_spec P e) (psa_spec P (h ≫ e)) (psC P h) (psC P e) (psC P (h ≫ e))
        (psC_inv P h) (psC_inv P e) (psC_inv P (h ≫ e)) (σ V T B h e) (hσ V T B h e)
    · intro _ _ M W
      exact etaleSupportNestedSummands A h e (P.L h) (P.L e) (P.L (h ≫ e))
        (P.ι h) (P.ι e) (P.ι (h ≫ e)) (fun M W => (hi V B (h ≫ e) M W).1)
        (pso P h) (pso P e) (pso P (h ≫ e)) (pso_spec P h) (pso_spec P e) (pso_spec P (h ≫ e))
        (σ V T B h e) (hσ V T B h e) M W
  · intro X _
    have := ps_isIso P (𝟙 X)
    have := ps_additive P (𝟙 X)
    have := ps_limits P (𝟙 X)
    have := ps_colimits P (𝟙 X)
    refine ⟨asIso (P.ι (𝟙 X)) ≪≫ lowerStarId (ModuleCat.{u + 1} A) X, rfl, ?_⟩
    exact exactCompactificationUnit_identity A X (P.L (𝟙 X)) (P.ι (𝟙 X))
      (psa P (𝟙 X) (Compactification.ofIsProper (𝟙 X)))
      (psa_spec P (𝟙 X) (Compactification.ofIsProper (𝟙 X)))
      (psC P (𝟙 X) (Compactification.ofIsProper (𝟙 X)))
      (psC_inv P (𝟙 X) (Compactification.ofIsProper (𝟙 X)))
end AlgebraicGeometry.Etale
