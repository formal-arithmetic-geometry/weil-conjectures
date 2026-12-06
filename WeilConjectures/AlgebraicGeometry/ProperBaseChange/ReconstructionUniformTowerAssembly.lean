/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.UniformLocalCompletionTermLocality
import all Mathlib.Algebra.Homology.Localization
import WeilConjectures.CategoryTheory.RingedSiteModulesGrothendieckOfUniverses
import WeilConjectures.CategoryTheory.RingedSiteModules
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import WeilConjectures.CategoryTheory.SiteCoveringAxioms
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import WeilConjectures.CategoryTheory.RingedSiteKInjectiveResolutionsOfUniverses
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Generator.Basic
import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolutionInjective
import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.KInjective
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
import WeilConjectures.Algebra.Homology.HomotopyCategory.Products
import WeilConjectures.CategoryTheory.Triangulated.DerivedLimit
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import WeilConjectures.CategoryTheory.Sites.RGammaDerivedLimit
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import all WeilConjectures.SmoothPurity.Derived.DerivedScalarExtensionRestrictionAdjunctionSupplement
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFromResolvingClass
import WeilConjectures.CategoryTheory.Right.RightFractionDenseSubcategory
import WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import WeilConjectures.AlgebraicGeometry.ProEtaleCountableProductsExact
import WeilConjectures.AlgebraicGeometry.ProperBaseChange.StratumSieveDetection
import WeilConjectures.AlgebraicGeometry.ProperBaseChange.CoveringSieveDetection
import WeilConjectures.AlgebraicGeometry.Pbc.PbcPullbackExtendCounit
import WeilConjectures.AlgebraicGeometry.Completed.CompletedReductionEvaluationTransition
import WeilConjectures.AlgebraicGeometry.Completed.Koszul.CompletedKoszulQuotientComparison
import all WeilConjectures.AlgebraicGeometry.KFlatRingedToposPullback

/-!
# Reconstruction of a uniform local tower: assembly

The derived completion map of a local model of a uniformly bounded constructible adic tower
is invertible, and the reconstruction of the tower from its derived limit follows.

## Main statements

- `localReductionCompletion_isIso_of_bounded`: the completion map is invertible on a bounded
  complex if it is invertible on its terms placed in single degrees.
- `uniformLocalCompletion_term_isIso`: the derived completion map is invertible on each term
  of a local model.
- `uniformLocalCompletion_isIso`: the derived completion map of a local model is invertible.
- `reconstructionUniformTower`: reconstruction with projections, completeness and naturality.

## Implementation details

The invertibility on a term of a local model is detected on the members of the pro-étale cover
trivializing the term (`isIso_of_covering_sieve`, `localReductionCompletion_isIso_pullback`).
The invertibility on a local model follows by dévissage along the stupid filtration. The
reconstruction isomorphism of an equipped model is the derived completion map of the model,
followed by the equipment and the inverse of the base change comparison
`uniformPullRlimComparison`. Its projections are the derived scalar-extension units, and its
naturality follows from the naturality of the three pieces.

## References

* Stacks Tags 099M, 099L, 09C7, 09C0
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct ChangeOfRings
namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)

section Triangulated

variable (T : Scheme.{u}) (O : Sheaf (ProEt.topology T) CommRingCat.{u + 1})
  (Rₙ : ℕᵒᵖ ⥤ Sheaf (ProEt.topology T) CommRingCat.{u + 1})
  (ρ : (Functor.const ℕᵒᵖ).obj O ⟶ Rₙ)

/-- The derived reduction tower is the left derived functor of the strict reduction tower. -/
instance localReductionDerived_isLeftDerivedFunctor :
    (localReductionDerived T O Rₙ ρ).IsLeftDerivedFunctor (localReductionCounit T O Rₙ ρ)
      (HomotopyCategory.quasiIso _ (.up ℤ)) :=
  (localReductionDerivedData T O Rₙ ρ).universal

/-- The derived reduction tower commutes with shifts, as a left derived functor. -/
noncomputable instance localReductionDerived_commShift :
    (localReductionDerived T O Rₙ ρ).CommShift ℤ :=
  Functor.IsLeftDerivedFunctor.commShift (localReductionDerived T O Rₙ ρ)
    (localReductionCounit T O Rₙ ρ) (HomotopyCategory.quasiIso _ (.up ℤ)) ℤ

instance localReductionCounit_commShift :
    NatTrans.CommShift (localReductionCounit T O Rₙ ρ) ℤ :=
  Functor.IsLeftDerivedFunctor.natTrans_commShift (localReductionDerived T O Rₙ ρ)
    (localReductionCounit T O Rₙ ρ) (HomotopyCategory.quasiIso _ (.up ℤ)) ℤ

/-- The derived reduction tower is triangulated. -/
instance localReductionDerived_isTriangulated :
    (localReductionDerived T O Rₙ ρ).IsTriangulated := by
  let : HasSheafify (ProEt.topology T) AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbSheafify.{u, 0} T
  let : (ProEt.topology T).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbLocallyBijective.{u, 0} T
  let : EssentiallySmall.{u + 1} T.ProEt := essentiallySmallSelf.{0, u, u + 1} _
  exact Functor.isTriangulated_leftDerived_of_resolutions _ (localReductionDerived T O Rₙ ρ)
    (localReductionCounit T O Rₙ ρ) (CochainComplex.IsKFlatIndependentCoefficients (R := O))
    (fun K ↦ by
      obtain ⟨K', s, hK, _, hs, _⟩ :=
        CochainComplex.exists_isKFlatResolutionIndependentCoefficients (R := O) K
      exact ⟨K', s, hK, hs⟩)
    (fun K L f hK hL ↦ (SheafOfModules.kFlat_cone_independent O K L f).1 hK hL)
    (localReductionDerivedData T O Rₙ ρ).kFlat

/-- The derived inverse limit commutes with shifts, as a right adjoint. -/
noncomputable instance uniformTowerRlim_commShift : (uniformTowerRlim T O).CommShift ℤ :=
  (uniformTowerAdjunction T O).rightAdjointCommShift ℤ

instance uniformTowerAdjunction_commShift : (uniformTowerAdjunction T O).CommShift ℤ :=
  (uniformTowerAdjunction T O).commShift_of_leftAdjoint ℤ

instance uniformTowerRlim_isTriangulated : (uniformTowerRlim T O).IsTriangulated :=
  (uniformTowerAdjunction T O).isTriangulated_rightAdjoint

instance localReductionConstantMap_commShift :
    NatTrans.CommShift (localReductionConstantMap T O Rₙ ρ) ℤ :=
  NatTrans.CommShift.leftDerivedLift (localReductionCounit T O Rₙ ρ)
    (HomotopyCategory.quasiIso _ (.up ℤ)) _

/-- The derived completion map commutes with shifts. -/
instance localReductionCompletion_commShift :
    NatTrans.CommShift (localReductionCompletion T O Rₙ ρ) ℤ := by
  unfold localReductionCompletion
  infer_instance

/-- The derived completion map is invertible on a bounded complex as soon as it is invertible
on each of its terms placed in any single degree. -/
theorem localReductionCompletion_isIso_of_bounded
    (K : CochainComplex (pbcModules T O) ℤ) (a : ℤ) (n : ℕ) [K.IsStrictlyGE a]
    [K.IsStrictlyLE (a + n)]
    (hK : ∀ q q' : ℤ, IsIso ((localReductionCompletion T O Rₙ ρ).app
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ q').obj (K.X q))))) :
    IsIso ((localReductionCompletion T O Rₙ ρ).app (DerivedCategory.Q.obj K)) := by
  let c := localReductionCompletion T O Rₙ ρ
  refine DerivedCategory.prop_of_isStrictlyGE_of_isStrictlyLE (fun X ↦ IsIso (c.app X))
    (fun e h ↦ (NatTrans.isIso_app_iff_of_iso c e).1 h)
    (fun T hT h₁ h₃ ↦ Pretriangulated.isIso_app_obj₂_of_distinguished _ c T hT h₁ h₃)
    (fun M ↦ ∀ q' : ℤ, IsIso (c.app (DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor _ q').obj M))))
    (fun e h q' ↦ (NatTrans.isIso_app_iff_of_iso c (DerivedCategory.Q.mapIso
      ((CochainComplex.singleFunctor _ q').mapIso e))).1 (h q'))
    (fun M hM q' ↦ ?_) (fun q M h ↦ h q) n a K (fun q q' ↦ hK q q')
  have hz : IsZero (DerivedCategory.Q.obj ((CochainComplex.singleFunctor
      (pbcModules T O) q').obj M)) :=
    DerivedCategory.Q.map_isZero ((CochainComplex.singleFunctor _ q').map_isZero hM)
  exact isIso_of_source_target_iso_zero _ hz.isoZero
    ((localReductionDerived T O Rₙ ρ ⋙ uniformTowerRlim T O).map_isZero hz).isoZero

/-- The derived completion map is invertible on a single object in any degree as soon as it
is invertible on that object in degree zero. -/
theorem localReductionCompletion_isIso_single (N : pbcModules T O) (q : ℤ)
    (h : IsIso ((localReductionCompletion T O Rₙ ρ).app
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj N)))) :
    IsIso ((localReductionCompletion T O Rₙ ρ).app
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ q).obj N))) := by
  let e : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (pbcModules T O) q).obj N) ≅
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj N))⟦-q⟧ :=
    (DerivedCategory.singleFunctorIsoCompQ _ q).symm.app N ≪≫
      ((DerivedCategory.singleFunctors _).shiftIso (-q) q 0 (by lia)).symm.app N ≪≫
        (shiftFunctor _ (-q)).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N)
  exact (NatTrans.isIso_app_iff_of_iso _ e).2
    ((NatTrans.isIso_app_shift_iff _ _ (-q)).2 h)

end Triangulated

/-- The derived completion map is invertible on each term of a local model of a uniform
presentation, placed in degree zero. -/
theorem uniformLocalCompletion_term_isIso (M : AdicTower X d) (S : Stratification X)
    (W : UniformAdicTowerData d M S) (α : Fin S.n) (U : (S.domain α).ProEt)
    (f : U ⟶ ⊤_ (S.domain α).ProEt) (hf : W.cover α f) (q : ℤ) :
    IsIso ((localReductionCompletion U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)
      (uniformLocalRings (U.hom ≫ S.immersion α) d)
      (uniformLocalProjections (U.hom ≫ S.immersion α) d)).app
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
          ((W.model α U f hf).complex.X q)))) := by
  let := d.noetherian
  obtain ⟨T, hT, hmodel⟩ := (W.model α U f hf).adicLisse q
  refine isIso_of_covering_sieve _ T hT _ fun V g hg ↦ ?_
  obtain ⟨N, hN, hfin, hV⟩ := hmodel V g hg
  exact localReductionCompletion_isIso_pullback _ _ _ V _
    (uniformLocalCompletion_pullback_isIso_of_adicLisseLocalModel d _ V N hN hfin hV)

/-- The derived completion map is invertible on each term of a local model of a uniform
presentation, placed in a single degree. -/
theorem uniformLocalCompletion_single_isIso (M : AdicTower X d) (S : Stratification X)
    (W : UniformAdicTowerData d M S) (α : Fin S.n) (U : (S.domain α).ProEt)
    (f : U ⟶ ⊤_ (S.domain α).ProEt) (hf : W.cover α f) (q q' : ℤ) :
    IsIso ((localReductionCompletion U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)
      (uniformLocalRings (U.hom ≫ S.immersion α) d)
      (uniformLocalProjections (U.hom ≫ S.immersion α) d)).app
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ q').obj
          ((W.model α U f hf).complex.X q)))) := by
  exact localReductionCompletion_isIso_single U.left _ _ _ _ q'
    (uniformLocalCompletion_term_isIso d M S W α U f hf q)

/-- The derived completion map of a local model of a uniform presentation is invertible. -/
theorem uniformLocalCompletion_isIso (M : AdicTower X d) (S : Stratification X)
    (W : UniformAdicTowerData d M S) (α : Fin S.n) (U : (S.domain α).ProEt)
    (f : U ⟶ ⊤_ (S.domain α).ProEt) (hf : W.cover α f) :
    IsIso ((localReductionCompletion U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)
      (uniformLocalRings (U.hom ≫ S.immersion α) d)
      (uniformLocalProjections (U.hom ≫ S.immersion α) d)).app
        (DerivedCategory.Q.obj (W.model α U f hf).complex)) := by
  have := ((W.model α U f hf).complex.isStrictlyGE_iff W.lower).2
    fun i hi ↦ (W.model α U f hf).bounded i (Or.inl hi)
  have := ((W.model α U f hf).complex.isStrictlyLE_iff (W.lower + (W.upper - W.lower).toNat)).2
    fun i hi ↦ (W.model α U f hf).bounded i (Or.inr (by lia))
  exact localReductionCompletion_isIso_of_bounded U.left
    (uniformLocalRing (U.hom ≫ S.immersion α) d) (uniformLocalRings (U.hom ≫ S.immersion α) d)
    (uniformLocalProjections (U.hom ≫ S.immersion α) d)
    (W.model α U f hf).complex W.lower (W.upper - W.lower).toNat
    fun q q' ↦ uniformLocalCompletion_single_isIso d M S W α U f hf q q'

/-- On a member of a uniform presentation cover, inverse image commutes with the derived
limit of the tower. -/
theorem uniformPullRlimComparison_isIso (M : AdicTower X d) (S : Stratification X)
    (W : UniformAdicTowerData d M S) (α : Fin S.n) (U : (S.domain α).ProEt)
    (f : U ⟶ ⊤_ (S.domain α).ProEt) (_hf : W.cover α f) :
    IsIso ((uniformPullRlimComparison (U.hom ≫ S.immersion α) d).app M.tower) := by
  have : WeaklyEtale U.hom := U.prop
  have := proEtaleSheafInverseImageAb_preservesLimits_of_weaklyEtale_comp_immersion
    U.hom (S.immersion α)
  have := preservesLimitsOfSize_shrink.{0, u + 1, 0, u + 1}
    (proEtaleSheafInverseImage (U.hom ≫ S.immersion α) AddCommGrpCat.{u + 1})
  exact uniformPullRlimComparison_isIso_of_preservesLimitsOfShape _ d M.tower

/-- The reconstruction isomorphism of an equipped local model: the derived completion
of the model, the equipment, and the base change comparison. -/
def uniformReconstructionIso (M : AdicTower X d) (S : Stratification X)
    (W : UniformAdicTowerData d M S) (α : Fin S.n) (U : (S.domain α).ProEt)
    (f : U ⟶ ⊤_ (S.domain α).ProEt) (hf : W.cover α f)
    (E : UniformLocalEquipment (U.hom ≫ S.immersion α) d M (W.model α U f hf)) :
    DerivedCategory.Q.obj (W.model α U f hf).complex ≅
      (adicTowerPullback (U.hom ≫ S.immersion α) (pbcAdicCompletion X d)).obj
        (uniformReconstructionLimit d M) :=
  haveI := uniformPullRlimComparison_isIso d M S W α U f hf
  @asIso _ _ _ _ ((localReductionCompletion U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)
      (uniformLocalRings (U.hom ≫ S.immersion α) d)
      (uniformLocalProjections (U.hom ≫ S.immersion α) d)).app
        (DerivedCategory.Q.obj (W.model α U f hf).complex))
      (uniformLocalCompletion_isIso d M S W α U f hf) ≪≫
    (uniformTowerRlim U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)).mapIso
      E.comparison.symm ≪≫
    (asIso ((uniformPullRlimComparison (U.hom ≫ S.immersion α) d).app M.tower)).symm

/-- The reconstruction isomorphism carries the inverse image of each derived-limit projection
to the scalar-extension unit of the local model, followed by the equipment. -/
theorem uniformReconstructionIso_hom_projection (M : AdicTower X d) (S : Stratification X)
    (W : UniformAdicTowerData d M S) (α : Fin S.n) (U : (S.domain α).ProEt)
    (f : U ⟶ ⊤_ (S.domain α).ProEt) (hf : W.cover α f)
    (E : UniformLocalEquipment (U.hom ≫ S.immersion α) d M (W.model α U f hf)) (n : ℕ) :
    (uniformReconstructionIso d M S W α U f hf E).hom ≫
        (adicTowerPullback (U.hom ≫ S.immersion α) (pbcAdicCompletion X d)).map
          (uniformTowerProjection X (pbcAdicCompletion X d) M.tower n) ≫
        (uniformPullEvaluation (U.hom ≫ S.immersion α) d n).inv.app M.tower =
      uniformLocalUnit (U.hom ≫ S.immersion α) d (W.model α U f hf).complex n ≫
        (pbcTowerEvaluation U.left
          (uniformLocalRing (U.hom ≫ S.immersion α) d) n).map E.comparison.inv := by
  have := uniformPullRlimComparison_isIso d M S W α U f hf
  have h := (IsIso.inv_comp_eq _).2
    (uniformPullRlimComparison_projection (U.hom ≫ S.immersion α) d M.tower n).symm
  simp only [uniformReconstructionIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  erw [h, uniformTowerProjection_naturality, ← Category.assoc,
    localReductionCompletion_projection]
  rfl

/-- The reconstruction isomorphism carries the inverse image of the semilinear adjunct of each
quotient-linear counit, followed by the level identification, to the scalar-extension unit of
the local model. -/
theorem uniformReconstructionIso_hom_unit (M : AdicTower X d) (S : Stratification X)
    (W : UniformAdicTowerData d M S) (α : Fin S.n) (U : (S.domain α).ProEt)
    (f : U ⟶ ⊤_ (S.domain α).ProEt) (hf : W.cover α f)
    (E : UniformLocalEquipment (U.hom ≫ S.immersion α) d M (W.model α U f hf)) (n : ℕ) :
    (uniformReconstructionIso d M S W α U f hf E).hom ≫
        (adicTowerPullback (U.hom ≫ S.immersion α) (pbcAdicCompletion X d)).map
          (uniformTowerProjection X (pbcAdicCompletion X d) M.tower n ≫
            (M.evaluation n).inv) ≫
        (proEtaleRingRestrictionDerivedPullback (U.hom ≫ S.immersion α)
          (pbcAdicCompletion X d) ((pbcAdicRings X d).obj (op n))
          ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj (pbcAdicCompletion X d))
          ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj ((pbcAdicRings X d).obj (op n)))
          (pbcAdicProjection X d n)
          ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map (pbcAdicProjection X d n))
          (Iso.refl _) (Iso.refl _)
          ((Category.id_comp _).trans (Category.comp_id _).symm)).inv.app (M.level n) ≫
        (pbcDerivedRestrict ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
          (pbcAdicProjection X d n))).map ((W.model α U f hf).identification n).hom =
      (pbcDerivedScalarAdjunction ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        (pbcAdicProjection X d n))).unit.app
          (DerivedCategory.Q.obj (W.model α U f hf).complex) := by
  have h := uniformReconstructionIso_hom_projection d M S W α U f hf E n =≫
    (pbcTowerEvaluation U.left (uniformLocalRing (U.hom ≫ S.immersion α) d) n).map
      E.comparison.hom
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id] at h
  erw [E.evaluation n] at h
  simp only [uniformLocalLevel, Iso.inv_hom_id_app_assoc] at h
  rw [← cancel_mono ((localReductionEvaluation U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)
    (uniformLocalRings (U.hom ≫ S.immersion α) d)
    (uniformLocalProjections (U.hom ≫ S.immersion α) d) n).inv.app
      (DerivedCategory.Q.obj (W.model α U f hf).complex)), Functor.map_comp]
  simp only [Category.assoc]
  exact h.trans (Category.comp_id _)

/-- The quotient-linear counits of the derived limit of a uniformly presented adic tower are
invertible. -/
theorem uniformReconstructionCounit_isIso (M : AdicTower X d) {S : Stratification X}
    (W : UniformAdicTowerData d M S) (n : ℕ) :
    IsIso (uniformReconstructionCounit d M n) := by
  refine isIso_of_stratum_sieves S ((pbcAdicRings X d).obj (op n)) W.cover W.covering _
    fun α U f hf ↦ ?_
  obtain ⟨E⟩ := uniformLocalEquipment_nonempty (U.hom ≫ S.immersion α) d M (W.model α U f hf)
  have h₁ := pbcPullbackExtendIso_inv_app_comp_map_homEquiv_symm (U.hom ≫ S.immersion α)
    (pbcAdicProjection X d n) (uniformReconstructionLimit d M)
    (M.level n) (uniformTowerProjection X (pbcAdicCompletion X d) M.tower n ≫ (M.evaluation n).inv)
  have h₂ := congrArg ((pbcDerivedScalarAdjunction ((adicTowerInverseImage
    (U.hom ≫ S.immersion α)).map (pbcAdicProjection X d n))).homEquiv _ _).symm
      (uniformReconstructionIso_hom_unit d M S W α U f hf E n)
  rw [Adjunction.homEquiv_naturality_left_symm, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm] at h₂
  erw [Adjunction.homEquiv_symm_unit] at h₂
  rw [← h₁] at h₂
  exact (isIso_comp_left_iff ((pbcPullbackExtendIso (U.hom ≫ S.immersion α)
    (pbcAdicProjection X d n)).inv.app (uniformReconstructionLimit d M)) _).1
      ((isIso_comp_right_iff _ ((W.model α U f hf).identification n).hom).1
        (isIso_of_hom_comp_eq_id _ h₂))

/-- The quotient-linear counits are compatible with the normalizations. -/
theorem uniformReconstructionCounit_normalization (M : AdicTower X d) (b a : ℕ) (hab : a ≤ b) :
    (pbcDerivedExtend (pbcAdicQuotient X d b a hab)).map
        (uniformReconstructionCounit d M b) ≫ (M.normalization b a hab).hom =
      (pbcReductionNormalization (pbcAdicProjection X d b)
        (pbcAdicQuotient X d b a hab) (pbcAdicProjection X d a)
        (pbcAdicProjection_comp X d b a hab)
        (uniformReconstructionLimit d M)).hom ≫ uniformReconstructionCounit d M a := by
  have hS : ((pbcDerivedScalarAdjunction (pbcAdicQuotient X d b a hab)).homEquiv _ _)
      (M.normalization b a hab).hom =
        adicTowerSemilinearTransition X d M.level M.normalization b a hab :=
    Adjunction.homEquiv_unit _ _ _ _
  apply ((pbcDerivedScalarAdjunction (pbcAdicQuotient X d b a hab)).homEquiv _ _).injective
  apply ((pbcDerivedScalarAdjunction (pbcAdicProjection X d b)).homEquiv _ _).injective
  rw [← cancel_mono ((pbcDerivedRestrictComp (pbcAdicProjection X d b)
    (pbcAdicQuotient X d b a hab) (pbcAdicProjection X d a)
    (pbcAdicProjection_comp X d b a hab)).hom.app (M.level a) ≫ (M.evaluation a).hom)]
  simp only [Adjunction.homEquiv_naturality_left]
  simp only [pbcReductionNormalization, asIso_hom, pbcReductionNormalizationHom,
    uniformReconstructionLimit, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply, pbcReductionTransition, uniformReconstructionCounit, hS,
    Category.assoc]
  rw [M.transition b a hab, Iso.inv_hom_id_assoc, uniformTowerProjection_transition]
  erw [(pbcDerivedRestrictComp (pbcAdicProjection X d b) (pbcAdicQuotient X d b a hab)
    (pbcAdicProjection X d a) (pbcAdicProjection_comp X d b a hab)).hom.naturality_assoc,
    Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc, ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The adjoint form of the normalization compatibility of the quotient-linear counits. -/
theorem uniformReconstructionCounit_comp_semilinearTransition (M : AdicTower X d) (b a : ℕ)
    (hab : a ≤ b) :
    uniformReconstructionCounit d M b ≫
        adicTowerSemilinearTransition X d M.level M.normalization b a hab =
      pbcReductionTransition (pbcAdicProjection X d b) (pbcAdicQuotient X d b a hab)
          (pbcAdicProjection X d a) (pbcAdicProjection_comp X d b a hab)
          (uniformReconstructionLimit d M) ≫
        (pbcDerivedRestrict (pbcAdicQuotient X d b a hab)).map
          (uniformReconstructionCounit d M a) := by
  apply ((pbcDerivedScalarAdjunction (pbcAdicQuotient X d b a hab)).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  have hσ : ((pbcDerivedScalarAdjunction (pbcAdicQuotient X d b a hab)).homEquiv _ _).symm
      (adicTowerSemilinearTransition X d M.level M.normalization b a hab) =
        (M.normalization b a hab).hom := by
    rw [Equiv.symm_apply_eq]
    exact (Adjunction.homEquiv_unit _ _ _ _).symm
  rw [hσ]
  exact uniformReconstructionCounit_normalization d M b a hab

/-- The levelwise quotient-linear counits are compatible with the transitions of the completed
reduction tower of the derived limit and of the given tower. -/
theorem uniformReconstructionCounit_transition (M : AdicTower X d) (n : ℕ) :
    ((completedReductionEvaluation X d (n + 1)).app (uniformReconstructionLimit d M) ≫
        (pbcDerivedRestrict (pbcAdicProjection X d (n + 1))).map
          (uniformReconstructionCounit d M (n + 1)) ≫ (M.evaluation (n + 1)).hom) ≫
        (pbcTowerTransition X (pbcAdicCompletion X d) (n + 1) n (Nat.le_succ n)).app M.tower =
      (pbcTowerTransition X (pbcAdicCompletion X d) (n + 1) n (Nat.le_succ n)).app
          ((completedReductionTower X d).obj (uniformReconstructionLimit d M)) ≫
        (completedReductionEvaluation X d n).app (uniformReconstructionLimit d M) ≫
          (pbcDerivedRestrict (pbcAdicProjection X d n)).map (uniformReconstructionCounit d M n) ≫
            (M.evaluation n).hom := by
  rw [reassoc_of% (completedReductionEvaluation_transition X d n
    (uniformReconstructionLimit d M))]
  simp only [Category.assoc]
  rw [← M.transition (n + 1) n (Nat.le_succ n), ← Functor.map_comp_assoc,
    uniformReconstructionCounit_comp_semilinearTransition, Functor.map_comp_assoc]
  congr 2
  exact (pbcDerivedRestrictComp (pbcAdicProjection X d (n + 1))
    (pbcAdicQuotient X d (n + 1) n (Nat.le_succ n)) (pbcAdicProjection X d n)
    (pbcAdicProjection_comp X d (n + 1) n (Nat.le_succ n))).hom.naturality_assoc
      (uniformReconstructionCounit d M n) _

/-- The derived limit of a uniformly presented adic tower is derived complete. -/
theorem uniformReconstructionLimit_isDerivedComplete (M : AdicTower X d) {S : Stratification X}
    (W : UniformAdicTowerData d M S) (r : ℕ)
    (a : Fin r → A) (ha : Ideal.span (Set.range a) = d.ideal)
    (C : CochainComplex (pbcModules X (pbcAdicCompletion X d)) ℤ)
    (e : DerivedCategory.Q.obj C ≅ uniformReconstructionLimit d M) :
    IsDerivedCompleteIntrinsic X d r a ha (uniformReconstructionLimit d M) C e := by
  obtain ⟨F, hF⟩ := exists_derivedTower_hom_of_compatible.{u + 1}
    ((completedReductionTower X d).obj (uniformReconstructionLimit d M)) M.tower
    (fun n ↦ (completedReductionEvaluation X d n).app (uniformReconstructionLimit d M) ≫
      (pbcDerivedRestrict (pbcAdicProjection X d n)).map (uniformReconstructionCounit d M n) ≫
        (M.evaluation n).hom)
    (uniformReconstructionCounit_transition d M)
  have : IsIso F := derivedTower_isIso_of_evaluation F (fun n ↦ by
    rw [hF n]
    have := uniformReconstructionCounit_isIso d M W n
    infer_instance)
  have hL := AdicCoefficientDatum.towerComplete_completedRlim X d
    (uniformReconstructionLimit d M)
  have hn := AdicCoefficientDatum.completionUnit_naturality d X
    ((uniformTowerRlim X (pbcAdicCompletion X d)).map (inv F))
  have hK : IsIso (d.completionUnit X (uniformReconstructionLimit d M)) := by
    have : IsIso (d.completionUnit X ((uniformTowerRlim X (pbcAdicCompletion X d)).obj
        ((completedReductionTower X d).obj (uniformReconstructionLimit d M)))) := hL
    have : IsIso ((uniformTowerRlim X (pbcAdicCompletion X d)).map (inv F) ≫
        d.completionUnit X ((uniformTowerRlim X (pbcAdicCompletion X d)).obj
          ((completedReductionTower X d).obj (uniformReconstructionLimit d M)))) :=
      inferInstance
    rw [hn] at this
    exact (isIso_comp_right_iff _ _).1 this
  obtain ⟨c, hc⟩ := completedKoszulQuotientComparison X d r a ha
    (uniformReconstructionLimit d M) C e
  change intrinsicCompletionUnit X d r a ha _ C e ≫ c.hom =
    d.completionUnit X (uniformReconstructionLimit d M) at hc
  rw [← hc] at hK
  exact IsIso.of_isIso_comp_right _ c.hom

/-- The derived limit of a uniformly presented adic tower lies in the common window. -/
theorem uniformReconstructionLimit_homology_isZero (M : AdicTower X d) (S : Stratification X)
    (W : UniformAdicTowerData d M S) (q : ℤ) (hq : q < W.lower ∨ W.upper < q) :
    IsZero ((DerivedCategory.homologyFunctor _ q).obj (uniformReconstructionLimit d M)) := by
  refine isZero_homology_of_stratum_sieves S (pbcAdicCompletion X d) W.cover W.covering _ q ?_
  intro α U f hf
  obtain ⟨E⟩ := uniformLocalEquipment_nonempty (U.hom ≫ S.immersion α) d M (W.model α U f hf)
  let L := (W.model α U f hf).complex
  have hL : IsZero ((DerivedCategory.homologyFunctor _ q).obj (DerivedCategory.Q.obj L)) :=
    (ShortComplex.isZero_homology_of_isZero_X₂ (L.sc q)
      ((W.model α U f hf).bounded q hq)).of_iso
        ((DerivedCategory.homologyFunctorFactors _ q).app L)
  exact hL.of_iso ((DerivedCategory.homologyFunctor _ q).mapIso
    (uniformReconstructionIso d M S W α U f hf E)).symm

/-- Uniform reconstruction, including the actual projections, quotient-linear counits,
normalization, cohomological window, and naturality for equipped models.
-/
theorem reconstructionUniformTower {k : Type u} [Field k] (X : Scheme.{u})
    (fX : X ⟶ Spec (.of k)) (_hX : LocallyOfFiniteType fX ∧ QuasiCompact fX)
    {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
    (S : Stratification X) :
    ∃ φ : UniformReconstructionFamily X d S,
      (∀ (M : AdicTower X d) (W : UniformAdicTowerData d M S)
        (α : Fin S.n) (U : (S.domain α).ProEt) (f : U ⟶ ⊤_ (S.domain α).ProEt)
        (hf : W.cover α f),
        Nonempty (UniformLocalEquipment (U.hom ≫ S.immersion α) d M (W.model α U f hf)) ∧
          ∀ E : UniformLocalEquipment (U.hom ≫ S.immersion α) d M (W.model α U f hf),
            ∀ n : ℕ,
              (φ M W α U f hf E).hom ≫
                  CategoryTheory.Functor.map
                    (adicTowerPullback (U.hom ≫ S.immersion α) (pbcAdicCompletion X d))
                    (uniformTowerProjection X (pbcAdicCompletion X d) M.tower n) ≫
                  (uniformPullEvaluation (U.hom ≫ S.immersion α) d n).inv.app M.tower =
                uniformLocalUnit (U.hom ≫ S.immersion α) d (W.model α U f hf).complex n ≫
                  (pbcTowerEvaluation U.left
                    (uniformLocalRing (U.hom ≫ S.immersion α) d) n).map E.comparison.inv) ∧
      (∀ (M : AdicTower X d) (W : UniformAdicTowerData d M S),
        (∀ (r : ℕ) (a : Fin r → A) (ha : Ideal.span (Set.range a) = d.ideal)
          (C : CochainComplex (pbcModules X (pbcAdicCompletion X d)) ℤ)
          (e : DerivedCategory.Q.obj C ≅ uniformReconstructionLimit d M),
          IsDerivedCompleteIntrinsic X d r a ha (uniformReconstructionLimit d M) C e) ∧
        (∀ n : ℕ, IsIso (uniformReconstructionCounit d M n)) ∧
        (∀ (b a : ℕ) (hab : a ≤ b),
          (pbcDerivedExtend (pbcAdicQuotient X d b a hab)).map
              (uniformReconstructionCounit d M b) ≫ (M.normalization b a hab).hom =
            (pbcReductionNormalization (pbcAdicProjection X d b)
              (pbcAdicQuotient X d b a hab) (pbcAdicProjection X d a)
              (pbcAdicProjection_comp X d b a hab)
              (uniformReconstructionLimit d M)).hom ≫ uniformReconstructionCounit d M a) ∧
        ∀ q : ℤ, q < W.lower ∨ W.upper < q →
          IsZero ((DerivedCategory.homologyFunctor _ q).obj (uniformReconstructionLimit d M))) ∧
      (∀ (M N : AdicTower X d) (W : UniformAdicTowerData d M S)
        (V : UniformAdicTowerData d N S) (α : Fin S.n) (U : (S.domain α).ProEt)
        (f : U ⟶ ⊤_ (S.domain α).ProEt) (hf : W.cover α f) (hf' : V.cover α f)
        (E : UniformLocalEquipment (U.hom ≫ S.immersion α) d M (W.model α U f hf))
        (E' : UniformLocalEquipment (U.hom ≫ S.immersion α) d N (V.model α U f hf'))
        (v : M.tower ⟶ N.tower)
        (h : DerivedCategory.Q.obj (W.model α U f hf).complex ⟶
          DerivedCategory.Q.obj (V.model α U f hf').complex),
        (uniformTowerPull (U.hom ≫ S.immersion α) d).map v ≫ E'.comparison.hom =
          E.comparison.hom ≫
            (localReductionDerived U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)
              (uniformLocalRings (U.hom ≫ S.immersion α) d)
              (uniformLocalProjections (U.hom ≫ S.immersion α) d)).map h →
        h ≫ (φ N V α U f hf' E').hom = (φ M W α U f hf E).hom ≫
          (adicTowerPullback (U.hom ≫ S.immersion α) (pbcAdicCompletion X d)).map
            ((uniformTowerRlim X (pbcAdicCompletion X d)).map v)) := by
  refine ⟨fun M W α U f hf E ↦ uniformReconstructionIso d M S W α U f hf E, ?_, ?_, ?_⟩
  · intro M W α U f hf
    refine ⟨uniformLocalEquipment_nonempty _ d M _, fun E n ↦ ?_⟩
    have := uniformPullRlimComparison_isIso d M S W α U f hf
    have h := (IsIso.inv_comp_eq _).2
      (uniformPullRlimComparison_projection (U.hom ≫ S.immersion α) d M.tower n).symm
    simp only [uniformReconstructionIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv,
      Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    erw [h, uniformTowerProjection_naturality, ← Category.assoc,
      localReductionCompletion_projection]
    rfl
  · exact fun M W ↦ ⟨uniformReconstructionLimit_isDerivedComplete d M W,
      uniformReconstructionCounit_isIso d M W, uniformReconstructionCounit_normalization d M,
      uniformReconstructionLimit_homology_isZero d M S W⟩
  · intro M N W V α U f hf hf' E E' v h hv
    have := uniformPullRlimComparison_isIso d M S W α U f hf
    have := uniformPullRlimComparison_isIso d N S V α U f hf'
    have hE : (localReductionDerived U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)
          (uniformLocalRings (U.hom ≫ S.immersion α) d)
          (uniformLocalProjections (U.hom ≫ S.immersion α) d)).map h ≫ E'.comparison.inv =
        E.comparison.inv ≫ (uniformTowerPull (U.hom ≫ S.immersion α) d).map v := by
      rw [Iso.comp_inv_eq, Category.assoc, hv, Iso.inv_hom_id_assoc]
    have hb := (uniformPullRlimComparison (U.hom ≫ S.immersion α) d).naturality v
    rw [← IsIso.inv_comp_eq, ← Category.assoc, ← IsIso.eq_comp_inv] at hb
    have hc := (localReductionCompletion U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)
      (uniformLocalRings (U.hom ≫ S.immersion α) d)
      (uniformLocalProjections (U.hom ≫ S.immersion α) d)).naturality h
    simp only [uniformReconstructionIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv,
      Functor.mapIso_hom, Category.assoc]
    erw [reassoc_of% hc]
    simp only [← Functor.map_comp_assoc, hE]
    rw [Functor.map_comp_assoc]
    erw [← hb]
    rfl

end AlgebraicGeometry.Scheme
