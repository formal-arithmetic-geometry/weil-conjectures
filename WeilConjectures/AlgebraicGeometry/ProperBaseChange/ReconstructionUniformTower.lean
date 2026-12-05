/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Bounded.BoundedConstructibleTowerSupplement
public import WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicCompletion
public import WeilConjectures.AlgebraicGeometry.DeligneLaumon.SequentialDerivedInverseLimit
public import WeilConjectures.CategoryTheory.ProperBaseChange.SequentialTowerEvaluationFull
public import WeilConjectures.CategoryTheory.ProperBaseChange.SequentialTowerDerivedLift
public import WeilConjectures.CategoryTheory.ProperBaseChange.DerivedLiftCochainCounit
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareChainMap
public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.ScalarRestrictionPullbackCoherence
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import WeilConjectures.CategoryTheory.RingedStrictTowerHomotopyLimit
public import WeilConjectures.CategoryTheory.RingedSiteModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import WeilConjectures.CategoryTheory.RingedSiteGrothendieckAbelian
public import WeilConjectures.CategoryTheory.Triangulated.DerivedLimit
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Localization
import all Mathlib.Algebra.Homology.Localization
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import WeilConjectures.Algebra.Homology.KInjectiveProductsTermwise
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import WeilConjectures.Algebra.Homology.HomotopyCategory.Products
public import WeilConjectures.Mathlib.CategoryTheory.Limits.Shapes.Products
public import WeilConjectures.Algebra.Homology.TowerEvaluationKInjective
public import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolutionInjective
public import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution
public import Mathlib.CategoryTheory.Adjunction.Limits
public import WeilConjectures.CategoryTheory.Exact.ExactEquivalenceDerivedSquares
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

public import WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
public import WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
public import WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
public import WeilConjectures.CategoryTheory.ExactProductsRoos.DerivedLimitBaseChange
public import WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleRingModulePullbackLimits
import WeilConjectures.AlgebraicGeometry.ProEtaleCountableProductsExact
import WeilConjectures.AlgebraicGeometry.ProperBaseChange.StratumSieveDetection
import WeilConjectures.AlgebraicGeometry.Pbc.PbcPullbackExtendCounit
import WeilConjectures.AlgebraicGeometry.Completed.CompletedReductionEvaluationTransition
import WeilConjectures.AlgebraicGeometry.Completed.Koszul.CompletedKoszulQuotientComparison
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedTriangulatedOfResolutions
public import WeilConjectures.CategoryTheory.DerivedCategory.BoundedDevissage
import all WeilConjectures.AlgebraicGeometry.KFlatRingedToposPullback
/-!
# Reconstruction of a uniform local tower

The auxiliary constructions keep the actual inverse-image coefficients on local models.

## Main statements

- `uniformTowerRlim`: the actual total right derived inverse limit.
- `UniformLocalEquipment`: a coherent lift of the specified local level maps.
- `reconstructionUniformTower`: reconstruction with projections, completeness and naturality.

## Implementation details

Equipment is obtained by lifting the specified level maps, which are compatible with the
derived transitions, through `CategoryTheory.exists_derivedTower_hom_of_compatible`. The
reconstruction isomorphism of an equipped model is the derived completion map
`localReductionCompletion` of the model, followed by the equipment and the inverse of the
base change comparison `uniformPullRlimComparison`, the mate of the commutation of constant
towers with inverse image. Its projections are the derived scalar-extension units, and its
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

/-- Strict module towers are Grothendieck, retaining the small pro-etale site sizes. -/
@[instance] theorem uniformTowers_grothendieck (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1}) :
    IsGrothendieckAbelian.{u + 1} (pbcTowers X R) := by
  let B := pbcModules X R
  have : IsGrothendieckAbelian.{u + 1} B :=
    SheafOfModules.isGrothendieckAbelianOfUniverses.{u + 1, u, u + 1, 0}
      (ProEt.topology X) ((adicLisseForget X).obj R)
  let G := separator B
  have hG := isSeparator_separator B
  have hS : ObjectProperty.IsSeparating
      (.ofObj fun n : ℕᵒᵖ ↦ (evaluationLeftAdjoint B n).obj G) := by
    intro F F' f g hfg
    apply NatTrans.ext
    funext n
    apply hG.def
    intro a
    let adj := evaluationAdjunctionRight B n
    apply (adj.homEquiv G F').symm.injective
    have h := hfg _ (ObjectProperty.ofObj_apply _ n) ((adj.homEquiv G F).symm a)
    exact (adj.homEquiv_naturality_right_symm a f).trans
      (h.trans (adj.homEquiv_naturality_right_symm a g).symm)
  have : HasSeparator (ℕᵒᵖ ⥤ B) := ⟨_, hS.isSeparator_coproduct⟩
  have : HasFilteredColimitsOfSize.{u + 1, u + 1} (ℕᵒᵖ ⥤ B) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : AB5OfSize.{u + 1, u + 1} (ℕᵒᵖ ⥤ B) := ⟨fun _ _ _ ↦ inferInstance⟩
  exact { locallySmall := ⟨fun P Q ↦ small_of_injective
    (f := fun f : P ⟶ Q ↦ f.app) (fun f g h ↦ NatTrans.ext h)⟩ }

variable {X : Scheme.{u}} {A : Type (u + 1)} [CommRing A]
  (d : AdicCoefficientDatum A)

/-- A retained witness of the definition's common window, stratification, covers and models. -/
structure UniformAdicTowerData (M : AdicTower X d)
    (strata : Stratification X) where
  lower : ℤ
  upper : ℤ
  bounds : lower ≤ upper
  cover : ∀ α : Fin strata.n, Sieve (⊤_ (strata.domain α).ProEt)
  covering : ∀ α : Fin strata.n,
    cover α ∈ ProEt.topology (strata.domain α) (⊤_ (strata.domain α).ProEt)
  model : ∀ (α : Fin strata.n) (U : (strata.domain α).ProEt)
    (f : U ⟶ ⊤_ (strata.domain α).ProEt), cover α f →
      AdicTowerLocalModel d (U.hom ≫ strata.immersion α) M lower upper

variable (Y : Scheme.{u})
  (B : Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
  (R : ℕᵒᵖ ⥤ Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
  (π : (Functor.const ℕᵒᵖ).obj B ⟶ R)

/-- Ordinary quotient reduction with the integral coefficient action restored.
This applies also to the inverse-image coefficient diagram on a stratum cover. -/
def localReductionLevel (n : ℕ) : pbcModules Y B ⥤ pbcModules Y B :=
  pbcExtend (π.app (op n)) ⋙ pbcRestrict (π.app (op n))


private theorem tensorCast_smul
    {T : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}} (c : B ⟶ T)
    (M : pbcModules Y B) (E : pbcModules Y T)
    (hE : E = SheafOfModules.changeOfRings c M)
    (V : Y.ProEtᵒᵖ) (b : T.obj.obj V) (x : M.val.obj V) :
    (eqToHom hE.symm).val.app V
        ((toSheafify (ProEt.topology Y)
          (SheafOfModules.changeOfRingsPresheaf c M).presheaf).app V
            (b ⊗ₜ[B.obj.obj V,(c.hom.app V).hom] x)) =
      ((E.val.obj V).smul b).asHom.hom ((eqToHom hE.symm).val.app V
        ((toSheafify (ProEt.topology Y)
          (SheafOfModules.changeOfRingsPresheaf c M).presheaf).app V
            ((1 : T.obj.obj V) ⊗ₜ[B.obj.obj V,(c.hom.app V).hom] x))) := by
  subst E
  let η := (PresheafOfModules.sheafificationAdjunction
    (𝟙 ((adicLisseForget Y).obj T).obj)).unit.app
      (SheafOfModules.changeOfRingsPresheaf.{u, u + 1, u + 1} c M)
  change η.app V (b ⊗ₜ[B.obj.obj V,(c.hom.app V).hom] x) =
    b • η.app V ((1 : T.obj.obj V) ⊗ₜ[B.obj.obj V,(c.hom.app V).hom] x)
  convert (η.app V).hom.map_smul b
    ((1 : T.obj.obj V) ⊗ₜ[B.obj.obj V,(c.hom.app V).hom] x) using 1
  congr 1
  rw [ModuleCat.ExtendScalars.smul_tmul (c.hom.app V).hom, mul_one]

private theorem localTensorSection_smul
    {T : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}} (c : B ⟶ T)
    (M : pbcModules Y B) (V : Y.ProEtᵒᵖ) (b : T.obj.obj V) (x : M.val.obj V) :
    pbcTensorSection c M V b x =
      ((((pbcExtend c).obj M).val.obj V).smul b).asHom.hom (pbcTensorSection c M V 1 x) := by
  dsimp only [pbcTensorSection, completedAdicChangeTensor, pbcExtend, completedAdicChange]
  exact tensorCast_smul Y B c M _ ((pbcExtensionExistence c).choose_spec.choose M) V b x

private theorem tensorCast_ext
    {T : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}} (c : B ⟶ T)
    (M : pbcModules Y B) (E : pbcModules Y T)
    (hE : E = SheafOfModules.changeOfRings c M) (N : pbcModules Y B)
    (f g : (pbcRestrict c).obj E ⟶ N)
    (h : ∀ (V : Y.ProEtᵒᵖ) (b : T.obj.obj V) (x : M.val.obj V),
      f.val.app V ((eqToHom hE.symm).val.app V
        ((toSheafify (ProEt.topology Y)
          (SheafOfModules.changeOfRingsPresheaf c M).presheaf).app V
            (b ⊗ₜ[B.obj.obj V,(c.hom.app V).hom] x))) =
      g.val.app V ((eqToHom hE.symm).val.app V
        ((toSheafify (ProEt.topology Y)
          (SheafOfModules.changeOfRingsPresheaf c M).presheaf).app V
            (b ⊗ₜ[B.obj.obj V,(c.hom.app V).hom] x)))) : f = g := by
  subst E
  apply (SheafOfModules.toSheaf _).map_injective
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (ProEt.topology Y) _ _ N.isSheaf
  ext V z
  induction z using TensorProduct.inductionOn with
  | tmul b x => exact h V b x
  | add z w hz hw =>
    simpa only [map_add] using congrArg₂ (· + ·) hz hw

private theorem localTensorSection_ext
    {T : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}} (c : B ⟶ T)
    (M : pbcModules Y B) (N : pbcModules Y B)
    (f g : (pbcRestrict c).obj ((pbcExtend c).obj M) ⟶ N)
    (h : ∀ (V : Y.ProEtᵒᵖ) (b : T.obj.obj V) (x : M.val.obj V),
      f.val.app V (pbcTensorSection c M V b x) =
        g.val.app V (pbcTensorSection c M V b x)) : f = g := by
  dsimp only [pbcTensorSection, completedAdicChangeTensor] at h
  exact tensorCast_ext Y B c M _ ((pbcExtensionExistence c).choose_spec.choose M) N f g h

/-- The unique adjacent map is fixed by the sectionwise tensor formula. -/
theorem localReductionStep_exists (n : ℕ) :
    ∃! τ : localReductionLevel Y B R π (n + 1) ⟶ localReductionLevel Y B R π n,
      ∀ (M : pbcModules Y B) (V : Y.ProEtᵒᵖ)
        (b : (R.obj (op (n + 1))).obj.obj V) (x : M.val.obj V),
        (τ.app M).val.app V (pbcTensorSection (π.app (op (n + 1))) M V b x) =
          pbcTensorSection (π.app (op n)) M V
            ((R.map (homOfLE (Nat.le_succ n)).op).hom.app V b) x := by
  let c := π.app (op (n + 1))
  let a := π.app (op n)
  let q := R.map (homOfLE (Nat.le_succ n)).op
  have hc : c ≫ q = a := by
    simpa using (π.naturality (homOfLE (Nat.le_succ n)).op).symm
  let e := pbcRestrictComp c q a hc
  have he (M : pbcModules Y (R.obj (op n))) (V : Y.ProEtᵒᵖ)
      (x : M.val.obj V) : (e.hom.app M).val.app V x = x :=
    (pbcRestrictComp_exists c q a hc).exists.choose_spec M V x
  have hei (M : pbcModules Y (R.obj (op n))) (V : Y.ProEtᵒᵖ)
      (x : M.val.obj V) : (e.inv.app M).val.app V x = x := by
    have h := congrArg (fun f ↦ f.val.app V x) (e.inv_hom_id_app M)
    exact (he M V _).symm.trans h
  let k : 𝟭 (pbcModules Y B) ⟶ (pbcExtend a ⋙ pbcRestrict q) ⋙ pbcRestrict c :=
    (pbcScalarAdjunction a).unit ≫ Functor.whiskerLeft (pbcExtend a) e.inv
  let t : pbcExtend c ⟶ pbcExtend a ⋙ pbcRestrict q :=
    { app := fun M ↦ ((pbcScalarAdjunction c).homEquiv M _).symm (k.app M)
      naturality := by
        intro M N f
        apply ((pbcScalarAdjunction c).homEquiv _ _).injective
        rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
          Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
        exact k.naturality f }
  have ht : (pbcScalarAdjunction c).unit ≫ Functor.whiskerRight t (pbcRestrict c) = k := by
    apply NatTrans.ext
    funext M
    have h := ((pbcScalarAdjunction c).homEquiv M _).apply_symm_apply (k.app M)
    rw [Adjunction.homEquiv_unit] at h
    exact h
  let τ : localReductionLevel Y B R π (n + 1) ⟶ localReductionLevel Y B R π n :=
    Functor.whiskerRight t (pbcRestrict c) ≫ Functor.whiskerLeft (pbcExtend a) e.hom
  have ht_one (M : pbcModules Y B) (V : Y.ProEtᵒᵖ) (x : M.val.obj V) :
      (t.app M).val.app V (pbcTensorSection c M V 1 x) =
        pbcTensorSection a M V 1 x := by
    have h := congrArg (fun f ↦ (f.app M).val.app V x) ht
    change (t.app M).val.app V (((pbcScalarAdjunction c).unit.app M).val.app V x) =
      (e.inv.app _).val.app V (((pbcScalarAdjunction a).unit.app M).val.app V x) at h
    have uc : ((pbcScalarAdjunction c).unit.app M).val.app V x =
        pbcTensorSection c M V 1 x :=
      (pbcScalarAdjunction_exists c).exists.choose_spec M V x
    have ua : ((pbcScalarAdjunction a).unit.app M).val.app V x =
        pbcTensorSection a M V 1 x :=
      (pbcScalarAdjunction_exists a).exists.choose_spec M V x
    exact (congrArg ((t.app M).val.app V) uc).symm.trans
      (h.trans ((hei ((pbcExtend a).obj M) V _).trans ua))
  have hτ (M : pbcModules Y B) (V : Y.ProEtᵒᵖ)
      (b : (R.obj (op (n + 1))).obj.obj V) (x : M.val.obj V) :
      (τ.app M).val.app V (pbcTensorSection c M V b x) =
        pbcTensorSection a M V (q.hom.app V b) x := by
    change (e.hom.app _).val.app V
      ((t.app M).val.app V (pbcTensorSection c M V b x)) = _
    rw [he, localTensorSection_smul Y B c]
    change (t.app M).val.app V (b • pbcTensorSection c M V 1 x) = _
    rw [((t.app M).val.app V).hom.map_smul, ht_one]
    change (q.hom.app V b) • pbcTensorSection a M V 1 x = _
    exact (localTensorSection_smul Y B a M V (q.hom.app V b) x).symm
  refine ⟨τ, hτ, ?_⟩
  intro τ' hτ'
  apply NatTrans.ext
  funext M
  apply localTensorSection_ext Y B c M _
  intro V b x
  exact (hτ' M V b x).trans (hτ M V b x).symm

/-- Canonical adjacent quotient map. -/
def localReductionStep (n : ℕ) :
    localReductionLevel Y B R π (n + 1) ⟶ localReductionLevel Y B R π n :=
  (localReductionStep_exists Y B R π n).exists.choose

/-- The canonical adjacent quotient map is the restriction of the adjunct of the lower
scalar-extension unit, followed by the composition of scalar restrictions. -/
theorem localReductionStep_eq_adjunct (n : ℕ)
    (hc : π.app (op (n + 1)) ≫ R.map (homOfLE (Nat.le_succ n)).op = π.app (op n)) :
    ∃ t : pbcExtend (π.app (op (n + 1))) ⟶
        pbcExtend (π.app (op n)) ⋙ pbcRestrict (R.map (homOfLE (Nat.le_succ n)).op),
      (pbcScalarAdjunction (π.app (op (n + 1)))).unit ≫
          Functor.whiskerRight t (pbcRestrict (π.app (op (n + 1)))) =
        (pbcScalarAdjunction (π.app (op n))).unit ≫
          Functor.whiskerLeft (pbcExtend (π.app (op n)))
            (pbcRestrictComp (π.app (op (n + 1))) (R.map (homOfLE (Nat.le_succ n)).op)
              (π.app (op n)) hc).inv ∧
      localReductionStep Y B R π n =
        Functor.whiskerRight t (pbcRestrict (π.app (op (n + 1)))) ≫
          Functor.whiskerLeft (pbcExtend (π.app (op n)))
            (pbcRestrictComp (π.app (op (n + 1))) (R.map (homOfLE (Nat.le_succ n)).op)
              (π.app (op n)) hc).hom := by
  let c := π.app (op (n + 1))
  let a := π.app (op n)
  let q := R.map (homOfLE (Nat.le_succ n)).op
  let e := pbcRestrictComp c q a hc
  have he (M : pbcModules Y (R.obj (op n))) (V : Y.ProEtᵒᵖ)
      (x : M.val.obj V) : (e.hom.app M).val.app V x = x :=
    (pbcRestrictComp_exists c q a hc).exists.choose_spec M V x
  have hei (M : pbcModules Y (R.obj (op n))) (V : Y.ProEtᵒᵖ)
      (x : M.val.obj V) : (e.inv.app M).val.app V x = x := by
    have h := congrArg (fun f ↦ f.val.app V x) (e.inv_hom_id_app M)
    exact (he M V _).symm.trans h
  let k : 𝟭 (pbcModules Y B) ⟶ (pbcExtend a ⋙ pbcRestrict q) ⋙ pbcRestrict c :=
    (pbcScalarAdjunction a).unit ≫ Functor.whiskerLeft (pbcExtend a) e.inv
  let t : pbcExtend c ⟶ pbcExtend a ⋙ pbcRestrict q :=
    { app := fun M ↦ ((pbcScalarAdjunction c).homEquiv M _).symm (k.app M)
      naturality := by
        intro M N f
        apply ((pbcScalarAdjunction c).homEquiv _ _).injective
        rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
          Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
        exact k.naturality f }
  have ht : (pbcScalarAdjunction c).unit ≫ Functor.whiskerRight t (pbcRestrict c) = k := by
    apply NatTrans.ext
    funext M
    have h := ((pbcScalarAdjunction c).homEquiv M _).apply_symm_apply (k.app M)
    rw [Adjunction.homEquiv_unit] at h
    exact h
  refine ⟨t, ht, ?_⟩
  let τ : localReductionLevel Y B R π (n + 1) ⟶ localReductionLevel Y B R π n :=
    Functor.whiskerRight t (pbcRestrict c) ≫ Functor.whiskerLeft (pbcExtend a) e.hom
  have ht_one (M : pbcModules Y B) (V : Y.ProEtᵒᵖ) (x : M.val.obj V) :
      (t.app M).val.app V (pbcTensorSection c M V 1 x) =
        pbcTensorSection a M V 1 x := by
    have h : (t.app M).val.app V (((pbcScalarAdjunction c).unit.app M).val.app V x) =
        (e.inv.app _).val.app V (((pbcScalarAdjunction a).unit.app M).val.app V x) :=
      congrArg (fun f ↦ (f.app M).val.app V x) ht
    have uc : ((pbcScalarAdjunction c).unit.app M).val.app V x =
        pbcTensorSection c M V 1 x :=
      (pbcScalarAdjunction_exists c).exists.choose_spec M V x
    have ua : ((pbcScalarAdjunction a).unit.app M).val.app V x =
        pbcTensorSection a M V 1 x :=
      (pbcScalarAdjunction_exists a).exists.choose_spec M V x
    exact (congrArg ((t.app M).val.app V) uc).symm.trans
      (h.trans ((hei ((pbcExtend a).obj M) V _).trans ua))
  have hτ (M : pbcModules Y B) (V : Y.ProEtᵒᵖ)
      (b : (R.obj (op (n + 1))).obj.obj V) (x : M.val.obj V) :
      (τ.app M).val.app V (pbcTensorSection c M V b x) =
        pbcTensorSection a M V (q.hom.app V b) x := by
    change (e.hom.app _).val.app V
      ((t.app M).val.app V (pbcTensorSection c M V b x)) = _
    rw [he, localTensorSection_smul Y B c]
    change (t.app M).val.app V (b • pbcTensorSection c M V 1 x) = _
    rw [((t.app M).val.app V).hom.map_smul, ht_one]
    change (q.hom.app V b) • pbcTensorSection a M V 1 x = _
    exact (localTensorSection_smul Y B a M V (q.hom.app V b) x).symm
  exact (localReductionStep_exists Y B R π n).unique
    (localReductionStep_exists Y B R π n).exists.choose_spec hτ

/-- The strict quotient tower of a module, with its actual adjacent transitions. -/
def localReductionModuleTower : pbcModules Y B ⥤ pbcTowers Y B :=
  (Functor.ofOpSequence (X := fun n : ℕ ↦ localReductionLevel Y B R π n)
    (fun n ↦ localReductionStep Y B R π n)).flip

/-- Tensor towers are additive. -/
@[instance] theorem localReductionModuleTower_additive :
    (localReductionModuleTower Y B R π).Additive := by
  have (n : ℕ) : (localReductionLevel Y B R π n).Additive := by
    dsimp only [localReductionLevel]
    infer_instance
  constructor
  intro M N f g
  apply NatTrans.ext
  funext n
  exact (localReductionLevel Y B R π n.unop).map_add

/-- A universal left derived pair for the strict reduction tower, retaining its
K-flat computation. The universal property fixes the pair up to unique compatible
isomorphism. Packaging the pair avoids repeatedly reducing nested existential choices. -/
structure LocalReductionDerivedData where
  functor : DerivedCategory (pbcModules Y B) ⥤ DerivedCategory (pbcTowers Y B)
  counit : DerivedCategory.Qh ⋙ functor ⟶
    (localReductionModuleTower Y B R π).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  universal : functor.IsLeftDerivedFunctor counit
    (HomotopyCategory.quasiIso (pbcModules Y B) (.up ℤ))
  kFlat : ∀ P : CochainComplex (pbcModules Y B) ℤ,
    CochainComplex.IsKFlatIndependentCoefficients (R := B) P →
      IsIso (counit.app ((HomotopyCategory.quotient _ (.up ℤ)).obj P))

private theorem derivedDataFromResolutions
    {A : Type*} [Category A] [Abelian A]
    [HasDerivedCategory A] [HasDerivedCategory (ℕᵒᵖ ⥤ A)]
    (F : A ⥤ (ℕᵒᵖ ⥤ A)) [F.Additive] (P : CochainComplex A ℤ → Prop)
    (res : ∀ K : CochainComplex A ℤ,
      ∃ (K' : CochainComplex A ℤ) (s : K' ⟶ K), P K' ∧ QuasiIso s)
    (hinv : ∀ (K K' : CochainComplex A ℤ) (s : K ⟶ K'),
      P K → P K' → QuasiIso s →
        QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map s)) :
    ∃ (LF : DerivedCategory A ⥤ DerivedCategory (ℕᵒᵖ ⥤ A))
      (ε : DerivedCategory.Qh ⋙ LF ⟶ F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh),
      LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (.up ℤ)) ∧
        ∀ K : CochainComplex A ℤ, P K →
          IsIso (ε.app ((HomotopyCategory.quotient _ (.up ℤ)).obj K)) := by
  let H := F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  let S : Set (HomotopyCategory A (.up ℤ)) :=
    {K | ∃ K' : CochainComplex A ℤ, P K' ∧ (HomotopyCategory.quotient _ _).obj K' = K}
  have hr : ∀ K : HomotopyCategory A (.up ℤ),
      ∃ (K' : HomotopyCategory A (.up ℤ)) (s : K' ⟶ K),
        K' ∈ S ∧ HomotopyCategory.quasiIso _ _ s := by
    intro K
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    obtain ⟨K', s, hK', hs⟩ := res K
    exact ⟨_, (HomotopyCategory.quotient _ _).map s, ⟨K', hK', rfl⟩,
      (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2 hs⟩
  have hi : ∀ K K' : HomotopyCategory A (.up ℤ), ∀ s : K ⟶ K',
      K ∈ S → K' ∈ S → HomotopyCategory.quasiIso _ _ s → IsIso (H.map s) := by
    intro K K' s hK hK' hs
    obtain ⟨K, hK, rfl⟩ := hK
    obtain ⟨K', hK', rfl⟩ := hK'
    obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective s
    have hs' := hinv K K' s hK hK'
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff s).1 hs)
    dsimp only [H, Functor.comp_map, Functor.mapHomotopyCategory_map]
    apply Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso _ _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hs'
  obtain ⟨_, LF, ε, hLF, _, hε⟩ :=
    Functor.leftDerived_from_resolvingClass _ _ H S hr hi
  exact ⟨LF, ε, hLF, fun K hK ↦ hε _ ⟨K, hK, rfl⟩⟩

/-- The local strict reduction tower has the universal left derived pair. -/
theorem localReductionDerived_exists : Nonempty (LocalReductionDerivedData Y B R π) := by
  let : HasSheafify (ProEt.topology Y) AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbSheafify.{u, 0} Y
  let : (ProEt.topology Y).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbLocallyBijective.{u, 0} Y
  let : EssentiallySmall.{u + 1} Y.ProEt := essentiallySmallSelf.{0, u, u + 1} _
  obtain ⟨LF, ε, hLF, hε⟩ := derivedDataFromResolutions
    (localReductionModuleTower Y B R π)
    (CochainComplex.IsKFlatIndependentCoefficients (R := B))
    (ScalarReductionDerivedProof.kFlatResolutions
      (J := ProEt.topology Y) (O := B)) (by
      intro K K' s hK hK' hs
      apply (HomologicalComplex.quasiIso_iff_evaluation _).2
      intro n
      have he : QuasiIso
          (((pbcExtend (π.app n)).mapHomologicalComplex (.up ℤ)).map s) :=
        (pbcExtensionExistence (π.app n)).choose_spec.choose_spec.choose_spec.choose_spec.1
          s hK hK' hs
      change QuasiIso
        (((pbcRestrict (π.app n)).mapHomologicalComplex (.up ℤ)).map
          (((pbcExtend (π.app n)).mapHomologicalComplex (.up ℤ)).map s))
      exact HomologicalComplex.quasiIso_map_of_preservesHomology _ (pbcRestrict (π.app n)))
  exact ⟨⟨LF, ε, hLF, hε⟩⟩

/-- The universal derived pair, chosen only up to its unique compatible isomorphism. -/
def localReductionDerivedData : LocalReductionDerivedData Y B R π :=
  Classical.choice (localReductionDerived_exists Y B R π)

/-- The left derived strict local tensor tower, with the universal comparison retained. -/
def localReductionDerived :
    DerivedCategory (pbcModules Y B) ⥤ DerivedCategory (pbcTowers Y B) :=
  (localReductionDerivedData Y B R π).functor

/-- Its universal comparison on homotopy categories. -/
def localReductionCounit :
    DerivedCategory.Qh ⋙ localReductionDerived Y B R π ⟶
      (localReductionModuleTower Y B R π).mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh :=
  (localReductionDerivedData Y B R π).counit

/-- The local universal comparison written on actual cochain representatives. -/
def localReductionComplexCounit (P : CochainComplex (pbcModules Y B) ℤ) :
    (localReductionDerived Y B R π).obj (DerivedCategory.Q.obj P) ⟶
      DerivedCategory.Q.obj
        (((localReductionModuleTower Y B R π).mapHomologicalComplex (.up ℤ)).obj P) :=
  (CategoryTheory.derivedCochainCounit (localReductionModuleTower Y B R π)
    (localReductionDerived Y B R π) (localReductionCounit Y B R π)).app P

private theorem restrictionLocalization
    {C D : Type*} [Category C] [Category D]
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    (L : C ⥤ D) [L.IsLocalization W] (P : ObjectProperty C)
    (res : ∀ X : C, ∃ (Y : P.FullSubcategory) (s : Y.obj ⟶ X), W s) :
    (P.ι ⋙ L).IsLocalization (W.inverseImage P.ι) := by
  let V := W.inverseImage P.ι
  obtain ⟨_, F, hF, ⟨e⟩⟩ :=
    rightFractionDenseSubcategory W inferInstance P res L V.Q
  have : F.IsEquivalence := hF
  have : (V.Q ⋙ F).IsLocalization V := inferInstance
  exact Functor.IsLocalization.of_iso V e

private theorem comparisonOnResolvingClass
    {C D E : Type*} [Category C] [Category D] [Category E]
    (P : ObjectProperty C) (L : C ⥤ D) (W : MorphismProperty C)
    [(P.ι ⋙ L).IsLocalization (W.inverseImage P.ι)]
    (F G : D ⥤ E) (R : C ⥤ E) (α : L ⋙ F ⟶ R) (γ : L ⋙ G ⟶ R)
    (hα : ∀ X : P.FullSubcategory, IsIso (α.app X.obj))
    (hγ : ∀ X : P.FullSubcategory, IsIso (γ.app X.obj)) :
    ∃! e : F ≅ G, ∀ X : P.FullSubcategory,
      e.hom.app (L.obj X.obj) ≫ γ.app X.obj = α.app X.obj := by
  let S := P.ι ⋙ L
  let V := W.inverseImage P.ι
  let τ : S ⋙ F ≅ S ⋙ G := NatIso.ofComponents
    (fun X ↦ asIso (α.app X.obj) ≪≫ (asIso (γ.app X.obj)).symm) (by
      intro X Y f
      change (L ⋙ F).map f.hom ≫ α.app Y.obj ≫ inv (γ.app Y.obj) =
        (α.app X.obj ≫ inv (γ.app X.obj)) ≫ (L ⋙ G).map f.hom
      rw [← Category.assoc, α.naturality, Category.assoc, Category.assoc]
      apply congrArg (α.app X.obj ≫ ·)
      apply (cancel_mono (γ.app Y.obj)).1
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rw [γ.naturality f.hom]
      simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp])
  let E' := (Functor.whiskeringLeft P.FullSubcategory D E).obj S
  have : E'.Full := Localization.full_whiskeringLeft S V E
  have : E'.Faithful := Localization.faithful_whiskeringLeft S V E
  let e : F ≅ G := E'.preimageIso τ
  have he (X : P.FullSubcategory) :
      e.hom.app (L.obj X.obj) = α.app X.obj ≫ inv (γ.app X.obj) := by
    exact congrArg (fun k ↦ k.app X) (E'.map_preimage τ.hom)
  refine ⟨e, ?_, ?_⟩
  · intro X
    rw [he, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro e' he'
    apply Iso.ext
    apply Localization.natTrans_ext S V
    intro X
    apply (cancel_mono (γ.app X.obj)).1
    change e'.hom.app (L.obj X.obj) ≫ γ.app X.obj =
      e.hom.app (L.obj X.obj) ≫ γ.app X.obj
    rw [he' X, he, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private theorem counitRepresentative
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (LF : DerivedCategory A ⥤ DerivedCategory B)
    (ε : DerivedCategory.Qh ⋙ LF ⟶
      F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (K : CochainComplex A ℤ) :
    G.mapDerivedCategory.map
        (LF.map ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
          ε.app ((HomotopyCategory.quotient _ _).obj K) ≫
          DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app K) ≫
          (DerivedCategory.quotientCompQhIso _).hom.app
            ((F.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) =
      G.mapDerivedCategory.map (ε.app ((HomotopyCategory.quotient _ _).obj K)) ≫
        G.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient _ _).obj
          ((F.mapHomologicalComplex (.up ℤ)).obj K)) := by
  simp only [Functor.mapDerivedCategoryFactorsh_hom_app]
  dsimp only [DerivedCategory.quotientCompQhIso,
    HomologicalComplexUpToQuasiIso.quotientCompQhIso,
    Quotient.lift.isLift_hom, Quotient.lift.isLift_inv,
    Functor.mapHomotopyCategoryFactors]
  erw [LF.map_id, DerivedCategory.Qh.map_id, Category.comp_id, Category.id_comp,
    G.mapDerivedCategory.map_id, DerivedCategory.Qh.map_id, Category.comp_id,
    Category.comp_id, Category.id_comp]
  erw [Category.comp_id]

private theorem whiskerCounit_isIso
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (H : A ⥤ C) [H.Additive] (e : F ⋙ G ≅ H)
    (LF : DerivedCategory A ⥤ DerivedCategory B)
    (ε : DerivedCategory.Qh ⋙ LF ⟶
      F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (K : HomotopyCategory A (.up ℤ)) (h : IsIso (ε.app K)) :
    IsIso (G.mapDerivedCategory.map (ε.app K) ≫
      G.mapDerivedCategoryFactorsh.hom.app ((F.mapHomotopyCategory (.up ℤ)).obj K) ≫
      DerivedCategory.Qh.map
        ((Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom.app K)) := by
  infer_instance

private def complexCounit
    {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory C]
    (F : A ⥤ C) [F.Additive] (LF : DerivedCategory A ⥤ DerivedCategory C)
    (ε : DerivedCategory.Qh ⋙ LF ⟶
      F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (K : CochainComplex A ℤ) : LF.obj (DerivedCategory.Q.obj K) ⟶
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K) :=
  (CategoryTheory.derivedCochainCounit F LF ε).app K

private theorem complexCounit_formula
    {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory C]
    (F : A ⥤ C) [F.Additive] (LF : DerivedCategory A ⥤ DerivedCategory C)
    (ε : DerivedCategory.Qh ⋙ LF ⟶
      F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (K : CochainComplex A ℤ) :
    complexCounit F LF ε K =
      LF.map ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
        ε.app ((HomotopyCategory.quotient _ _).obj K) ≫
        DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app K) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  simp only [complexCounit, CategoryTheory.derivedCochainCounit,
    CategoryTheory.derivedCochainComparisonFactors, NatTrans.comp_app,
    Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.assoc]

private def complexComparison
    {A C D : Type*} [Category* A] [Category* C] [Category* D]
    [Abelian A] [Abelian C] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : A ⥤ C) [F.Additive] (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (H : A ⥤ D) [H.Additive] (e : F ⋙ G ≅ H)
    (LF : DerivedCategory A ⥤ DerivedCategory C)
    (ε : DerivedCategory.Qh ⋙ LF ⟶
      F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (K : CochainComplex A ℤ) :
    G.mapDerivedCategory.obj (LF.obj (DerivedCategory.Q.obj K)) ⟶
      DerivedCategory.Qh.obj ((H.mapHomotopyCategory (.up ℤ)).obj
        ((HomotopyCategory.quotient _ _).obj K)) :=
  G.mapDerivedCategory.map (complexCounit F LF ε K) ≫
    G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
    DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom.app
      ((HomotopyCategory.quotient _ _).obj K))

private theorem complexComparison_homotopy
    {A C D : Type*} [Category* A] [Category* C] [Category* D]
    [Abelian A] [Abelian C] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : A ⥤ C) [F.Additive] (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (H : A ⥤ D) [H.Additive] (e : F ⋙ G ≅ H)
    (LF : DerivedCategory A ⥤ DerivedCategory C)
    (ε : DerivedCategory.Qh ⋙ LF ⟶
      F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (K : CochainComplex A ℤ) :
    complexComparison F G H e LF ε K =
      G.mapDerivedCategory.map (ε.app ((HomotopyCategory.quotient _ _).obj K)) ≫
        G.mapDerivedCategoryFactorsh.hom.app ((F.mapHomotopyCategory (.up ℤ)).obj
          ((HomotopyCategory.quotient _ _).obj K)) ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom.app
          ((HomotopyCategory.quotient _ _).obj K)) := by
  dsimp only [complexComparison]
  rw [complexCounit_formula, ← Category.assoc, counitRepresentative, Category.assoc]
  rfl

private theorem complexComparison_refl
    {A C D : Type*} [Category* A] [Category* C] [Category* D]
    [Abelian A] [Abelian C] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : A ⥤ C) [F.Additive] (G : C ⥤ D) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (LF : DerivedCategory A ⥤ DerivedCategory C)
    (ε : DerivedCategory.Qh ⋙ LF ⟶
      F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (K : CochainComplex A ℤ) :
    complexComparison F G (F ⋙ G) (Iso.refl _) LF ε K =
      G.mapDerivedCategory.map (complexCounit F LF ε K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  dsimp only [complexComparison]
  simp only [Functor.mapHomotopyCategoryCompIso_refl_hom_app]
  erw [DerivedCategory.Qh.map_id, Category.comp_id]

private theorem normalizedDerivedComparison
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    [HasDerivedCategory (ℕᵒᵖ ⥤ A)]
    (T : A ⥤ (ℕᵒᵖ ⥤ A)) [T.Additive]
    (E : A ⥤ B) [E.Additive] (V : B ⥤ A) [V.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (n : ℕ) (H : A ⥤ A) [H.Additive]
    (p : T ⋙ (CategoryTheory.evaluation ℕᵒᵖ A).obj (op n) ≅ H)
    (q : E ⋙ V ≅ H)
    (LT : DerivedCategory A ⥤ DerivedCategory (ℕᵒᵖ ⥤ A))
    (LE : DerivedCategory A ⥤ DerivedCategory B)
    (ε : DerivedCategory.Qh ⋙ LT ⟶
      T.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (δ : DerivedCategory.Qh ⋙ LE ⟶
      E.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    (P : CochainComplex A ℤ → Prop)
    (res : ∀ K : CochainComplex A ℤ,
      ∃ (K' : CochainComplex A ℤ) (s : K' ⟶ K), P K' ∧ QuasiIso s)
    (hε : ∀ K : CochainComplex A ℤ, P K →
      IsIso (ε.app ((HomotopyCategory.quotient _ _).obj K)))
    (hδ : ∀ K : CochainComplex A ℤ, P K →
      IsIso (δ.app ((HomotopyCategory.quotient _ _).obj K))) :
    ∃! e : LT ⋙ ((CategoryTheory.evaluation ℕᵒᵖ A).obj (op n)).mapDerivedCategory ≅
        LE ⋙ V.mapDerivedCategory,
      ∀ K : CochainComplex A ℤ, P K →
        e.hom.app (DerivedCategory.Q.obj K) ≫ complexComparison E V H q LE δ K =
          complexComparison T ((CategoryTheory.evaluation ℕᵒᵖ A).obj (op n)) H p LT ε K := by
  let P' : ObjectProperty (HomotopyCategory A (.up ℤ)) :=
    fun K ↦ ∃ K' : CochainComplex A ℤ,
      P K' ∧ (HomotopyCategory.quotient _ _).obj K' = K
  have hres : ∀ K, ∃ (K' : P'.FullSubcategory) (s : K'.obj ⟶ K),
      HomotopyCategory.quasiIso A (.up ℤ) s := by
    intro K
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    obtain ⟨K', s, hK', hs⟩ := res K
    exact ⟨⟨_, ⟨K', hK', rfl⟩⟩, (HomotopyCategory.quotient _ _).map s,
      (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2 hs⟩
  have : (P'.ι ⋙ DerivedCategory.Qh).IsLocalization
      ((HomotopyCategory.quasiIso A (.up ℤ)).inverseImage P'.ι) :=
    restrictionLocalization _ DerivedCategory.Qh P' hres
  let F := LT ⋙ ((CategoryTheory.evaluation ℕᵒᵖ A).obj (op n)).mapDerivedCategory
  let G := LE ⋙ V.mapDerivedCategory
  let R := H.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  let α : DerivedCategory.Qh ⋙ F ⟶ R :=
    Functor.whiskerRight ε ((CategoryTheory.evaluation ℕᵒᵖ A).obj (op n)).mapDerivedCategory ≫
      Functor.whiskerLeft (T.mapHomotopyCategory (.up ℤ))
        ((CategoryTheory.evaluation ℕᵒᵖ A).obj (op n)).mapDerivedCategoryFactorsh.hom ≫
      Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso p (.up ℤ)).hom
        DerivedCategory.Qh
  let γ : DerivedCategory.Qh ⋙ G ⟶ R :=
    Functor.whiskerRight δ V.mapDerivedCategory ≫
      Functor.whiskerLeft (E.mapHomotopyCategory (.up ℤ)) V.mapDerivedCategoryFactorsh.hom ≫
      Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso q (.up ℤ)).hom
        DerivedCategory.Qh
  have hα (K : P'.FullSubcategory) : IsIso (α.app K.obj) := by
    rcases K with ⟨K, hK⟩
    obtain ⟨K', hK', rfl⟩ := hK
    exact whiskerCounit_isIso T ((CategoryTheory.evaluation ℕᵒᵖ A).obj (op n)) H p LT ε _
      (hε K' hK')
  have hγ (K : P'.FullSubcategory) : IsIso (γ.app K.obj) := by
    rcases K with ⟨K, hK⟩
    obtain ⟨K', hK', rfl⟩ := hK
    exact whiskerCounit_isIso E V H q LE δ _ (hδ K' hK')
  obtain ⟨e, he, hu⟩ := comparisonOnResolvingClass P' DerivedCategory.Qh
    (HomotopyCategory.quasiIso _ _) F G R α γ hα hγ
  have hL (K : CochainComplex A ℤ) :
      complexComparison T ((CategoryTheory.evaluation ℕᵒᵖ A).obj (op n)) H p LT ε K =
        α.app ((HomotopyCategory.quotient _ _).obj K) :=
    complexComparison_homotopy T ((CategoryTheory.evaluation ℕᵒᵖ A).obj (op n)) H p LT ε K
  have hR (K : CochainComplex A ℤ) : complexComparison E V H q LE δ K =
      γ.app ((HomotopyCategory.quotient _ _).obj K) :=
    complexComparison_homotopy E V H q LE δ K
  refine ⟨e, ?_, ?_⟩
  · intro K hK
    exact (congrArg (e.hom.app (DerivedCategory.Q.obj K) ≫ ·) (hR K)).trans
      ((he ⟨_, ⟨K, hK, rfl⟩⟩).trans (hL K).symm)
  · intro e' he'
    apply hu e'
    intro K
    rcases K with ⟨K, hK⟩
    obtain ⟨K', hK', rfl⟩ := hK
    exact (congrArg (e'.hom.app (DerivedCategory.Q.obj K') ≫ ·) (hR K')).symm.trans
      ((he' K' hK').trans (hL K'))

/-- Evaluation of the local strict derived tower is exactly scalar reduction followed
by scalar restriction. Its isomorphism is fixed on every K-flat computation. -/
theorem localReductionEvaluation_exists (n : ℕ) :
    ∃! e : localReductionDerived Y B R π ⋙ pbcTowerEvaluation Y B n ≅
        pbcDerivedExtend (π.app (op n)) ⋙ pbcDerivedRestrict (π.app (op n)),
      ∀ P : CochainComplex (pbcModules Y B) ℤ,
        CochainComplex.IsKFlatIndependentCoefficients (R := B) P →
        e.hom.app (DerivedCategory.Q.obj P) ≫
            (pbcDerivedRestrict (π.app (op n))).map (pbcComplexCounit (π.app (op n)) P) ≫
            (pbcRestrict (π.app (op n))).mapDerivedCategoryFactors.hom.app
              (((pbcExtend (π.app (op n))).mapHomologicalComplex (.up ℤ)).obj P) =
          (pbcTowerEvaluation Y B n).map (localReductionComplexCounit Y B R π P) ≫
            (Functor.mapDerivedCategoryFactors
              ((CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y B)).obj (op n))).hom.app
                (((localReductionModuleTower Y B R π).mapHomologicalComplex (.up ℤ)).obj P) := by
  let : HasSheafify (ProEt.topology Y) AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbSheafify.{u, 0} Y
  let : (ProEt.topology Y).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbLocallyBijective.{u, 0} Y
  let : EssentiallySmall.{u + 1} Y.ProEt := essentiallySmallSelf.{0, u, u + 1} _
  let E := pbcExtend (π.app (op n))
  let V := pbcRestrict (π.app (op n))
  let T := localReductionModuleTower Y B R π
  let Ev := (CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y B)).obj (op n)
  let p : T ⋙ Ev ≅ E ⋙ V := Iso.refl _
  obtain ⟨e, he, hu⟩ := normalizedDerivedComparison T E V n (E ⋙ V) p (Iso.refl _)
    (localReductionDerived Y B R π) (pbcDerivedExtend (π.app (op n)))
    (localReductionCounit Y B R π) (pbcExtensionCounit (π.app (op n)))
    (fun K ↦ CochainComplex.IsKFlatIndependentCoefficients (R := B) K)
    (fun K ↦ ScalarReductionDerivedProof.kFlatResolutions K)
    (localReductionDerivedData Y B R π).kFlat
    (pbcExtensionCounit_isIso (π.app (op n)))
  have hcR (K : CochainComplex (pbcModules Y B) ℤ) :
      complexComparison E V (E ⋙ V) (Iso.refl _)
          (pbcDerivedExtend (π.app (op n))) (pbcExtensionCounit (π.app (op n))) K =
        (pbcDerivedRestrict (π.app (op n))).map (pbcComplexCounit (π.app (op n)) K) ≫
          V.mapDerivedCategoryFactors.hom.app ((E.mapHomologicalComplex (.up ℤ)).obj K) := by
    rw [complexComparison_refl, complexCounit_formula]
    rfl
  have hcL (K : CochainComplex (pbcModules Y B) ℤ) :
      complexComparison T Ev (E ⋙ V) p
          (localReductionDerived Y B R π) (localReductionCounit Y B R π) K =
        (pbcTowerEvaluation Y B n).map (localReductionComplexCounit Y B R π K) ≫
          Ev.mapDerivedCategoryFactors.hom.app ((T.mapHomologicalComplex (.up ℤ)).obj K) := by
    exact complexComparison_refl T Ev (localReductionDerived Y B R π)
      (localReductionCounit Y B R π) K
  refine ⟨e, ?_, ?_⟩
  · intro K hK
    exact (congrArg (e.hom.app (DerivedCategory.Q.obj K) ≫ ·) (hcR K)).symm.trans
      ((he K hK).trans (hcL K))
  · intro e' he'
    apply hu e'
    intro K hK
    exact (congrArg (e'.hom.app (DerivedCategory.Q.obj K) ≫ ·) (hcR K)).trans
      ((he' K hK).trans (hcL K).symm)

/-- The uniquely normalized evaluation comparison. -/
def localReductionEvaluation (n : ℕ) :
    localReductionDerived Y B R π ⋙ pbcTowerEvaluation Y B n ≅
      pbcDerivedExtend (π.app (op n)) ⋙ pbcDerivedRestrict (π.app (op n)) :=
  (localReductionEvaluation_exists Y B R π n).exists.choose

/-- Natural transformations out of the derived category agree once they agree on all
K-flat complexes. -/
theorem pbcDerivedNatTrans_ext_of_kFlat {E : Type*} [Category E]
    {F G : DerivedCategory (pbcModules Y B) ⥤ E} (τ τ' : F ⟶ G)
    (h : ∀ P : CochainComplex (pbcModules Y B) ℤ,
      CochainComplex.IsKFlatIndependentCoefficients (R := B) P →
        τ.app (DerivedCategory.Q.obj P) = τ'.app (DerivedCategory.Q.obj P)) : τ = τ' := by
  let : HasSheafify (ProEt.topology Y) AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbSheafify.{u, 0} Y
  let : (ProEt.topology Y).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbLocallyBijective.{u, 0} Y
  let : EssentiallySmall.{u + 1} Y.ProEt := essentiallySmallSelf.{0, u, u + 1} _
  ext K
  obtain ⟨P, s, hP, hs⟩ := ScalarReductionDerivedProof.kFlatResolutions
    (J := ProEt.topology Y) (O := B) (DerivedCategory.Q.objPreimage K)
  let e : DerivedCategory.Q.obj P ≅ K :=
    asIso (DerivedCategory.Q.map s) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  rw [← cancel_epi (F.map e.hom), τ.naturality, τ'.naturality, h P hP]

/-- The evaluation comparisons of the derived reduction tower intertwine its derived
transitions with the reduction transitions of derived scalar extension. -/
theorem localReductionEvaluation_transition (n : ℕ) (K : DerivedCategory (pbcModules Y B)) :
    (localReductionEvaluation Y B R π (n + 1)).inv.app K ≫
        (pbcTowerTransition Y B (n + 1) n (Nat.le_succ n)).app
          ((localReductionDerived Y B R π).obj K) =
      (pbcDerivedRestrict (π.app (op (n + 1)))).map
          (pbcReductionTransition (π.app (op (n + 1))) (R.map (homOfLE (Nat.le_succ n)).op)
            (π.app (op n)) (by simpa using (π.naturality (homOfLE (Nat.le_succ n)).op).symm)
            K) ≫
        (pbcDerivedRestrictComp (π.app (op (n + 1))) (R.map (homOfLE (Nat.le_succ n)).op)
            (π.app (op n))
            (by simpa using (π.naturality (homOfLE (Nat.le_succ n)).op).symm)).hom.app
          ((pbcDerivedExtend (π.app (op n))).obj K) ≫
        (localReductionEvaluation Y B R π n).inv.app K := by
  have hc : π.app (op (n + 1)) ≫ R.map (homOfLE (Nat.le_succ n)).op = π.app (op n) := by
    simpa using (π.naturality (homOfLE (Nat.le_succ n)).op).symm
  obtain ⟨t, ht, hstep⟩ := localReductionStep_eq_adjunct Y B R π n hc
  let N : pbcDerivedExtend (π.app (op (n + 1))) ⟶
      pbcDerivedExtend (π.app (op n)) ⋙ pbcDerivedRestrict (R.map (homOfLE (Nat.le_succ n)).op) :=
    { app := fun K ↦ pbcReductionTransition (π.app (op (n + 1)))
        (R.map (homOfLE (Nat.le_succ n)).op) (π.app (op n)) hc K
      naturality := fun _ _ f ↦ pbcReductionTransition_naturality _ _ _ hc f }
  have key : (localReductionEvaluation Y B R π (n + 1)).inv ≫
      Functor.whiskerLeft (localReductionDerived Y B R π)
        (pbcTowerTransition Y B (n + 1) n (Nat.le_succ n)) =
      Functor.whiskerRight N (pbcDerivedRestrict (π.app (op (n + 1)))) ≫
        Functor.whiskerLeft (pbcDerivedExtend (π.app (op n)))
          (pbcDerivedRestrictComp (π.app (op (n + 1))) (R.map (homOfLE (Nat.le_succ n)).op)
            (π.app (op n)) hc).hom ≫
        (localReductionEvaluation Y B R π n).inv := by
    apply pbcDerivedNatTrans_ext_of_kFlat
    intro P hP
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    have : IsIso (pbcComplexCounit (π.app (op n)) P) := by
      have := pbcExtensionCounit_isIso (π.app (op n)) P hP
      dsimp only [pbcComplexCounit]
      infer_instance
    rw [← cancel_mono ((localReductionEvaluation Y B R π n).hom.app (DerivedCategory.Q.obj P) ≫
      (pbcDerivedRestrict (π.app (op n))).map (pbcComplexCounit (π.app (op n)) P) ≫
      (pbcRestrict (π.app (op n))).mapDerivedCategoryFactors.hom.app
        (((pbcExtend (π.app (op n))).mapHomologicalComplex (.up ℤ)).obj P))]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    erw [(localReductionEvaluation_exists Y B R π n).exists.choose_spec P hP]
    rw [← NatTrans.naturality_assoc]
    erw [derivedTowerTransition_app_Q (n + 1) n (Nat.le_succ n)
      (((localReductionModuleTower Y B R π).mapHomologicalComplex (.up ℤ)).obj P)]
    erw [← reassoc_of% ((localReductionEvaluation_exists Y B R π (n + 1)).exists.choose_spec P hP)]
    erw [Iso.inv_hom_id_app_assoc]
    have hr := (pbcDerivedRestrictComp (π.app (op (n + 1))) (R.map (homOfLE (Nat.le_succ n)).op)
      (π.app (op n)) hc).hom.naturality (pbcComplexCounit (π.app (op n)) P)
    erw [← reassoc_of% hr]
    erw [pbcDerivedRestrictComp_hom_app_Q (π.app (op (n + 1)))
      (R.map (homOfLE (Nat.le_succ n)).op) (π.app (op n)) hc
      (((pbcExtend (π.app (op n))).mapHomologicalComplex (.up ℤ)).obj P)]
    have hD := congrArg (pbcDerivedRestrict (π.app (op (n + 1)))).map
      (pbcReductionTransition_kFlat Y (π.app (op (n + 1))) (R.map (homOfLE (Nat.le_succ n)).op)
        (π.app (op n)) hc t ht P hP)
    simp only [Functor.map_comp] at hD
    erw [reassoc_of% hD]
    erw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc]
    simp only [← Functor.map_comp]
    congr 3
    apply HomologicalComplex.Hom.ext
    funext i
    simp [localReductionModuleTower, hstep]
  exact congrArg (fun τ ↦ τ.app K) key

/-- Actual inverse limit of strict towers. -/
abbrev uniformTowerLimit (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1}) :
    pbcTowers X R ⥤ pbcModules X R := lim

/-- Inverse limit is additive. -/
@[instance] theorem uniformTowerLimit_additive (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1}) :
    (uniformTowerLimit X R).Additive := by
  constructor
  intro M N f g
  apply limit.hom_ext
  intro n
  simp [uniformTowerLimit, Preadditive.add_comp, Preadditive.comp_add]

/-- Total right derived inverse limit, computed by K-injective tower resolutions. -/
def uniformTowerRlim (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1}) :
    DerivedCategory (pbcTowers X R) ⥤ DerivedCategory (pbcModules X R) :=
  (uniformTowerLimit X R).rightDerivedFunctor

/-- The exact constant tower functor. -/
abbrev uniformConstantTower (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1}) :
    pbcModules X R ⥤ pbcTowers X R := Functor.const ℕᵒᵖ

/-- Constants are additive. -/
@[instance] theorem uniformConstantTower_additive (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1}) :
    (uniformConstantTower X R).Additive := by
  constructor
  intro M N f g
  rfl

/-- The canonical derived constant/limit adjunction. -/
def uniformTowerAdjunction (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1}) :
    (uniformConstantTower X R).mapDerivedCategory ⊣ uniformTowerRlim X R :=
  Adjunction.mapDerivedCategoryRightDerivedAdjunction
    (constLimAdj : uniformConstantTower X R ⊣ uniformTowerLimit X R)

/-- Evaluation of a derived constant tower is canonically the original object. -/
def uniformConstantEvaluation (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1}) (n : ℕ) :
    (uniformConstantTower X R).mapDerivedCategory ⋙ pbcTowerEvaluation X R n ≅ 𝟭 _ :=
  Functor.mapDerivedCategoryCompIso (uniformConstantTower X R)
    ((CategoryTheory.evaluation ℕᵒᵖ (pbcModules X R)).obj (op n)) ≪≫
      Functor.mapDerivedCategoryNatIso (Iso.refl _) ≪≫ Functor.mapDerivedCategoryIdIso _

/-- The canonical derived-limit projection, evaluated from the adjunction counit. -/
def uniformTowerProjection (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1})
    (M : DerivedCategory (pbcTowers X R)) (n : ℕ) :
    (uniformTowerRlim X R).obj M ⟶ (pbcTowerEvaluation X R n).obj M :=
  (uniformConstantEvaluation X R n).inv.app ((uniformTowerRlim X R).obj M) ≫
    (pbcTowerEvaluation X R n).map ((uniformTowerAdjunction X R).counit.app M)

/-- The constant evaluation comparison on a localized complex is the composite of the
two factorization isomorphisms. -/
theorem uniformConstantEvaluation_hom_app_Q (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1}) (n : ℕ)
    (P : CochainComplex (pbcModules X R) ℤ) :
    (uniformConstantEvaluation X R n).hom.app (DerivedCategory.Q.obj P) =
      (pbcTowerEvaluation X R n).map
          ((uniformConstantTower X R).mapDerivedCategoryFactors.hom.app P) ≫
        ((CategoryTheory.evaluation ℕᵒᵖ (pbcModules X R)).obj
          (op n)).mapDerivedCategoryFactors.hom.app
          (((uniformConstantTower X R).mapHomologicalComplex (.up ℤ)).obj P) := by
  simp only [uniformConstantEvaluation, Iso.trans_hom, NatTrans.comp_app,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, Functor.mapDerivedCategoryIdIso_hom_app,
    Category.assoc]
  erw [Functor.mapDerivedCategoryNatIso_fac_assoc (Iso.refl (uniformConstantTower X R ⋙
    (CategoryTheory.evaluation ℕᵒᵖ (pbcModules X R)).obj (op n))) P]
  erw [Iso.inv_hom_id_app_assoc]
  simp only [← Functor.map_comp]
  conv_rhs => rw [← Category.comp_id (((CategoryTheory.evaluation ℕᵒᵖ (pbcModules X R)).obj
    (op n)).mapDerivedCategoryFactors.hom.app
      (((uniformConstantTower X R).mapHomologicalComplex (.up ℤ)).obj P))]
  congr 2
  refine (congrArg DerivedCategory.Q.map (?_ : _ = 𝟙 _)).trans (DerivedCategory.Q.map_id _)
  ext
  simp

/-- On derived constant towers, the derived transitions are identities. -/
theorem uniformConstantEvaluation_transition_natTrans (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1}) (b a : ℕ) (hab : a ≤ b) :
    (uniformConstantEvaluation X R b).inv ≫
        Functor.whiskerLeft (uniformConstantTower X R).mapDerivedCategory
          (pbcTowerTransition X R b a hab) =
      (uniformConstantEvaluation X R a).inv := by
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (pbcModules X R) (.up ℤ))
  intro P
  rw [← cancel_mono ((uniformConstantEvaluation X R a).hom.app _)]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc, Iso.inv_hom_id_app]
  rw [← cancel_epi ((uniformConstantEvaluation X R b).hom.app _), Iso.hom_inv_id_app_assoc]
  simp only [uniformConstantEvaluation, Iso.trans_hom, NatTrans.comp_app,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  simp only [Functor.mapDerivedCategoryIdIso_hom_app, Category.comp_id, Category.assoc]
  erw [Functor.mapDerivedCategoryNatIso_fac_assoc (Iso.refl (uniformConstantTower X R ⋙
    (CategoryTheory.evaluation ℕᵒᵖ (pbcModules X R)).obj (op a))) P]
  erw [Iso.inv_hom_id_app_assoc]
  rw [← NatTrans.naturality_assoc]
  erw [derivedTowerTransition_app_Q_assoc b a hab
    (((uniformConstantTower X R).mapHomologicalComplex (.up ℤ)).obj P)]
  simp only [← Functor.map_comp]
  congr 3

/-- On a derived constant tower, the derived transitions are identities. -/
@[reassoc]
theorem uniformConstantEvaluation_transition (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1}) (b a : ℕ) (hab : a ≤ b)
    (K : DerivedCategory (pbcModules X R)) :
    (uniformConstantEvaluation X R b).inv.app K ≫
        (pbcTowerTransition X R b a hab).app ((uniformConstantTower X R).mapDerivedCategory.obj K) =
      (uniformConstantEvaluation X R a).inv.app K :=
  congrArg (fun τ ↦ τ.app K) (uniformConstantEvaluation_transition_natTrans X R b a hab)

/-- Derived limit projections are natural in the tower. -/
@[reassoc]
theorem uniformTowerProjection_naturality (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1})
    {M N : DerivedCategory (pbcTowers X R)} (v : M ⟶ N) (n : ℕ) :
    (uniformTowerRlim X R).map v ≫ uniformTowerProjection X R N n =
      uniformTowerProjection X R M n ≫ (pbcTowerEvaluation X R n).map v := by
  dsimp only [uniformTowerProjection]
  have h := (uniformConstantEvaluation X R n).inv.naturality ((uniformTowerRlim X R).map v)
  dsimp only [Functor.id_map, Functor.comp_map] at h
  rw [reassoc_of% h, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    Adjunction.counit_naturality]

/-- The projection of the derived limit of a constant tower, after the adjunction unit,
is the inverse of the constant evaluation. -/
@[reassoc]
theorem unit_comp_uniformTowerProjection (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1})
    (K : DerivedCategory (pbcModules X R)) (n : ℕ) :
    (uniformTowerAdjunction X R).unit.app K ≫
        uniformTowerProjection X R ((uniformConstantTower X R).mapDerivedCategory.obj K) n =
      (uniformConstantEvaluation X R n).inv.app K := by
  dsimp only [uniformTowerProjection]
  have h := (uniformConstantEvaluation X R n).inv.naturality
    ((uniformTowerAdjunction X R).unit.app K)
  dsimp only [Functor.id_map, Functor.comp_map] at h
  rw [reassoc_of% h, ← Functor.map_comp,
    Adjunction.left_triangle_components, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Derived limit projections are compatible with the derived transitions. -/
@[reassoc]
theorem uniformTowerProjection_transition (X : Scheme.{u})
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1})
    (M : DerivedCategory (pbcTowers X R)) (b a : ℕ) (hab : a ≤ b) :
    uniformTowerProjection X R M b ≫ (pbcTowerTransition X R b a hab).app M =
      uniformTowerProjection X R M a := by
  dsimp only [uniformTowerProjection]
  rw [Category.assoc, NatTrans.naturality, uniformConstantEvaluation_transition_assoc]

/-- The scalar-extension units are compatible with the transitions of the reduction tower. -/
theorem localReductionStep_unit (n : ℕ) (M : pbcModules Y B) :
    (pbcScalarAdjunction (π.app (op (n + 1)))).unit.app M ≫
        (localReductionStep Y B R π n).app M =
      (pbcScalarAdjunction (π.app (op n))).unit.app M := by
  ext V x
  have h1 := (pbcScalarAdjunction_exists (π.app (op (n + 1)))).exists.choose_spec M V x
  have h2 := (localReductionStep_exists Y B R π n).exists.choose_spec M V 1 x
  have h3 := (pbcScalarAdjunction_exists (π.app (op n))).exists.choose_spec M V x
  rw [map_one] at h2
  exact (congrArg (fun y ↦ ((localReductionStep Y B R π n).app M).val.app V y) h1).trans
    (h2.trans h3.symm)

/-- The strict scalar-extension units from the constant tower to the reduction tower. -/
def localReductionConstantUnit :
    uniformConstantTower Y B ⟶ localReductionModuleTower Y B R π where
  app M := NatTrans.ofOpSequence
    (F := (uniformConstantTower Y B).obj M) (G := (localReductionModuleTower Y B R π).obj M)
    (fun n ↦ (pbcScalarAdjunction (π.app (op n))).unit.app M) (fun n ↦ by
      simp only [localReductionModuleTower, Functor.flip_obj_map,
        Functor.ofOpSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (localReductionStep_unit Y B R π n M).symm)
  naturality M N f := by
    apply NatTrans.ext
    funext n
    exact (pbcScalarAdjunction (π.app n)).unit.naturality f

/-- The derived map from the constant tower to the derived reduction tower. -/
def localReductionConstantMap :
    (uniformConstantTower Y B).mapDerivedCategory ⟶ localReductionDerived Y B R π :=
  have := (localReductionDerivedData Y B R π).universal
  (localReductionDerivedData Y B R π).functor.leftDerivedLift
    (localReductionDerivedData Y B R π).counit
    (HomotopyCategory.quasiIso (pbcModules Y B) (.up ℤ)) _
    ((uniformConstantTower Y B).mapDerivedCategoryFactorsh.hom ≫
      Functor.whiskerRight (NatTrans.mapHomotopyCategory
        (localReductionConstantUnit Y B R π) (.up ℤ)) DerivedCategory.Qh)

/-- The derived completion map `K ⟶ Rlim (K ⊗ᴸ Rₙ)`. -/
def localReductionCompletion :
    𝟭 _ ⟶ localReductionDerived Y B R π ⋙ uniformTowerRlim Y B :=
  (uniformTowerAdjunction Y B).unit ≫
    Functor.whiskerRight (localReductionConstantMap Y B R π) (uniformTowerRlim Y B)

/-- The constant-to-reduction map, followed by the cochain counit, is the localized strict
scalar-extension unit. -/
theorem localReductionConstantMap_app_Q (P : CochainComplex (pbcModules Y B) ℤ) :
    (localReductionConstantMap Y B R π).app (DerivedCategory.Q.obj P) ≫
        localReductionComplexCounit Y B R π P =
      (uniformConstantTower Y B).mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (localReductionConstantUnit Y B R π) (.up ℤ)).app P) := by
  have := (localReductionDerivedData Y B R π).universal
  exact leftDerivedLift_app_Q_comp_derivedCochainCounit (localReductionModuleTower Y B R π)
    (uniformConstantTower Y B) (localReductionConstantUnit Y B R π)
    (localReductionDerivedData Y B R π).functor (localReductionDerivedData Y B R π).counit P

/-- The evaluated constant-to-reduction map on a K-flat complex, followed by the evaluation
comparison, is the derived scalar-extension unit. -/
theorem localReductionConstantMap_evaluation_kFlat (n : ℕ)
    (P : CochainComplex (pbcModules Y B) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients (R := B) P) :
    (uniformConstantEvaluation Y B n).inv.app (DerivedCategory.Q.obj P) ≫
        (pbcTowerEvaluation Y B n).map
          ((localReductionConstantMap Y B R π).app (DerivedCategory.Q.obj P)) ≫
        (localReductionEvaluation Y B R π n).hom.app (DerivedCategory.Q.obj P) =
      (pbcDerivedScalarAdjunction (π.app (op n))).unit.app (DerivedCategory.Q.obj P) := by
  have : IsIso (pbcComplexCounit (π.app (op n)) P) := by
    have := pbcExtensionCounit_isIso (π.app (op n)) P hP
    dsimp only [pbcComplexCounit]
    infer_instance
  rw [← cancel_mono ((pbcDerivedRestrict (π.app (op n))).map
      (pbcComplexCounit (π.app (op n)) P) ≫
    (pbcRestrict (π.app (op n))).mapDerivedCategoryFactors.hom.app
      (((pbcExtend (π.app (op n))).mapHomologicalComplex (.up ℤ)).obj P))]
  rw [Category.assoc, Category.assoc]
  erw [
    (localReductionEvaluation_exists Y B R π n).exists.choose_spec P hP,
    (pbcDerivedScalarAdjunction_exists (π.app (op n))).exists.choose_spec P hP]
  rw [← cancel_epi ((uniformConstantEvaluation Y B n).hom.app _), Iso.hom_inv_id_app_assoc,
    uniformConstantEvaluation_hom_app_Q, ← Functor.map_comp_assoc,
    localReductionConstantMap_app_Q, Functor.map_comp, Category.assoc]
  erw [Functor.mapDerivedCategoryFactors_hom_naturality]
  simp only [Category.assoc]
  congr 3

/-- The evaluated constant-to-reduction map is the derived scalar-extension unit,
read through the canonical evaluation comparison. -/
theorem localReductionConstantMap_evaluation (K : DerivedCategory (pbcModules Y B)) (n : ℕ) :
    (uniformConstantEvaluation Y B n).inv.app K ≫
        (pbcTowerEvaluation Y B n).map ((localReductionConstantMap Y B R π).app K) =
      (pbcDerivedScalarAdjunction (π.app (op n))).unit.app K ≫
        (localReductionEvaluation Y B R π n).inv.app K := by
  let : HasSheafify (ProEt.topology Y) AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbSheafify.{u, 0} Y
  let : (ProEt.topology Y).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbLocallyBijective.{u, 0} Y
  let : EssentiallySmall.{u + 1} Y.ProEt := essentiallySmallSelf.{0, u, u + 1} _
  have key : (uniformConstantEvaluation Y B n).inv ≫
      Functor.whiskerRight (localReductionConstantMap Y B R π) (pbcTowerEvaluation Y B n) ≫
      (localReductionEvaluation Y B R π n).hom =
      (pbcDerivedScalarAdjunction (π.app (op n))).unit := by
    ext K
    obtain ⟨P, s, hP, hs⟩ := ScalarReductionDerivedProof.kFlatResolutions
      (J := ProEt.topology Y) (O := B) (DerivedCategory.Q.objPreimage K)
    let e : DerivedCategory.Q.obj P ≅ K :=
      asIso (DerivedCategory.Q.map s) ≪≫ DerivedCategory.Q.objObjPreimageIso K
    rw [← cancel_epi e.hom]
    have h1 := ((uniformConstantEvaluation Y B n).inv ≫
      Functor.whiskerRight (localReductionConstantMap Y B R π) (pbcTowerEvaluation Y B n) ≫
      (localReductionEvaluation Y B R π n).hom).naturality e.hom
    have h2 := (pbcDerivedScalarAdjunction (π.app (op n))).unit.naturality e.hom
    dsimp only [Functor.id_map] at h1 h2
    rw [h1, h2]
    congr 1
    simp only [NatTrans.comp_app, Functor.whiskerRight_app]
    exact localReductionConstantMap_evaluation_kFlat Y B R π n P hP
  rw [← cancel_mono ((localReductionEvaluation Y B R π n).hom.app K), Category.assoc,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc] using
    congrArg (fun τ ↦ τ.app K) key

/-- The projections of the derived completion map are the derived scalar-extension units. -/
theorem localReductionCompletion_projection (K : DerivedCategory (pbcModules Y B)) (n : ℕ) :
    (localReductionCompletion Y B R π).app K ≫
        uniformTowerProjection Y B ((localReductionDerived Y B R π).obj K) n =
      (pbcDerivedScalarAdjunction (π.app (op n))).unit.app K ≫
        (localReductionEvaluation Y B R π n).inv.app K := by
  dsimp only [localReductionCompletion, NatTrans.comp_app, Functor.whiskerRight_app]
  rw [Category.assoc, uniformTowerProjection_naturality,
    ← Category.assoc]
  erw [unit_comp_uniformTowerProjection]
  rw [localReductionConstantMap_evaluation]

variable {X Y : Scheme.{u}} (g : Y ⟶ X)
  {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)

/-- The inverse-image coefficient diagram on a stratum cover. -/
abbrev uniformLocalRings := pbcAdicRings X d ⋙ adicTowerInverseImage g

/-- The actual restricted completed ring, without recompleting it. -/
abbrev uniformLocalRing := (adicTowerInverseImage g).obj (pbcAdicCompletion X d)

/-- Inverse images of the global projections form a natural cone. -/
theorem uniformLocalProjections_naturality (i j : ℕᵒᵖ) (f : i ⟶ j) :
    ((Functor.const ℕᵒᵖ).obj (uniformLocalRing g d)).map f ≫
        (adicTowerInverseImage g).map (pbcAdicProjection X d j.unop) =
      (adicTowerInverseImage g).map (pbcAdicProjection X d i.unop) ≫
        (uniformLocalRings g d).map f := by
  change 𝟙 ((adicTowerInverseImage g).obj (limit (pbcAdicRings X d))) ≫
      (adicTowerInverseImage g).map (limit.π (pbcAdicRings X d) j) =
    (adicTowerInverseImage g).map (limit.π (pbcAdicRings X d) i) ≫
      (adicTowerInverseImage g).map ((pbcAdicRings X d).map f)
  rw [Category.id_comp, ← Functor.map_comp]
  exact congrArg (adicTowerInverseImage g).map (limit.w (pbcAdicRings X d) f).symm

/-- Restricted limit projections, with their actual mapped projections as components. -/
def uniformLocalProjections :
    (Functor.const ℕᵒᵖ).obj (uniformLocalRing g d) ⟶ uniformLocalRings g d where
  app n := (adicTowerInverseImage g).map (pbcAdicProjection X d n.unop)
  naturality := uniformLocalProjections_naturality g d

/-- The restricted coefficient diagram consists of inverse images of quotient rings. -/
theorem uniformLocalRings_obj (n : ℕᵒᵖ) :
    (uniformLocalRings g d).obj n = (adicTowerInverseImage g).obj ((pbcAdicRings X d).obj n) :=
  rfl

/-- The restricted limit projections are the inverse images of the global projections. -/
theorem uniformLocalProjections_app (n : ℕᵒᵖ) :
    (uniformLocalProjections g d).app n =
      (adicTowerInverseImage g).map (pbcAdicProjection X d n.unop) := rfl

/-- The transitions of the restricted coefficient diagram are inverse images of quotients. -/
theorem uniformLocalRings_map_homOfLE (b a : ℕ) (hab : a ≤ b) :
    (uniformLocalRings g d).map (homOfLE hab).op =
      (adicTowerInverseImage g).map (pbcAdicQuotient X d b a hab) := rfl

/-- Apply exact inverse image to strict towers before derived localization. -/
abbrev uniformModuleTowerPull :=
  (Functor.whiskeringRight ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))
    (pbcModules Y (uniformLocalRing g d))).obj
      (proEtaleRingModulePullback g (pbcAdicCompletion X d)
        (uniformLocalRing g d) (Iso.refl _))

/-- Strict-tower inverse image preserves finite limits, computed at each level. -/
@[instance] theorem uniformModuleTowerPull_preservesFiniteLimits :
    PreservesFiniteLimits (uniformModuleTowerPull g d) := by
  constructor
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation
  intro n
  change PreservesLimitsOfShape J
    ((CategoryTheory.evaluation ℕᵒᵖ _).obj n ⋙
      proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
        (Iso.refl _))
  infer_instance

/-- Strict-tower inverse image preserves finite colimits, computed at each level. -/
@[instance] theorem uniformModuleTowerPull_preservesFiniteColimits :
    PreservesFiniteColimits (uniformModuleTowerPull g d) := by
  constructor
  intro J _ _
  apply preservesColimitsOfShape_of_evaluation
  intro n
  change PreservesColimitsOfShape J
    ((CategoryTheory.evaluation ℕᵒᵖ _).obj n ⋙
      proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
        (Iso.refl _))
  infer_instance

/-- Derived exact restriction of strict towers. -/
def uniformTowerPull :
    DerivedCategory (pbcTowers X (pbcAdicCompletion X d)) ⥤
      DerivedCategory (pbcTowers Y (uniformLocalRing g d)) :=
  (uniformModuleTowerPull g d).mapDerivedCategory

/-- Exact evaluation and exact inverse image commute canonically. -/
def uniformPullEvaluation (n : ℕ) :
    uniformTowerPull g d ⋙ pbcTowerEvaluation Y (uniformLocalRing g d) n ≅
      pbcTowerEvaluation X (pbcAdicCompletion X d) n ⋙
        adicTowerPullback g (pbcAdicCompletion X d) :=
  Functor.mapDerivedCategoryCompIso (uniformModuleTowerPull g d)
    ((CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y (uniformLocalRing g d))).obj (op n)) ≪≫
    Functor.mapDerivedCategoryNatIso (Iso.refl _) ≪≫
    (Functor.mapDerivedCategoryCompIso
      ((CategoryTheory.evaluation ℕᵒᵖ
        (pbcModules X (pbcAdicCompletion X d))).obj (op n))
      (proEtaleRingModulePullback g (pbcAdicCompletion X d)
        (uniformLocalRing g d) (Iso.refl _))).symm

/-- The canonical strict reduction tower of a local complex. -/
def uniformLocalTower (L : CochainComplex (pbcModules Y (uniformLocalRing g d)) ℤ) :
    DerivedCategory (pbcTowers Y (uniformLocalRing g d)) :=
  (localReductionDerived Y (uniformLocalRing g d) (uniformLocalRings g d)
    (uniformLocalProjections g d)).obj (DerivedCategory.Q.obj L)

/-- The canonical scalar unit, read as a map to each evaluation of the strict local tower. -/
def uniformLocalUnit (L : CochainComplex (pbcModules Y (uniformLocalRing g d)) ℤ) (n : ℕ) :
    DerivedCategory.Q.obj L ⟶
      (pbcTowerEvaluation Y (uniformLocalRing g d) n).obj (uniformLocalTower g d L) :=
  (pbcDerivedScalarAdjunction ((uniformLocalProjections g d).app (op n))).unit.app
      (DerivedCategory.Q.obj L) ≫
    (localReductionEvaluation Y (uniformLocalRing g d) (uniformLocalRings g d)
      (uniformLocalProjections g d) n).inv.app (DerivedCategory.Q.obj L)

/-- The specified level map from restricted evaluation to the local reduction tower.
It uses the given e_n and the canonical evaluation and scalar-restriction comparisons. -/
def uniformLocalLevel (M : AdicTower X d) {a b : ℤ}
    (L : AdicTowerLocalModel d g M a b) (n : ℕ) :
    (pbcTowerEvaluation Y (uniformLocalRing g d) n).obj ((uniformTowerPull g d).obj M.tower) ⟶
      (pbcTowerEvaluation Y (uniformLocalRing g d) n).obj
        (uniformLocalTower g d L.complex) :=
  (uniformPullEvaluation g d n).hom.app M.tower ≫
    (adicTowerPullback g (pbcAdicCompletion X d)).map (M.evaluation n).inv ≫
    (proEtaleRingRestrictionDerivedPullback g
      (pbcAdicCompletion X d) ((pbcAdicRings X d).obj (op n))
      (uniformLocalRing g d) ((uniformLocalRings g d).obj (op n))
      (pbcAdicProjection X d n) ((uniformLocalProjections g d).app (op n))
      (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)).inv.app (M.level n) ≫
    (pbcDerivedRestrict ((uniformLocalProjections g d).app (op n))).map
      (L.identification n).hom ≫
    (localReductionEvaluation Y (uniformLocalRing g d) (uniformLocalRings g d)
      (uniformLocalProjections g d) n).inv.app (DerivedCategory.Q.obj L.complex)

/-- Equipment is a coherent derived-tower isomorphism lifting precisely the specified e_n.
No choice or uniqueness of such a lift is built into this definition. -/
structure UniformLocalEquipment (M : AdicTower X d) {a b : ℤ}
    (L : AdicTowerLocalModel d g M a b) where
  comparison : (uniformTowerPull g d).obj M.tower ≅ uniformLocalTower g d L.complex
  evaluation : ∀ n : ℕ,
    (pbcTowerEvaluation Y (uniformLocalRing g d) n).map comparison.hom =
      uniformLocalLevel g d M L n

/-- The canonical quotient-linear counit, adjoint to the actual global limit projection. -/
def uniformReconstructionCounit (M : AdicTower X d) (n : ℕ) :
    (pbcDerivedExtend (pbcAdicProjection X d n)).obj
      ((uniformTowerRlim X (pbcAdicCompletion X d)).obj M.tower) ⟶ M.level n :=
  ((pbcDerivedScalarAdjunction (pbcAdicProjection X d n)).homEquiv _ _).symm
    (uniformTowerProjection X (pbcAdicCompletion X d) M.tower n ≫ (M.evaluation n).inv)

/-- The actual reconstructed object, rather than an independent limit variable. -/
def uniformReconstructionLimit (M : AdicTower X d) :
    DerivedCategory (pbcModules X (pbcAdicCompletion X d)) :=
  (uniformTowerRlim X (pbcAdicCompletion X d)).obj M.tower

/-- The type of local isomorphism families indexed by coherent equipment, with every
local model of a retained uniform presentation on the given finite stratification. -/
abbrev UniformReconstructionFamily (X : Scheme.{u})
    {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
    (S : Stratification X) :=
  ∀ (M : AdicTower X d) (W : UniformAdicTowerData d M S)
    (α : Fin S.n) (U : (S.domain α).ProEt) (f : U ⟶ ⊤_ (S.domain α).ProEt)
    (hf : W.cover α f)
    (_E : UniformLocalEquipment (U.hom ≫ S.immersion α) d M (W.model α U f hf)),
    DerivedCategory.Q.obj (W.model α U f hf).complex ≅
      (adicTowerPullback (U.hom ≫ S.immersion α) (pbcAdicCompletion X d)).obj
        (uniformReconstructionLimit d M)

/-- The evaluation comparison for inverse image on a localized complex of towers. -/
@[reassoc]
theorem uniformPullEvaluation_hom_app_Q (n : ℕ)
    (T : CochainComplex (pbcTowers X (pbcAdicCompletion X d)) ℤ) :
    (uniformPullEvaluation g d n).hom.app (DerivedCategory.Q.obj T) ≫
        (adicTowerPullback g (pbcAdicCompletion X d)).map
          (((CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj
            (op n)).mapDerivedCategoryFactors.hom.app T) ≫
        (proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
          (Iso.refl _)).mapDerivedCategoryFactors.hom.app
            ((((CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj
              (op n)).mapHomologicalComplex (.up ℤ)).obj T) =
      (pbcTowerEvaluation Y (uniformLocalRing g d) n).map
          ((uniformModuleTowerPull g d).mapDerivedCategoryFactors.hom.app T) ≫
        ((CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y (uniformLocalRing g d))).obj
          (op n)).mapDerivedCategoryFactors.hom.app
            (((uniformModuleTowerPull g d).mapHomologicalComplex (.up ℤ)).obj T) := by
  have he : uniformPullEvaluation g d n = Functor.mapDerivedCategorySquareIso
      (F₁ := uniformModuleTowerPull g d)
      (F₂ := (CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y (uniformLocalRing g d))).obj (op n))
      (G₁ := (CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj (op n))
      (G₂ := proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
        (Iso.refl _))
      (Iso.refl _) := rfl
  have hs : Functor.squareChainMap
      (F₁ := uniformModuleTowerPull g d)
      (F₂ := (CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y (uniformLocalRing g d))).obj (op n))
      (G₁ := (CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj (op n))
      (G₂ := proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
        (Iso.refl _))
      (Iso.refl _).hom T = 𝟙 _ := by
    ext
    simp
  rw [he, Functor.mapDerivedCategorySquareIso_hom_app_Q, hs]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The inverse-image evaluation comparisons intertwine the derived tower transitions. -/
@[reassoc]
theorem uniformPullEvaluation_transition
    (N : DerivedCategory (pbcTowers X (pbcAdicCompletion X d))) (b a : ℕ) (hab : a ≤ b) :
    (pbcTowerTransition Y (uniformLocalRing g d) b a hab).app ((uniformTowerPull g d).obj N) ≫
        (uniformPullEvaluation g d a).hom.app N =
      (uniformPullEvaluation g d b).hom.app N ≫
        (adicTowerPullback g (pbcAdicCompletion X d)).map
          ((pbcTowerTransition X (pbcAdicCompletion X d) b a hab).app N) := by
  have key : Functor.whiskerLeft (uniformTowerPull g d)
        (pbcTowerTransition Y (uniformLocalRing g d) b a hab) ≫ (uniformPullEvaluation g d a).hom =
      (uniformPullEvaluation g d b).hom ≫ Functor.whiskerRight
        (pbcTowerTransition X (pbcAdicCompletion X d) b a hab)
        (adicTowerPullback g (pbcAdicCompletion X d)) := by
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (pbcTowers X (pbcAdicCompletion X d)) (.up ℤ))
    intro T
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    rw [← cancel_mono ((adicTowerPullback g (pbcAdicCompletion X d)).map
      (((CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj
        (op a)).mapDerivedCategoryFactors.hom.app T) ≫
      (proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
        (Iso.refl _)).mapDerivedCategoryFactors.hom.app
          ((((CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj
            (op a)).mapHomologicalComplex (.up ℤ)).obj T))]
    simp only [Category.assoc]
    rw [uniformPullEvaluation_hom_app_Q, ← Functor.map_comp_assoc]
    erw [derivedTowerTransition_app_Q b a hab T]
    rw [Functor.map_comp, Category.assoc]
    erw [Functor.mapDerivedCategoryFactors_hom_naturality]
    rw [uniformPullEvaluation_hom_app_Q_assoc, ← NatTrans.naturality_assoc]
    congr 1
    exact derivedTowerTransition_app_Q b a hab
      (((uniformModuleTowerPull g d).mapHomologicalComplex (.up ℤ)).obj T)
  exact congrArg (fun τ ↦ τ.app N) key

/-- The specified level maps are compatible with the derived tower transitions. -/
theorem uniformLocalLevel_transition (M : AdicTower X d) {a b : ℤ}
    (L : AdicTowerLocalModel d g M a b) (n : ℕ) :
    uniformLocalLevel g d M L (n + 1) ≫
        (pbcTowerTransition Y (uniformLocalRing g d) (n + 1) n (Nat.le_succ n)).app
          (uniformLocalTower g d L.complex) =
      (pbcTowerTransition Y (uniformLocalRing g d) (n + 1) n (Nat.le_succ n)).app
          ((uniformTowerPull g d).obj M.tower) ≫ uniformLocalLevel g d M L n := by
  dsimp only [uniformLocalLevel, uniformLocalTower]
  simp only [Category.assoc]
  rw [localReductionEvaluation_transition, uniformPullEvaluation_transition_assoc]
  congr 1
  have hT : (pbcTowerTransition X (pbcAdicCompletion X d) (n + 1) n (Nat.le_succ n)).app
        M.tower ≫ (M.evaluation n).inv =
      (M.evaluation (n + 1)).inv ≫ (pbcDerivedRestrict (pbcAdicProjection X d (n + 1))).map
        (adicTowerSemilinearTransition X d M.level M.normalization (n + 1) n (Nat.le_succ n)) ≫
        (pbcDerivedRestrictComp (pbcAdicProjection X d (n + 1))
          (pbcAdicQuotient X d (n + 1) n (Nat.le_succ n)) (pbcAdicProjection X d n)
          (pbcAdicProjection_comp X d (n + 1) n (Nat.le_succ n))).hom.app (M.level n) := by
    rw [Iso.eq_inv_comp, ← reassoc_of% (M.transition (n + 1) n (Nat.le_succ n))]
    simp
  slice_rhs 1 2 => rw [← Functor.map_comp, hT]
  simp only [Functor.map_comp, Category.assoc]
  congr 1
  simp only [uniformLocalProjections_app, uniformLocalRings_map_homOfLE, uniformLocalRings_obj,
    uniformLocalRing]
  rw [restrictionDerivedPullback_comp_assoc]
  have hn := (proEtaleRingRestrictionDerivedPullback g (pbcAdicCompletion X d)
    ((pbcAdicRings X d).obj (op (n + 1))) ((adicTowerInverseImage g).obj (pbcAdicCompletion X d))
    ((adicTowerInverseImage g).obj ((pbcAdicRings X d).obj (op (n + 1))))
    (pbcAdicProjection X d (n + 1)) ((adicTowerInverseImage g).map (pbcAdicProjection X d (n + 1)))
    (Iso.refl _) (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).inv.naturality
      (adicTowerSemilinearTransition X d M.level M.normalization (n + 1) n (Nat.le_succ n))
  erw [reassoc_of% hn]
  congr 1
  have hr := (pbcDerivedRestrictComp
    ((adicTowerInverseImage g).map (pbcAdicProjection X d (n + 1)))
    ((adicTowerInverseImage g).map (pbcAdicQuotient X d (n + 1) n (Nat.le_succ n)))
    ((adicTowerInverseImage g).map (pbcAdicProjection X d n))
    (by rw [← Functor.map_comp, pbcAdicProjection_comp])).hom.naturality (L.identification n).hom
  have hcomp := congrArg (pbcDerivedRestrict
    ((adicTowerInverseImage g).map (pbcAdicProjection X d (n + 1)))).map
      (L.compatible (n + 1) n (Nat.le_succ n))
  dsimp only [adicTowerRestrictedTransition] at hcomp
  simp only [Functor.map_comp, Category.assoc] at hcomp
  erw [← reassoc_of% hr]
  erw [reassoc_of% hcomp]
  rfl

/-- Every local model carries coherent equipment lifting its specified level maps. -/
theorem uniformLocalEquipment_nonempty (M : AdicTower X d) {a b : ℤ}
    (L : AdicTowerLocalModel d g M a b) : Nonempty (UniformLocalEquipment g d M L) := by
  obtain ⟨F, hF⟩ := exists_derivedTower_hom_of_compatible.{u + 1} _ _
    (uniformLocalLevel g d M L) (uniformLocalLevel_transition g d M L)
  have (n : ℕ) : IsIso (uniformLocalLevel g d M L n) := by
    dsimp only [uniformLocalLevel]
    infer_instance
  have : IsIso F := derivedTower_isIso_of_evaluation F (fun n ↦ by
    rw [hF n]
    infer_instance)
  exact ⟨⟨asIso F, hF⟩⟩

/-- Constant towers commute with exact inverse image of modules. -/
def uniformPullConstStrictIso :
    proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d) (Iso.refl _) ⋙
        uniformConstantTower Y (uniformLocalRing g d) ≅
      uniformConstantTower X (pbcAdicCompletion X d) ⋙ uniformModuleTowerPull g d :=
  NatIso.ofComponents
    (fun K ↦ (Functor.constComp ℕᵒᵖ K (proEtaleRingModulePullback g (pbcAdicCompletion X d)
      (uniformLocalRing g d) (Iso.refl _))).symm) (fun _ ↦ by
      ext : 2
      simp)

/-- Derived constant towers commute with exact inverse image. -/
def uniformPullConstIso :
    adicTowerPullback g (pbcAdicCompletion X d) ⋙
        (uniformConstantTower Y (uniformLocalRing g d)).mapDerivedCategory ≅
      (uniformConstantTower X (pbcAdicCompletion X d)).mapDerivedCategory ⋙
        uniformTowerPull g d :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    Functor.mapDerivedCategoryNatIso (uniformPullConstStrictIso g d) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

/-- The constant-tower comparison for inverse image on a localized complex. -/
theorem uniformPullConstIso_hom_app_Q
    (P : CochainComplex (pbcModules X (pbcAdicCompletion X d)) ℤ) :
    (uniformPullConstIso g d).hom.app (DerivedCategory.Q.obj P) ≫
        (uniformTowerPull g d).map
          ((uniformConstantTower X (pbcAdicCompletion X d)).mapDerivedCategoryFactors.hom.app P) ≫
        (uniformModuleTowerPull g d).mapDerivedCategoryFactors.hom.app
          (((uniformConstantTower X (pbcAdicCompletion X d)).mapHomologicalComplex (.up ℤ)).obj P) =
      (uniformConstantTower Y (uniformLocalRing g d)).mapDerivedCategory.map
          ((proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
            (Iso.refl _)).mapDerivedCategoryFactors.hom.app P) ≫
        (uniformConstantTower Y (uniformLocalRing g d)).mapDerivedCategoryFactors.hom.app
          (((proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
            (Iso.refl _)).mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (uniformPullConstStrictIso g d).hom (.up ℤ)).app P) := by
  rw [← cancel_mono (DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
    (Iso.refl (uniformConstantTower X (pbcAdicCompletion X d) ⋙ uniformModuleTowerPull g d))
      (.up ℤ)).hom.app P))]
  simp only [uniformPullConstIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, Category.assoc]
  erw [Functor.mapDerivedCategoryCompIso_fac]
  erw [Functor.mapDerivedCategoryNatIso_fac]
  erw [Iso.inv_hom_id_app_assoc]
  simp only [← Functor.map_comp]
  congr 3

/-- The base change comparison `g^* Rlim ⟶ Rlim g^*`, mate of `uniformPullConstIso`. -/
def uniformPullRlimComparison :
    uniformTowerRlim X (pbcAdicCompletion X d) ⋙ adicTowerPullback g (pbcAdicCompletion X d) ⟶
      uniformTowerPull g d ⋙ uniformTowerRlim Y (uniformLocalRing g d) :=
  mateEquiv (uniformTowerAdjunction X (pbcAdicCompletion X d))
    (uniformTowerAdjunction Y (uniformLocalRing g d)) (uniformPullConstIso g d).hom

/-- Evaluating the constant-tower comparison recovers the evaluation comparison. -/
@[reassoc]
theorem uniformPullConstIso_evaluation
    (K : DerivedCategory (pbcModules X (pbcAdicCompletion X d))) (n : ℕ) :
    (uniformConstantEvaluation Y (uniformLocalRing g d) n).inv.app
          ((adicTowerPullback g (pbcAdicCompletion X d)).obj K) ≫
        (pbcTowerEvaluation Y (uniformLocalRing g d) n).map
          ((uniformPullConstIso g d).hom.app K) =
      (adicTowerPullback g (pbcAdicCompletion X d)).map
          ((uniformConstantEvaluation X (pbcAdicCompletion X d) n).inv.app K) ≫
        (uniformPullEvaluation g d n).inv.app
          ((uniformConstantTower X (pbcAdicCompletion X d)).mapDerivedCategory.obj K) := by
  have key : Functor.whiskerRight (uniformPullConstIso g d).hom
        (pbcTowerEvaluation Y (uniformLocalRing g d) n) ≫
      Functor.whiskerLeft (uniformConstantTower X (pbcAdicCompletion X d)).mapDerivedCategory
        (uniformPullEvaluation g d n).hom ≫
      Functor.whiskerRight (uniformConstantEvaluation X (pbcAdicCompletion X d) n).hom
        (adicTowerPullback g (pbcAdicCompletion X d)) =
      Functor.whiskerLeft (adicTowerPullback g (pbcAdicCompletion X d))
        (uniformConstantEvaluation Y (uniformLocalRing g d) n).hom := by
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (pbcModules X (pbcAdicCompletion X d)) (.up ℤ))
    intro P
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [← cancel_mono ((proEtaleRingModulePullback g (pbcAdicCompletion X d)
      (uniformLocalRing g d) (Iso.refl _)).mapDerivedCategoryFactors.hom.app P)]
    erw [← NatTrans.naturality]
    rw [uniformConstantEvaluation_hom_app_Q]
    erw [uniformConstantEvaluation_hom_app_Q]
    rw [Functor.map_comp]
    simp only [Category.assoc]
    erw [← (uniformPullEvaluation g d n).hom.naturality_assoc]
    erw [uniformPullEvaluation_hom_app_Q g d n
      (((uniformConstantTower X (pbcAdicCompletion X d)).mapHomologicalComplex (.up ℤ)).obj P)]
    simp only [Functor.comp_map, ← Functor.map_comp_assoc]
    rw [uniformPullConstIso_hom_app_Q]
    simp only [Functor.map_comp, Category.assoc]
    erw [Functor.mapDerivedCategoryFactors_hom_naturality]
    have ht : (((CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y (uniformLocalRing g d))).obj
        (op n)).mapHomologicalComplex (.up ℤ)).map ((NatTrans.mapHomologicalComplex
          (uniformPullConstStrictIso g d).hom (.up ℤ)).app P) = 𝟙 _ := by
      ext
      simp [uniformPullConstStrictIso]
    rw [ht, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    rfl
  have h := congrArg (fun τ ↦ τ.app K) key
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
  rw [← cancel_epi ((uniformConstantEvaluation Y (uniformLocalRing g d) n).hom.app _),
    Iso.hom_inv_id_app_assoc, ← h]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- The base change comparison is compatible with the derived-limit projections. -/
theorem uniformPullRlimComparison_projection
    (N : DerivedCategory (pbcTowers X (pbcAdicCompletion X d))) (n : ℕ) :
    (uniformPullRlimComparison g d).app N ≫
        uniformTowerProjection Y (uniformLocalRing g d) ((uniformTowerPull g d).obj N) n =
      (adicTowerPullback g (pbcAdicCompletion X d)).map
          (uniformTowerProjection X (pbcAdicCompletion X d) N n) ≫
        (uniformPullEvaluation g d n).inv.app N := by
  simp only [uniformPullRlimComparison, mateEquiv, Equiv.coe_fn_mk, NatTrans.comp_app,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.leftUnitor_hom_app, Category.id_comp, Category.assoc]
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  erw [uniformTowerProjection_naturality, uniformTowerProjection_naturality_assoc]
  rw [← Category.assoc]
  erw [unit_comp_uniformTowerProjection]
  erw [uniformPullConstIso_evaluation_assoc]
  dsimp only [uniformTowerProjection]
  rw [Functor.map_comp, Category.assoc]
  congr 1
  exact ((uniformPullEvaluation g d n).inv.naturality _).symm

/-- Countable products of module sheaves on the small pro-étale site are exact. -/
theorem pbcModules_hasExactLimitsOfShape_discrete_nat (T : Scheme.{u})
    (R : Sheaf (ProEt.topology T) CommRingCat.{u + 1}) :
    HasExactLimitsOfShape (Discrete ℕ) (pbcModules T R) := by
  let : HasSheafify (ProEt.topology T) AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbSheafify.{u, 0} T
  let : (ProEt.topology T).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbLocallyBijective.{u, 0} T
  have : (lim (J := Discrete ℕ) (C := pbcModules T R)).PreservesEpimorphisms :=
    { preserves := by
        intro F G f hf
        have h := (ProEt.countableProducts_exact.{u, u, 0} T R).2.2 ℕ (fun n ↦ F.obj ⟨n⟩)
          (fun n ↦ G.obj ⟨n⟩) (fun n ↦ f.app ⟨n⟩) (fun n ↦ inferInstance)
        have he : lim.map f = (Pi.isoLimit _).inv ≫
            Limits.Pi.map (fun n ↦ f.app ⟨n⟩) ≫ (Pi.isoLimit _).hom := by
          apply limit.hom_ext
          intro ⟨n⟩
          simp
        rw [he]
        infer_instance }
  exact hasExactLimitsOfShape_of_preservesEpi (pbcModules T R) (Discrete ℕ)

/-- If inverse image preserves limits of towers, it commutes with derived limits. -/
theorem uniformPullRlimComparison_isIso_of_preservesLimitsOfShape
    [PreservesLimitsOfShape ℕᵒᵖ (proEtaleSheafInverseImage g AddCommGrpCat.{u + 1})]
    (N : DerivedCategory (pbcTowers X (pbcAdicCompletion X d))) :
    IsIso ((uniformPullRlimComparison g d).app N) := by
  have := proEtaleRingModulePullback_preservesLimitsOfShape g (pbcAdicCompletion X d)
    (uniformLocalRing g d) (Iso.refl _) ℕᵒᵖ
  have := pbcModules_hasExactLimitsOfShape_discrete_nat Y (uniformLocalRing g d)
  exact ExactProductsRoos.isIso_derivedBaseChange_constLimAdj_app
    (proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d) (Iso.refl _))
    (uniformPullConstStrictIso g d) (fun _ _ ↦ rfl) N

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

/-- The derived reduction tower is triangulated: it is computed on K-flat complexes, which
are closed under mapping cones. -/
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
    (Pretriangulated.isIso_app_shift_of_isIso _ _ _ (-q) h)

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
  sorry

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
    (_W : UniformAdicTowerData d M S) (n : ℕ) :
    IsIso (uniformReconstructionCounit d M n) := by
  refine isIso_of_stratum_sieves S ((pbcAdicRings X d).obj (op n)) _W.cover _W.covering _
    fun α U f hf ↦ ?_
  obtain ⟨E⟩ := uniformLocalEquipment_nonempty (U.hom ≫ S.immersion α) d M (_W.model α U f hf)
  have h₁ := pbcPullbackExtendIso_inv_app_comp_map_homEquiv_symm (U.hom ≫ S.immersion α)
    (pbcAdicProjection X d n) (uniformReconstructionLimit d M)
    (M.level n) (uniformTowerProjection X (pbcAdicCompletion X d) M.tower n ≫ (M.evaluation n).inv)
  have h₂ := congrArg ((pbcDerivedScalarAdjunction ((adicTowerInverseImage
    (U.hom ≫ S.immersion α)).map (pbcAdicProjection X d n))).homEquiv _ _).symm
      (uniformReconstructionIso_hom_unit d M S _W α U f hf E n)
  rw [Adjunction.homEquiv_naturality_left_symm, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm] at h₂
  erw [Adjunction.homEquiv_symm_unit] at h₂
  rw [← h₁] at h₂
  exact (isIso_comp_left_iff ((pbcPullbackExtendIso (U.hom ≫ S.immersion α)
    (pbcAdicProjection X d n)).inv.app (uniformReconstructionLimit d M)) _).1
      ((isIso_comp_right_iff _ ((_W.model α U f hf).identification n).hom).1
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
    (_W : UniformAdicTowerData d M S) (r : ℕ)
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
    have := uniformReconstructionCounit_isIso d M _W n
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
