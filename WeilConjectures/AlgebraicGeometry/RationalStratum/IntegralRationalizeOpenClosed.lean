/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalStratum.RationalStratumIntegralModelBasic
public import WeilConjectures.AlgebraicGeometry.FiniteLocallyClosedStratification
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import WeilConjectures.AlgebraicGeometry.Integral.IntegralUniformCoefficient
public import WeilConjectures.CategoryTheory.RingedSiteModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainTensorUniverses
public import WeilConjectures.Algebra.Homology.Site.SiteTensorFunctorialitySupplement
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
public import WeilConjectures.Mathlib.Algebra.Homology.Monoidal
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationOfUniverses
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import WeilConjectures.CategoryTheory.Scalar.ScalarLocalizationModuleColimit
import WeilConjectures.Algebra.Homology.ProperBaseChange.ExtensionTensorComparisonSupplement
import WeilConjectures.AlgebraicGeometry.Integral.IntegralStratifiedPerfectCharacterization
import all WeilConjectures.AlgebraicGeometry.ProEtale.Ringed.ProEtaleRingedOpenClosed
import WeilConjectures.AlgebraicGeometry.RationalStratum.ProEtaleChangeOfRingsLift
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsSquare
import WeilConjectures.CategoryTheory.ConstantModuleScalar.ConstantScalarCoordinates
import WeilConjectures.AlgebraicGeometry.ProEtale.Ringed.ProEtaleRingedFilteredColimits
import WeilConjectures.AlgebraicGeometry.LatticePullbackProof.ContinuousCoefficientPullbackIsoSupplement
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import WeilConjectures.AlgebraicGeometry.RationalStratum.IntegralLocalizationColimit

/-! # Rationalization commutes with closed direct image and open extension by zero

## Main statements

* `exists_isNormalizedClosedComparison`: rationalization commutes with direct image along a
  closed immersion, naturally and compatibly with all fractions `h / ϖⁿ`.
* `exists_isNormalizedOpenComparison`: rationalization commutes with extension by zero along a
  quasi-compact open immersion, naturally and compatibly with all fractions of the
  extension-by-zero generators.

## References

* Bhatt--Scholze, Lemma 6.8.2(2) and Remark 6.8.15
* Stacks Tags 03DI and 03DJ
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 2048

universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings
namespace AlgebraicGeometry.ProEtale.RationalStratum

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- The map on ordinary rationalizations is sheafification of `1 ⊗ f`. -/
def integralPieceLocalizationMap (T : Scheme.{u})
    {H K : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))}
    (f : H ⟶ K) : integralModelRationalize l E T H ⟶ integralModelRationalize l E T K :=
  SheafOfModules.changeOfRingsHom (integralLatticeCoefficientMap T l E) H f

/-- The separate closed comparison on all localization fractions. Closed direct image
is evaluated on the actual base change. -/
def IsNormalizedClosedComparison {V S : Scheme.{u}} (t : S ⟶ V)
    (N : SheafOfModules.{u + 1} (latticeModuleRing S (latticeCoefficientIntegers l E)))
    (d : integralModelRationalize l E V
        ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N) ≅
      (continuousModuleDirectImage t
        (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
          (integralModelRationalize l E S N)) : Prop :=
  ∀ (n : ℕ) (W : V.ProEt)
    (h : N.val.obj (op ((Scheme.proEtaleBaseChange t).obj W))),
    d.hom.val.app (op W)
      (tensorSection l E V ((continuousModuleDirectImage t
        (latticeCoefficientIntegers l E)).obj N) W ((uniformizer l E)⁻¹ ^ n) h) =
      tensorSection l E S N ((Scheme.proEtaleBaseChange t).obj W)
        ((uniformizer l E)⁻¹ ^ n) h

open Classical in
/-- The separate open comparison on every fraction of each presheaf extension generator. -/
def IsNormalizedOpenComparison {X : Scheme.{u}} (U : X.ProEt)
    (P : SheafOfModules.{u + 1}
      (latticeModuleRing U.left (latticeCoefficientIntegers l E)))
    (e : integralModelRationalize l E X
        ((continuousModuleExtensionByZero U (latticeCoefficientIntegers l E)).obj P) ≅
      (continuousModuleExtensionByZero U
        (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
          (integralModelRationalize l E U.left P)) : Prop :=
  ∀ (n : ℕ) (W : X.ProEt) (φ : W ⟶ U)
    (h : P.val.obj (op ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ)))),
    e.hom.val.app (op W)
      (tensorSection l E X
        ((continuousModuleExtensionByZero U (latticeCoefficientIntegers l E)).obj P) W
        ((uniformizer l E)⁻¹ ^ n)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (latticeModuleRing X (latticeCoefficientIntegers l E)).obj)).unit.app
            ((SheafOfModules.extensionByZeroPresheaf
              (latticeModuleRing X (latticeCoefficientIntegers l E)) U).obj
                ((openSliceModules U (latticeCoefficientIntegers l E)).obj P))).app
                  (op W) (DirectSum.of _ φ h))) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (latticeModuleRing X
          (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj)).unit.app
            ((SheafOfModules.extensionByZeroPresheaf
              (latticeModuleRing X (WithAbs (Padic.coefficientExtensionAbsoluteValue l E)))
                U).obj ((openSliceModules U
                  (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
                    (integralModelRationalize l E U.left P)))).app (op W)
                      (DirectSum.of _ φ (tensorSection l E U.left P
                        ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ))
                          ((uniformizer l E)⁻¹ ^ n) h))

open Classical in
/-- Extension by zero of a morphism acts on the generator indexed by a factorization through
the open by the morphism on the indexed section. -/
theorem extensionByZero_map_generator {X : Scheme.{u}} (U : X.ProEt)
    (A : Type u) [TopologicalSpace A] [CommRing A] [IsTopologicalRing A]
    {P Q : SheafOfModules.{u + 1} (latticeModuleRing U.left A)} (g : P ⟶ Q)
    (W : X.ProEt) (φ : W ⟶ U)
    (h : P.val.obj (op ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ)))) :
    ((continuousModuleExtensionByZero U A).map g).val.app (op W)
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (latticeModuleRing X A).obj)).unit.app
          ((SheafOfModules.extensionByZeroPresheaf (latticeModuleRing X A) U).obj
            ((openSliceModules U A).obj P))).app (op W) (DirectSum.of _ φ h)) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (latticeModuleRing X A).obj)).unit.app
          ((SheafOfModules.extensionByZeroPresheaf (latticeModuleRing X A) U).obj
            ((openSliceModules U A).obj Q))).app (op W)
              (DirectSum.of _ φ (g.val.app _ h)) := by
  have := congrArg (fun k ↦ k.app (op W) (DirectSum.of _ φ h))
    ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (latticeModuleRing X A).obj)).unit.naturality
      ((SheafOfModules.extensionByZeroPresheaf (latticeModuleRing X A) U).map
        ((openSliceModules U A).map g)))
  have key : ((SheafOfModules.extensionByZeroPresheaf (latticeModuleRing X A) U).map
      ((openSliceModules U A).map g)).app (op W) (DirectSum.of _ φ h) =
        DirectSum.of _ φ (g.val.app _ h) := by
    exact DFinsupp.mapRange_single (hf := fun _ ↦ map_zero _)
  rw [← key]
  exact this.symm

set_option hygiene false in
local notation "𝒪" => latticeCoefficientIntegers l E

set_option hygiene false in
local notation "𝒦" => WithAbs (Padic.coefficientExtensionAbsoluteValue l E)

set_option hygiene false in
/-- Restriction of scalars from rational to integral coefficients on `T`. -/
local notation "res" T => SheafOfModules.restrictScalars ((sheafCompose (Scheme.ProEt.topology T)
  (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map (integralLatticeCoefficientMap T l E))

section Closed

/-- The coefficient pullback of the continuous direct image, composed with the adjunction unit,
is precomposition with the base-change projection. -/
private theorem continuousCoefficientInverseImageMap_unit_apply {V S : Scheme.{u}}
    (t : S ⟶ V) (B : Type u) [TopologicalSpace B] [CommRing B] [IsTopologicalRing B]
    (W : V.ProEt) (r : (latticeCoefficientSheaf V B).obj.obj (op W)) :
    (continuousCoefficientInverseImageMap t B).hom.app
        (op ((Scheme.proEtaleBaseChange t).obj W))
      (((Scheme.proEtaleSheafAdjunction t CommRingCat.{u + 1}).unit.app
        (latticeCoefficientSheaf V B)).hom.app (op W) r) =
      continuousCoefficientDirectImageApp t B (op W) r := by
  have h := ((Scheme.proEtaleSheafAdjunction t CommRingCat.{u + 1}).homEquiv _ _).apply_symm_apply
    (continuousCoefficientDirectImageMap t B)
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun φ ↦ φ.hom.app (op W) r) h

/-- A coefficient acts on the continuous direct image through its pullback along the
base-change projection. -/
private theorem continuousModuleDirectImage_smul {V S : Scheme.{u}} (t : S ⟶ V)
    (B : Type u) [TopologicalSpace B] [CommRing B] [IsTopologicalRing B]
    (N : SheafOfModules.{u + 1} (latticeModuleRing S B)) (W : V.ProEt)
    (r : (latticeCoefficientSheaf V B).obj.obj (op W))
    (x : N.val.obj (op ((Scheme.proEtaleBaseChange t).obj W))) :
    @HSMul.hSMul _ (((continuousModuleDirectImage t B).obj N).val.obj (op W)) _ instHSMul r x =
      @HSMul.hSMul ((latticeCoefficientSheaf S B).obj.obj
        (op ((Scheme.proEtaleBaseChange t).obj W))) (N.val.obj _) _ instHSMul
        (continuousCoefficientDirectImageApp t B (op W) r) x := by
  rw [← continuousCoefficientInverseImageMap_unit_apply]
  rfl

/-- The identity of sections, from the integral direct image of a restriction of scalars to the
restriction of scalars of the rational direct image. -/
private def directImageRestrictScalarsHom {V S : Scheme.{u}} (t : S ⟶ V)
    (Q : SheafOfModules.{u + 1} (latticeModuleRing S 𝒦)) :
    (continuousModuleDirectImage t 𝒪).obj ((res S).obj Q) ⟶
      (res V).obj ((continuousModuleDirectImage t 𝒦).obj Q) where
  val := PresheafOfModules.homMk (𝟙 _) (fun W r x ↦ by
    have h1 := continuousModuleDirectImage_smul t 𝒪 ((res S).obj Q) W.unop r x
    have h2 := continuousModuleDirectImage_smul t 𝒦 Q W.unop
      ((integralLatticeCoefficientMap V l E).hom.app W r) x
    exact h1.trans h2.symm)

/-- The identity of sections, from the restriction of scalars of the rational direct image to
the integral direct image of a restriction of scalars. -/
private def directImageRestrictScalarsInv {V S : Scheme.{u}} (t : S ⟶ V)
    (Q : SheafOfModules.{u + 1} (latticeModuleRing S 𝒦)) :
    (res V).obj ((continuousModuleDirectImage t 𝒦).obj Q) ⟶
      (continuousModuleDirectImage t 𝒪).obj ((res S).obj Q) where
  val := PresheafOfModules.homMk (𝟙 _) (fun W r x ↦ by
    have h1 := continuousModuleDirectImage_smul t 𝒪 ((res S).obj Q) W.unop r x
    have h2 := continuousModuleDirectImage_smul t 𝒦 Q W.unop
      ((integralLatticeCoefficientMap V l E).hom.app W r) x
    exact h2.trans h1.symm)

/-- The integral direct image of a restriction of scalars is the restriction of scalars of the
rational direct image, by the identity on sections. -/
private def directImageRestrictScalarsIso {V S : Scheme.{u}} (t : S ⟶ V)
    (Q : SheafOfModules.{u + 1} (latticeModuleRing S 𝒦)) :
    (continuousModuleDirectImage t 𝒪).obj ((res S).obj Q) ≅
      (res V).obj ((continuousModuleDirectImage t 𝒦).obj Q) where
  hom := directImageRestrictScalarsHom l E t Q
  inv := directImageRestrictScalarsInv l E t Q
  hom_inv_id := by
    ext
    rfl
  inv_hom_id := by
    ext
    rfl

/-- The integral map from the direct image to the direct image of the rationalization,
`h ↦ 1 ⊗ h` on sections. -/
private def closedComparisonSeed {V S : Scheme.{u}} (t : S ⟶ V)
    (N : SheafOfModules.{u + 1} (latticeModuleRing S 𝒪)) :
    (continuousModuleDirectImage t 𝒪).obj N ⟶
      (res V).obj ((continuousModuleDirectImage t 𝒦).obj (integralModelRationalize l E S N)) :=
  (continuousModuleDirectImage t 𝒪).map
      (changeOfRingsUnit (integralLatticeCoefficientMap S l E) N) ≫
    (directImageRestrictScalarsIso l E t (integralModelRationalize l E S N)).hom

/-- The comparison from the rationalized direct image to the direct image of the
rationalization, extending `h ↦ 1 ⊗ h` linearly. -/
private def closedComparison {V S : Scheme.{u}} (t : S ⟶ V)
    (N : SheafOfModules.{u + 1} (latticeModuleRing S 𝒪)) :
    integralModelRationalize l E V ((continuousModuleDirectImage t 𝒪).obj N) ⟶
      (continuousModuleDirectImage t 𝒦).obj (integralModelRationalize l E S N) :=
  changeOfRingsLift (integralLatticeCoefficientMap V l E) (closedComparisonSeed l E t N)

/-- The closed comparison is fixed on all pure tensors with constant coefficients. -/
private theorem closedComparison_tensorSection {V S : Scheme.{u}} (t : S ⟶ V)
    (N : SheafOfModules.{u + 1} (latticeModuleRing S 𝒪)) (W : V.ProEt) (a : 𝒦)
    (h : N.val.obj (op ((Scheme.proEtaleBaseChange t).obj W))) :
    (closedComparison l E t N).val.app (op W)
      (tensorSection l E V ((continuousModuleDirectImage t 𝒪).obj N) W a h) =
      tensorSection l E S N ((Scheme.proEtaleBaseChange t).obj W) a h := by
  refine (changeOfRingsLift_apply (integralLatticeCoefficientMap V l E)
    (closedComparisonSeed l E t N) (op W) (ULift.up (ContinuousMap.const W.left a)) h).trans ?_
  refine (continuousModuleDirectImage_smul t 𝒦 (integralModelRationalize l E S N) W
    (ULift.up (ContinuousMap.const W.left a))
    ((changeOfRingsUnit (integralLatticeCoefficientMap S l E) N).val.app _ h)).trans ?_
  rw [changeOfRingsUnit_apply]
  erw [← map_smul, ModuleCat.ExtendScalars.smul_tmul, mul_one]
  rfl

/-- The closed comparison is natural in the integral module. -/
private theorem closedComparison_naturality {V S : Scheme.{u}} (t : S ⟶ V)
    {N N' : SheafOfModules.{u + 1} (latticeModuleRing S 𝒪)} (f : N ⟶ N') :
    integralPieceLocalizationMap l E V ((continuousModuleDirectImage t 𝒪).map f) ≫
        closedComparison l E t N' =
      closedComparison l E t N ≫
        (continuousModuleDirectImage t 𝒦).map (integralPieceLocalizationMap l E S f) := by
  refine changeOfRings_hom_ext (integralLatticeCoefficientMap V l E) (fun W m ↦ ?_)
  have h1 := changeOfRingsHom_apply (integralLatticeCoefficientMap V l E)
    ((continuousModuleDirectImage t 𝒪).map f) W 1 m
  have h2 := changeOfRingsLift_apply (integralLatticeCoefficientMap V l E)
    (closedComparisonSeed l E t N') W 1 (((continuousModuleDirectImage t 𝒪).map f).val.app W m)
  have h3 := changeOfRingsLift_apply (integralLatticeCoefficientMap V l E)
    (closedComparisonSeed l E t N) W 1 m
  have h4 := changeOfRingsHom_apply (integralLatticeCoefficientMap S l E) f
    (op ((Scheme.proEtaleBaseChange t).obj W.unop)) 1 m
  refine (congrArg ((closedComparison l E t N').val.app W) h1).trans (h2.trans ?_)
  refine Eq.trans ?_ (congrArg
    (((continuousModuleDirectImage t 𝒦).map (integralPieceLocalizationMap l E S f)).val.app W)
    h3).symm
  rw [one_smul, one_smul]
  exact h4.symm

/-- The integral continuous direct image along a closed immersion into a Noetherian scheme
preserves sequential colimits. -/
private theorem continuousModuleDirectImage_preservesColimitsOfShape {V S : Scheme.{u}}
    [IsNoetherian V] (t : S ⟶ V) [IsClosedImmersion t] :
    PreservesColimitsOfShape ℕ (continuousModuleDirectImage t 𝒪) := by
  have : IsUltrametricDist 𝒦 :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (by
      intro x y
      exact isNonarchimedean_spectralNorm (K := ℚ_[l]) (L := E) x.ofAbs y.ofAbs)
  have : IsIso (continuousCoefficientInverseImageMap t 𝒪) :=
    LatticePullbackProof.continuousCoefficientInverseImageMap_isIso t 𝒪
  have : (SheafOfModules.restrictScalars ((sheafCompose (Scheme.ProEt.topology S)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
        (continuousCoefficientInverseImageMap t 𝒪))).IsEquivalence :=
    SheafOfModules.restrictScalars_isEquivalence_of_isIso _
  have : IsFiltered (AsSmall.{u + 1} ℕ) := IsFiltered.of_equivalence AsSmall.equiv
  have : PreservesColimitsOfShape (AsSmall.{u + 1} ℕ)
      (Scheme.proEtaleRingedDirectImage t (latticeCoefficientSheaf V 𝒪)) :=
    Scheme.proEtale_ringed_filtered_colimits t _ (AsSmall.{u + 1} ℕ)
  have : PreservesColimitsOfShape ℕ
      (Scheme.proEtaleRingedDirectImage t (latticeCoefficientSheaf V 𝒪)) :=
    preservesColimitsOfShape_of_equiv AsSmall.equiv.symm _
  exact inferInstanceAs (PreservesColimitsOfShape ℕ (_ ⋙ _))

/-- The closed comparison is an isomorphism: after restriction of scalars both sides are the
sequential colimit of multiplication by the uniformizer on the direct image, with the same
legs. -/
private theorem closedComparison_isIso {V S : Scheme.{u}} [IsNoetherian V] (t : S ⟶ V)
    [IsClosedImmersion t] (N : SheafOfModules.{u + 1} (latticeModuleRing S 𝒪)) :
    IsIso (closedComparison l E t N) := by
  have := continuousModuleDirectImage_preservesColimitsOfShape l E t
  obtain ⟨s, hs, c, b, ⟨hc⟩, hleg⟩ := hasNormalizedIntegralLocalization l E S N
  obtain ⟨s', hs', c', b', ⟨hc'⟩, hleg'⟩ :=
    hasNormalizedIntegralLocalization l E V ((continuousModuleDirectImage t 𝒪).obj N)
  obtain rfl : s' = (continuousModuleDirectImage t 𝒪).map s := by
    ext W h
    rw [hs']
    exact (continuousModuleDirectImage_smul t 𝒪 N W.unop _ h).trans (hs _ h).symm
  have := isIso_of_sequential_colimit_legs (continuousModuleDirectImage t 𝒪) hc hc'
    (b'.hom ≫ (res V).map (closedComparison l E t N))
    ((continuousModuleDirectImage t 𝒪).mapIso b ≪≫
      directImageRestrictScalarsIso l E t (integralModelRationalize l E S N)) (fun n ↦ by
        ext W h
        exact (congrArg ((closedComparison l E t N).val.app W) (hleg' n W.unop h)).trans
          ((closedComparison_tensorSection l E t N W.unop _ h).trans (hleg n _ h).symm))
  have : IsIso ((res V).map (closedComparison l E t N)) := IsIso.of_isIso_comp_left b'.hom _
  exact isIso_of_isIso_restrictScalars ((sheafCompose (Scheme.ProEt.topology V)
    (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map (integralLatticeCoefficientMap V l E)) _

end Closed

/-- Ordinary rationalization commutes with direct image along a closed immersion on
constructible integral module sheaves, through comparisons that are natural and fixed on
all localization fractions. -/
theorem exists_isNormalizedClosedComparison {V S : Scheme.{u}}
    [IsNoetherian V] [IsNoetherian S] (t : S ⟶ V) [IsClosedImmersion t] :
    ∃ d : ∀ (N : SheafOfModules.{u + 1}
          (latticeModuleRing S (latticeCoefficientIntegers l E)))
        (_hN : IsContinuousConstructible S (latticeCoefficientIntegers l E) N),
          integralModelRationalize l E V
            ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N) ≅
          (continuousModuleDirectImage t
            (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
              (integralModelRationalize l E S N),
      (∀ N hN, IsNormalizedClosedComparison l E t N (d N hN)) ∧
      ∀ N N' hN hN' (f : N ⟶ N'),
        integralPieceLocalizationMap l E V
            ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).map f) ≫
            (d N' hN').hom =
          (d N hN).hom ≫
            (continuousModuleDirectImage t
              (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).map
                (integralPieceLocalizationMap l E S f) := by
  exact ⟨fun N _ ↦ @asIso _ _ _ _ (closedComparison l E t N) (closedComparison_isIso l E t N),
    fun N _ n W h ↦ closedComparison_tensorSection l E t N W _ h,
    fun N N' _ _ f ↦ closedComparison_naturality l E t f⟩

section Open

/-- The extension-by-zero presheaf before sheafification. -/
private abbrev extensionPresheaf {X : Scheme.{u}} (U : X.ProEt) (A : Type u)
    [TopologicalSpace A] [CommRing A] [IsTopologicalRing A]
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left A)) :=
  (SheafOfModules.extensionByZeroPresheaf (latticeModuleRing X A) U).obj
    ((openSliceModules U A).obj P)

/-- The sheafification unit of the extension-by-zero presheaf. -/
private abbrev extensionUnit {X : Scheme.{u}} (U : X.ProEt) (A : Type u)
    [TopologicalSpace A] [CommRing A] [IsTopologicalRing A]
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left A)) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (latticeModuleRing X A).obj)).unit.app
    (extensionPresheaf U A P)

open Classical in
/-- An integral coefficient acts on the rational extension-by-zero presheaf through its rational
image. -/
private theorem extensionPresheaf_smul {X : Scheme.{u}} (U : X.ProEt)
    (Q : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒦)) (W : X.ProEtᵒᵖ)
    (r : (latticeCoefficientSheaf X 𝒪).obj.obj W) (x : (extensionPresheaf U 𝒦 Q).obj W) :
    @HSMul.hSMul _ ((extensionPresheaf U 𝒪 ((res U.left).obj Q)).obj W) _ instHSMul r x =
      @HSMul.hSMul _ ((extensionPresheaf U 𝒦 Q).obj W) _ instHSMul
        ((integralLatticeCoefficientMap X l E).hom.app W r) x :=
  DFinsupp.ext (fun _ ↦ rfl)

/-- The rational sheafification unit, viewed as an integral map out of the integral
extension-by-zero presheaf of a restriction of scalars. -/
private def extensionRestrictScalarsPresheafHom {X : Scheme.{u}} (U : X.ProEt)
    (Q : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒦)) :
    extensionPresheaf U 𝒪 ((res U.left).obj Q) ⟶
      (PresheafOfModules.restrictScalars (𝟙 (latticeModuleRing X 𝒪).obj)).obj
        ((SheafOfModules.forget _).obj
          ((res X).obj ((continuousModuleExtensionByZero U 𝒦).obj Q))) :=
  PresheafOfModules.homMk
    ((PresheafOfModules.toPresheaf (latticeModuleRing X 𝒦).obj).map (extensionUnit U 𝒦 Q))
    (fun W r x ↦ (congrArg ((extensionUnit U 𝒦 Q).app W)
      (extensionPresheaf_smul l E U Q W r x)).trans
      (((extensionUnit U 𝒦 Q).app W).hom.map_smul _ x))

/-- Integral extension by zero of a restriction of scalars maps to the restriction of scalars
of the rational extension by zero, by the identity on generators. -/
private def extensionRestrictScalarsHom {X : Scheme.{u}} (U : X.ProEt)
    (Q : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒦)) :
    (continuousModuleExtensionByZero U 𝒪).obj ((res U.left).obj Q) ⟶
      (res X).obj ((continuousModuleExtensionByZero U 𝒦).obj Q) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 (latticeModuleRing X 𝒪).obj)).symm
    (extensionRestrictScalarsPresheafHom l E U Q)

/-- The comparison `extensionRestrictScalarsHom` is the identity on unit classes. -/
private theorem extensionRestrictScalarsHom_unit {X : Scheme.{u}} (U : X.ProEt)
    (Q : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒦)) (W : X.ProEtᵒᵖ)
    (y : (extensionPresheaf U 𝒦 Q).obj W) :
    (extensionRestrictScalarsHom l E U Q).val.app W
        ((extensionUnit U 𝒪 ((res U.left).obj Q)).app W y) =
      (extensionUnit U 𝒦 Q).app W y :=
  congrArg (fun g ↦ g.app W y)
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 (latticeModuleRing X 𝒪).obj)).apply_symm_apply
      (extensionRestrictScalarsPresheafHom l E U Q))

/-- The comparison `extensionRestrictScalarsHom` is an isomorphism, since both sides are
sheafifications of the same abelian presheaf. -/
private theorem extensionRestrictScalarsHom_isIso {X : Scheme.{u}} (U : X.ProEt)
    (Q : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒦)) :
    IsIso (extensionRestrictScalarsHom l E U Q) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf _), extensionRestrictScalarsHom,
    PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  have h : (PresheafOfModules.toPresheaf (latticeModuleRing X 𝒪).obj).map
      (extensionRestrictScalarsPresheafHom l E U Q) =
        (CategoryTheory.sheafificationAdjunction (Scheme.ProEt.topology X)
          AddCommGrpCat.{u + 1}).unit.app (extensionPresheaf U 𝒦 Q).presheaf := rfl
  rw [h, ← Adjunction.homEquiv_id]
  erw [Equiv.symm_apply_apply]
  exact IsIso.id _

/-- The integral map from the extension by zero to the extension by zero of the
rationalization, `h ↦ 1 ⊗ h` on generators. -/
private def openComparisonSeed {X : Scheme.{u}} (U : X.ProEt)
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒪)) :
    (continuousModuleExtensionByZero U 𝒪).obj P ⟶
      (res X).obj ((continuousModuleExtensionByZero U 𝒦).obj
        (integralModelRationalize l E U.left P)) :=
  (continuousModuleExtensionByZero U 𝒪).map
      (changeOfRingsUnit (integralLatticeCoefficientMap U.left l E) P) ≫
    extensionRestrictScalarsHom l E U (integralModelRationalize l E U.left P)

/-- The comparison from the rationalized extension by zero to the extension by zero of the
rationalization, extending `h ↦ 1 ⊗ h` linearly. -/
private def openComparison {X : Scheme.{u}} (U : X.ProEt)
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒪)) :
    integralModelRationalize l E X ((continuousModuleExtensionByZero U 𝒪).obj P) ⟶
      (continuousModuleExtensionByZero U 𝒦).obj (integralModelRationalize l E U.left P) :=
  changeOfRingsLift (integralLatticeCoefficientMap X l E) (openComparisonSeed l E U P)

open Classical in
/-- The seed of the open comparison on generators. -/
private theorem openComparisonSeed_generator {X : Scheme.{u}} (U : X.ProEt)
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒪)) (W : X.ProEt) (φ : W ⟶ U)
    (h : P.val.obj (op ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ)))) :
    (openComparisonSeed l E U P).val.app (op W)
        ((extensionUnit U 𝒪 P).app (op W) (DirectSum.of _ φ h)) =
      (extensionUnit U 𝒦 (integralModelRationalize l E U.left P)).app (op W)
        (DirectSum.of _ φ
          ((changeOfRingsUnit (integralLatticeCoefficientMap U.left l E) P).val.app _ h)) := by
  refine (congrArg (extensionRestrictScalarsHom l E U (integralModelRationalize l E U.left P)
    |>.val.app (op W)) (extensionByZero_map_generator U 𝒪
      (changeOfRingsUnit (integralLatticeCoefficientMap U.left l E) P) W φ h)).trans ?_
  exact extensionRestrictScalarsHom_unit l E U _ (op W) _

open Classical in
/-- The open comparison sends `a ⊗ [φ, h]` to `[φ, a ⊗ h]`. -/
private theorem openComparison_generator {X : Scheme.{u}} (U : X.ProEt)
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒪)) (W : X.ProEt) (φ : W ⟶ U)
    (a : 𝒦) (h : P.val.obj (op ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ)))) :
    (openComparison l E U P).val.app (op W)
      (tensorSection l E X ((continuousModuleExtensionByZero U 𝒪).obj P) W a
        ((extensionUnit U 𝒪 P).app (op W) (DirectSum.of _ φ h))) =
      (extensionUnit U 𝒦 (integralModelRationalize l E U.left P)).app (op W)
        (DirectSum.of _ φ (tensorSection l E U.left P
          ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ)) a h)) := by
  refine (changeOfRingsLift_apply (integralLatticeCoefficientMap X l E)
    (openComparisonSeed l E U P) (op W) (ULift.up (ContinuousMap.const W.left a)) _).trans ?_
  rw [openComparisonSeed_generator]
  erw [← map_smul, ← DirectSum.of_smul]
  refine congrArg (fun z ↦ (extensionUnit U 𝒦 (integralModelRationalize l E U.left P)).app
    (op W) (DirectSum.of _ φ z)) ?_
  rw [changeOfRingsUnit_apply]
  erw [← map_smul, ModuleCat.ExtendScalars.smul_tmul, mul_one]
  rfl

open Classical in
/-- Two morphisms out of an extension by zero agree once they agree on all generators. -/
private theorem extensionByZero_hom_ext {X : Scheme.{u}} (U : X.ProEt) (A : Type u)
    [TopologicalSpace A] [CommRing A] [IsTopologicalRing A]
    {P : SheafOfModules.{u + 1} (latticeModuleRing U.left A)}
    {G : SheafOfModules.{u + 1} (latticeModuleRing X A)}
    {f g : (continuousModuleExtensionByZero U A).obj P ⟶ G}
    (h : ∀ (W : X.ProEt) (φ : W ⟶ U)
      (x : P.val.obj (op ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ)))),
      f.val.app (op W) ((extensionUnit U A P).app (op W) (DirectSum.of _ φ x)) =
        g.val.app (op W) ((extensionUnit U A P).app (op W) (DirectSum.of _ φ x))) :
    f = g := by
  refine PresheafOfModules.sheafification_hom_ext (𝟙 _) _ _ (fun W x ↦ ?_)
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of φ y => exact h W.unop φ y
  | add x y hx hy => simp only [map_add, hx, hy]

open Classical in
/-- The seed of the open comparison is natural in the integral module. -/
private theorem openComparisonSeed_naturality {X : Scheme.{u}} (U : X.ProEt)
    {P P' : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒪)} (g : P ⟶ P') :
    (continuousModuleExtensionByZero U 𝒪).map g ≫ openComparisonSeed l E U P' =
      openComparisonSeed l E U P ≫ (res X).map ((continuousModuleExtensionByZero U 𝒦).map
        (integralPieceLocalizationMap l E U.left g)) := by
  refine extensionByZero_hom_ext U 𝒪 (fun W φ x ↦ ?_)
  refine (congrArg ((openComparisonSeed l E U P').val.app (op W))
    (extensionByZero_map_generator U 𝒪 g W φ x)).trans ?_
  refine ((openComparisonSeed_generator l E U P' W φ _).trans ?_).trans (congrArg
    (((continuousModuleExtensionByZero U 𝒦).map
      (integralPieceLocalizationMap l E U.left g)).val.app (op W))
    (openComparisonSeed_generator l E U P W φ x)).symm
  refine Eq.trans ?_ (extensionByZero_map_generator U 𝒦
    (integralPieceLocalizationMap l E U.left g) W φ _).symm
  exact congrArg (fun z ↦ (extensionUnit U 𝒦 (integralModelRationalize l E U.left P')).app
    (op W) (DirectSum.of _ φ z))
    (changeOfRingsHom_apply (integralLatticeCoefficientMap U.left l E) g _ 1 x).symm

/-- The open comparison is natural in the integral module. -/
private theorem openComparison_naturality {X : Scheme.{u}} (U : X.ProEt)
    {P P' : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒪)} (g : P ⟶ P') :
    integralPieceLocalizationMap l E X ((continuousModuleExtensionByZero U 𝒪).map g) ≫
        openComparison l E U P' =
      openComparison l E U P ≫ (continuousModuleExtensionByZero U 𝒦).map
        (integralPieceLocalizationMap l E U.left g) := by
  refine changeOfRings_hom_ext (integralLatticeCoefficientMap X l E) (fun W m ↦ ?_)
  have h1 := changeOfRingsHom_apply (integralLatticeCoefficientMap X l E)
    ((continuousModuleExtensionByZero U 𝒪).map g) W 1 m
  have h2 := changeOfRingsLift_apply (integralLatticeCoefficientMap X l E)
    (openComparisonSeed l E U P') W 1 (((continuousModuleExtensionByZero U 𝒪).map g).val.app W m)
  have h3 := changeOfRingsLift_apply (integralLatticeCoefficientMap X l E)
    (openComparisonSeed l E U P) W 1 m
  have h4 := congrArg (fun q ↦ q.val.app W m) (openComparisonSeed_naturality l E U g)
  refine (congrArg ((openComparison l E U P').val.app W) h1).trans (h2.trans ?_)
  refine Eq.trans ?_ (congrArg (((continuousModuleExtensionByZero U 𝒦).map
    (integralPieceLocalizationMap l E U.left g)).val.app W) h3).symm
  rw [one_smul, one_smul]
  exact h4

/-- The slice transport of continuous-coefficient modules is an equivalence. -/
private theorem openSliceModules_isEquivalence {X : Scheme.{u}} (U : X.ProEt) (A : Type u)
    [TopologicalSpace A] [CommRing A] [IsTopologicalRing A] :
    (openSliceModules U A).IsEquivalence := by
  let := Scheme.ProEt.sliceDense X U
  let : (Scheme.ProEt.sliceEquiv X U).functor.IsContinuous
      ((Scheme.ProEt.topology X).over U) (Scheme.ProEt.topology U.left) := inferInstance
  exact (SheafOfModules.pushforwardPushforwardEquivalence (Scheme.ProEt.sliceEquiv X U)
    ⟨{ app := fun _ ↦ 𝟙 _
       naturality := fun _ _ _ ↦ rfl }⟩
    ⟨{ app := fun _ ↦ 𝟙 _
       naturality := fun _ _ _ ↦ rfl }⟩
    (by
      ext V : 2
      exact ((latticeModuleRing U.left A).obj.map_id V).trans rfl)
    (by
      ext V : 2
      exact (((latticeModuleRing X A).over U).obj.map_id V).trans rfl)
    ).isEquivalence_functor

/-- Extension by zero with continuous coefficients preserves all colimits. -/
private theorem continuousModuleExtensionByZero_preservesColimitsOfShape {X : Scheme.{u}}
    (U : X.ProEt) (A : Type u) [TopologicalSpace A] [CommRing A] [IsTopologicalRing A] :
    PreservesColimitsOfShape ℕ (continuousModuleExtensionByZero U A) := by
  have := openSliceModules_isEquivalence U A
  have : PreservesColimitsOfSize.{0, 0}
      (Scheme.proEtaleRingedExtensionByZero U (latticeCoefficientSheaf X A)) :=
    Adjunction.leftAdjoint_preservesColimits (SheafOfModules.extensionSheafAdjunction
      (Scheme.proEtaleModuleCoefficients (latticeCoefficientSheaf X A)) U)
  exact inferInstanceAs (PreservesColimitsOfShape ℕ (_ ⋙ _))

open Classical in
/-- The open comparison is an isomorphism: after restriction of scalars both sides are the
sequential colimit of multiplication by the uniformizer on the extension by zero, with the
same legs. -/
private theorem openComparison_isIso {X : Scheme.{u}} (U : X.ProEt)
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left 𝒪)) :
    IsIso (openComparison l E U P) := by
  have := continuousModuleExtensionByZero_preservesColimitsOfShape U 𝒪
  obtain ⟨s, hs, c, b, ⟨hc⟩, hleg⟩ := hasNormalizedIntegralLocalization l E U.left P
  obtain ⟨s', hs', c', b', ⟨hc'⟩, hleg'⟩ :=
    hasNormalizedIntegralLocalization l E X ((continuousModuleExtensionByZero U 𝒪).obj P)
  obtain rfl : s' = (continuousModuleExtensionByZero U 𝒪).map s := by
    refine extensionByZero_hom_ext U 𝒪 (fun W φ x ↦ ?_)
    rw [hs', extensionByZero_map_generator, hs]
    erw [← map_smul, ← DirectSum.of_smul]
    rfl
  have := isIso_of_sequential_colimit_legs (continuousModuleExtensionByZero U 𝒪) hc hc'
    (b'.hom ≫ (res X).map (openComparison l E U P))
    ((continuousModuleExtensionByZero U 𝒪).mapIso b ≪≫
      @asIso _ _ _ _ (extensionRestrictScalarsHom l E U (integralModelRationalize l E U.left P))
        (extensionRestrictScalarsHom_isIso l E U _)) (fun n ↦ by
          refine extensionByZero_hom_ext U 𝒪 (fun W φ x ↦ ?_)
          rw [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, ← Functor.map_comp_assoc]
          refine (congrArg ((openComparison l E U P).val.app (op W)) (hleg' n W _)).trans ?_
          refine (openComparison_generator l E U P W φ _ x).trans ?_
          rw [← hleg n]
          refine Eq.trans ?_ (congrArg ((extensionRestrictScalarsHom l E U
            (integralModelRationalize l E U.left P)).val.app (op W))
            (extensionByZero_map_generator U 𝒪 (c.ι.app n ≫ b.hom) W φ x)).symm
          exact (extensionRestrictScalarsHom_unit l E U _ (op W) _).symm)
  have : IsIso ((res X).map (openComparison l E U P)) := IsIso.of_isIso_comp_left b'.hom _
  exact isIso_of_isIso_restrictScalars ((sheafCompose (Scheme.ProEt.topology X)
    (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map (integralLatticeCoefficientMap X l E)) _

end Open

/-- Ordinary rationalization commutes with extension by zero along a quasi-compact open
immersion on constructible integral module sheaves, through comparisons that are natural and
fixed on all fractions of the extension-by-zero generators. -/
theorem exists_isNormalizedOpenComparison {X : Scheme.{u}}
    [IsNoetherian X] (U : X.ProEt) [IsOpenImmersion U.hom] [QuasiCompact U.hom]
    [IsNoetherian U.left] :
    ∃ e : ∀ (P : SheafOfModules.{u + 1}
          (latticeModuleRing U.left (latticeCoefficientIntegers l E)))
        (_hP : IsContinuousConstructible U.left (latticeCoefficientIntegers l E) P),
          integralModelRationalize l E X
            ((continuousModuleExtensionByZero U (latticeCoefficientIntegers l E)).obj P) ≅
          (continuousModuleExtensionByZero U
            (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
              (integralModelRationalize l E U.left P),
      (∀ P hP, IsNormalizedOpenComparison l E U P (e P hP)) ∧
      ∀ P P' hP hP' (g : P ⟶ P'),
        integralPieceLocalizationMap l E X
            ((continuousModuleExtensionByZero U (latticeCoefficientIntegers l E)).map g) ≫
            (e P' hP').hom =
          (e P hP).hom ≫
            (continuousModuleExtensionByZero U
              (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).map
                (integralPieceLocalizationMap l E U.left g) := by
  exact ⟨fun P _ ↦ @asIso _ _ _ _ (openComparison l E U P) (openComparison_isIso l E U P),
    fun P _ n W φ h ↦ openComparison_generator l E U P W φ _ h,
    fun P P' _ _ g ↦ openComparison_naturality l E U g⟩

end AlgebraicGeometry.ProEtale.RationalStratum
