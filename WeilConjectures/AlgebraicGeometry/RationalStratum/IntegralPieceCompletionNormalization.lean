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
import WeilConjectures.AlgebraicGeometry.Continuous.ContinuousCoefficientImmersionRestriction
import WeilConjectures.AlgebraicGeometry.ProEtale.Ringed.ProEtaleRingedOpenClosed
import WeilConjectures.AlgebraicGeometry.RationalStratum.IntegralCompletedModel

/-! # Completion and normalized rationalization of integral open/closed pieces

The completed-membership predicate and pure-tensor and open/closed generators are
reused from `RationalStratumIntegralModelBasic`. All comparison maps below are fixed on
fractions, including the separate open and closed maps.

## Main statements

* `hasNormalizedIntegralLocalization`: rationalization is the sequential colimit of
  multiplication by the uniformizer.
* `isContinuousConstructible_continuousModuleDirectImage`,
  `isContinuousConstructible_continuousModuleExtensionByZero`: closed direct image and open
  extension by zero preserve continuous constructibility.
* `exists_isNormalizedClosedComparison`, `exists_isNormalizedOpenComparison`: rationalization
  commutes with closed direct image and open extension by zero.
* `integralPieceCompletionNormalization`: the combination of these statements for an integral
  open/closed piece.

## Implementation details

`integralPieceCompletionNormalization` is assembled from the statements above and from
`isCompletedModel_of_isContinuousConstructible`. The comparison for the piece is the open
comparison followed by extension by zero of the closed comparison; its normalization on
generators follows from `extensionByZero_map_generator`.

## References

* Bhatt--Scholze, Lemma 6.8.2(2), Definition 6.8.10, Proposition 6.8.11(3), Lemma 6.8.13 and Remark
  6.8.15, pp. 59--62
* Bhatt--Scholze, Lemma 6.8.2(2)
* Stacks Tags 00CM, 03CY and 03EK
* Bhatt--Scholze, Lemma 6.8.2(2) and Remark 6.8.15
* Stacks Tag 03DJ
* Stacks Tag 03DI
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

/-- The sequential localization colimit, with its transition and every leg specified
on sections. The coefficient restriction is the actual one along the integral inclusion.
The comparison to the cocone point is fixed by all fraction maps, rather than chosen
as an unspecified module isomorphism. -/
def HasNormalizedIntegralLocalization (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    Prop :=
  ∃ (s : H ⟶ H),
    (∀ (W : T.ProEt) (h : H.val.obj (op W)),
      s.val.app (op W) h = latticeConstantCoefficient T (latticeCoefficientIntegers l E) W
        ⟨uniformizer l E, (Padic.coefficientExtensionUniformizer l E).property⟩ • h) ∧
    ∃ (c : Cocone (Functor.ofSequence (X := fun _ : ℕ ↦ H) (fun _ ↦ s)))
      (b : c.pt ≅ (SheafOfModules.restrictScalars.{u + 1}
        ((sheafCompose (Scheme.ProEt.topology T)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
            (integralLatticeCoefficientMap T l E))).obj
            (integralModelRationalize l E T H)),
      Nonempty (IsColimit c) ∧
      ∀ (n : ℕ) (W : T.ProEt) (h : H.val.obj (op W)),
        (c.ι.app n ≫ b.hom).val.app (op W) h =
          tensorSection l E T H W ((uniformizer l E)⁻¹ ^ n) h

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


variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- Every integral module sheaf is the sequential colimit of multiplication by the uniformizer,
with colimit its ordinary rationalization and legs `h ↦ h / ϖⁿ`. -/
theorem hasNormalizedIntegralLocalization (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    HasNormalizedIntegralLocalization l E T H := by
  sorry

/-- Direct image along a closed immersion of Noetherian schemes preserves continuous
constructibility of integral module sheaves. -/
theorem isContinuousConstructible_continuousModuleDirectImage {V S : Scheme.{u}}
    [IsNoetherian V] [IsNoetherian S] (t : S ⟶ V) [IsClosedImmersion t]
    (N : SheafOfModules.{u + 1} (latticeModuleRing S (latticeCoefficientIntegers l E)))
    (hN : IsContinuousConstructible S (latticeCoefficientIntegers l E) N) :
    IsContinuousConstructible V (latticeCoefficientIntegers l E)
      ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N) := by
  sorry

/-- Extension by zero along a quasi-compact open immersion of Noetherian schemes preserves
continuous constructibility of integral module sheaves. -/
theorem isContinuousConstructible_continuousModuleExtensionByZero {X : Scheme.{u}}
    [IsNoetherian X] (U : X.ProEt) [IsOpenImmersion U.hom] [QuasiCompact U.hom]
    [IsNoetherian U.left]
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left (latticeCoefficientIntegers l E)))
    (hP : IsContinuousConstructible U.left (latticeCoefficientIntegers l E) P) :
    IsContinuousConstructible X (latticeCoefficientIntegers l E)
      ((continuousModuleExtensionByZero U (latticeCoefficientIntegers l E)).obj P) := by
  sorry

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
  sorry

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
  sorry

/-- Integral open/closed pieces are constructible completed degree-zero objects, and
ordinary rationalization commutes with both operations through the fraction-normalized
comparisons. Their composite is natural and transports a specified lattice isomorphism
by the displayed composite, with the same formula on every localization leg. -/
theorem integralPieceCompletionNormalization
    (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
    [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    (X : Scheme.{u}) [IsNoetherian X]
    (_hdimX : ∃ n : ℕ, topologicalKrullDim X ≤ n)
    (_hlX : ∀ x : X, IsUnit (l : X.presheaf.stalk x))
    (U : X.ProEt) [IsOpenImmersion U.hom] [QuasiCompact U.hom] [QuasiSeparated U.hom]
    [IsNoetherian U.left]
    (_hdimV : ∃ n : ℕ, topologicalKrullDim U.left ≤ n)
    (_hlV : ∀ x : U.left, IsUnit (l : U.left.presheaf.stalk x))
    {S : Scheme.{u}} [IsNoetherian S]
    (_hdimS : ∃ n : ℕ, topologicalKrullDim S ≤ n)
    (_hlS : ∀ x : S, IsUnit (l : S.presheaf.stalk x))
    (t : S ⟶ U.left) [IsClosedImmersion t]
    (_hcomp : IsCompact ((Set.range t)ᶜ)) :
    (∀ (T : Scheme.{u}), (T = S ∨ T = U.left ∨ T = X) →
      ∀ H, HasNormalizedIntegralLocalization l E T H) ∧
    (∀ (N : SheafOfModules.{u + 1}
        (latticeModuleRing S (latticeCoefficientIntegers l E))),
      IsContinuousConstructible S (latticeCoefficientIntegers l E) N →
        IsContinuousConstructible U.left (latticeCoefficientIntegers l E)
          ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N) ∧
        IsContinuousConstructible X (latticeCoefficientIntegers l E)
          ((piece U t (latticeCoefficientIntegers l E)).obj N) ∧
        IsCompletedModel l E S N ∧
        IsCompletedModel l E U.left
          ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N) ∧
        IsCompletedModel l E X ((piece U t (latticeCoefficientIntegers l E)).obj N)) ∧
    (∃ (d : ∀ (N : SheafOfModules.{u + 1}
          (latticeModuleRing S (latticeCoefficientIntegers l E)))
        (_hN : IsContinuousConstructible S (latticeCoefficientIntegers l E) N),
          integralModelRationalize l E U.left
            ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N) ≅
          (continuousModuleDirectImage t
            (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
              (integralModelRationalize l E S N))
      (e : ∀ (N : SheafOfModules.{u + 1}
          (latticeModuleRing S (latticeCoefficientIntegers l E)))
        (_hN : IsContinuousConstructible S (latticeCoefficientIntegers l E) N),
          integralModelRationalize l E X
            ((piece U t (latticeCoefficientIntegers l E)).obj N) ≅
          (continuousModuleExtensionByZero U
            (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
              (integralModelRationalize l E U.left
                ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N)))
      (c : ∀ (N : SheafOfModules.{u + 1}
          (latticeModuleRing S (latticeCoefficientIntegers l E)))
        (_hN : IsContinuousConstructible S (latticeCoefficientIntegers l E) N),
          integralModelRationalize l E X
            ((piece U t (latticeCoefficientIntegers l E)).obj N) ≅
          (piece U t (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
            (integralModelRationalize l E S N)),
      (∀ N hN, IsNormalizedClosedComparison l E t N (d N hN) ∧
        IsNormalizedOpenComparison l E U
          ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N) (e N hN) ∧
        (c N hN).hom = (e N hN).hom ≫
          (continuousModuleExtensionByZero U
            (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).map (d N hN).hom ∧
        IsNormalizedComparison l E U t N (c N hN) ∧
        (∀ (L : SheafOfModules.{u + 1}
            (latticeModuleRing S (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))))
          (α : integralModelRationalize l E S N ≅ L),
          ∃ b : integralModelRationalize l E X
              ((piece U t (latticeCoefficientIntegers l E)).obj N) ≅
            (piece U t (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj L,
            b.hom = (c N hN).hom ≫
              (piece U t (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).map α.hom ∧
            ∀ (n : ℕ) (W : X.ProEt) (φ : W ⟶ U)
              (h : N.val.obj (op ((Scheme.proEtaleBaseChange t).obj
                ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ))))),
              b.hom.val.app (op W)
                (tensorSection l E X ((piece U t (latticeCoefficientIntegers l E)).obj N) W
                  ((uniformizer l E)⁻¹ ^ n)
                    (generator U t (latticeCoefficientIntegers l E) N W φ h)) =
                generator U t (WithAbs (Padic.coefficientExtensionAbsoluteValue l E)) L W φ
                  (α.hom.val.app (op ((Scheme.proEtaleBaseChange t).obj
                    ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ))))
                    (tensorSection l E S N ((Scheme.proEtaleBaseChange t).obj
                      ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ)))
                        ((uniformizer l E)⁻¹ ^ n) h)))) ∧
      (∀ N N' hN hN' (f : N ⟶ N'),
        integralPieceLocalizationMap l E X
            ((piece U t (latticeCoefficientIntegers l E)).map f) ≫ (c N' hN').hom =
          (c N hN).hom ≫
            (piece U t (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).map
              (integralPieceLocalizationMap l E S f))) ∧
    (∀ (H : SheafOfModules.{u + 1}
        (latticeModuleRing X (latticeCoefficientIntegers l E))),
      IsContinuousConstructible X (latticeCoefficientIntegers l E) H →
        IsCompletedModel l E X H) := by
  have hcon := isContinuousConstructible_continuousModuleDirectImage l E t
  obtain ⟨d, hd, hdnat⟩ := exists_isNormalizedClosedComparison l E t
  obtain ⟨e, he, henat⟩ := exists_isNormalizedOpenComparison l E U
  let c : ∀ N (hN : IsContinuousConstructible S (latticeCoefficientIntegers l E) N),
      integralModelRationalize l E X ((piece U t (latticeCoefficientIntegers l E)).obj N) ≅
        (piece U t (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
          (integralModelRationalize l E S N) := fun N hN ↦
    e _ (hcon N hN) ≪≫ (continuousModuleExtensionByZero U
      (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).mapIso (d N hN)
  have hc : ∀ N hN, IsNormalizedComparison l E U t N (c N hN) := by
    intro N hN n W φ s
    change ((continuousModuleExtensionByZero U
      (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).map (d N hN).hom).val.app (op W)
        ((e _ (hcon N hN)).hom.val.app (op W) _) = _
    refine (congrArg (((continuousModuleExtensionByZero U
      (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).map (d N hN).hom).val.app (op W))
        (he _ (hcon N hN) n W φ s)).trans ?_
    rw [extensionByZero_map_generator, hd N hN n ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ)) s]
    rfl
  refine ⟨fun T _ H ↦ hasNormalizedIntegralLocalization l E T H, fun N hN ↦
    ⟨hcon N hN,
      isContinuousConstructible_continuousModuleExtensionByZero l E U _ (hcon N hN),
      isCompletedModel_of_isContinuousConstructible l E S _hdimS _hlS N hN,
      isCompletedModel_of_isContinuousConstructible l E U.left _hdimV _hlV _ (hcon N hN),
      isCompletedModel_of_isContinuousConstructible l E X _hdimX _hlX _
        (isContinuousConstructible_continuousModuleExtensionByZero l E U _ (hcon N hN))⟩,
    ⟨d, fun N hN ↦ e _ (hcon N hN), c, fun N hN ↦ ⟨hd N hN, he _ (hcon N hN), rfl, hc N hN,
      fun L α ↦ ⟨c N hN ≪≫ (piece U t
        (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).mapIso α, rfl, ?_⟩⟩, ?_⟩,
    fun H hH ↦ isCompletedModel_of_isContinuousConstructible l E X _hdimX _hlX H hH⟩
  · intro n W φ h
    change ((piece U t (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).map
      α.hom).val.app (op W) ((c N hN).hom.val.app (op W) _) = _
    rw [hc N hN n W φ h]
    exact extensionByZero_map_generator U _
      ((continuousModuleDirectImage t
        (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).map α.hom) W φ _
  · intro N N' hN hN' f
    change integralPieceLocalizationMap l E X ((continuousModuleExtensionByZero U _).map
        ((continuousModuleDirectImage t _).map f)) ≫ (e _ (hcon N' hN')).hom ≫
          (continuousModuleExtensionByZero U _).map (d N' hN').hom =
      ((e _ (hcon N hN)).hom ≫ (continuousModuleExtensionByZero U _).map (d N hN).hom) ≫
        (continuousModuleExtensionByZero U _).map
          ((continuousModuleDirectImage t _).map (integralPieceLocalizationMap l E S f))
    rw [reassoc_of% (henat _ _ (hcon N hN) (hcon N' hN')
        ((continuousModuleDirectImage t _).map f)),
      ← Functor.map_comp, hdnat N N' hN hN' f, Functor.map_comp, Category.assoc]

end AlgebraicGeometry.ProEtale.RationalStratum
