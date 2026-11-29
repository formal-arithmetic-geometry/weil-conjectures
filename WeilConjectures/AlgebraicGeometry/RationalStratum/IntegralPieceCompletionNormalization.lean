/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.AlgebraicGeometry.RationalStratum.IntegralLocalizationColimit
public import WeilConjectures.AlgebraicGeometry.RationalStratum.IntegralRationalizeOpenClosed
public import WeilConjectures.AlgebraicGeometry.Continuous.ContinuousConstructibleOpenClosed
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
