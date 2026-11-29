/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalStratum.RationalStratumIntegralModelBasic
import all WeilConjectures.AlgebraicGeometry.Continuous.ContinuousIntegralCoefficientComparison
import all WeilConjectures.AlgebraicGeometry.ContinuousCoefficientCompletion
import WeilConjectures.AlgebraicGeometry.Continuous.ContinuousCoefficientCompletionSupplement
import all WeilConjectures.AlgebraicGeometry.Continuous.ContinuousIntegralConstructibleComparison
import all WeilConjectures.AlgebraicGeometry.Integral.IntegralStratifiedPerfectCharacterization
import WeilConjectures.AlgebraicGeometry.Continuous.ContinuousIntegralSliceModelComparison

/-!
# Continuous constructible integral sheaves are completed models

## Main statements

* `AlgebraicGeometry.ProEtale.RationalStratum.exists_completedCoefficientIso`: the completed
  integral coefficient ring is the sheaf of continuous integral functions, compatibly with
  constants and with reduction at every finite level.
* `AlgebraicGeometry.ProEtale.RationalStratum.isCompletedModel_of_isContinuousConstructible`:
  on a Noetherian scheme of finite dimension on which `ℓ` is invertible, a continuous
  constructible integral module sheaf is a completed model in degree zero.

## Implementation details

The coefficient identification is the one built in
`WeilConjectures.AlgebraicGeometry.Continuous.ContinuousIntegralCoefficientComparison`, whose
private construction is imported with `import all`. Completeness of the degree-zero object
follows from the characterization of bounded constructible complete complexes by stratified
perfect complexes.

## References

* Bhatt--Scholze, Lemma 6.8.2 and Proposition 6.8.11(3)
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.RationalStratum
open Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- A comparison from the constant finite residue sheaf to continuous functions that is the
identity on constants is the canonical constant comparison. -/
private theorem finiteConstantComparison_eq (X : Scheme.{u}) (n : ℕ)
    (q : (constantSheaf (ProEt.topology X) CommRingCat.{u + 1}).obj
      (finiteCoefficientRing l E n) ≅ finiteContinuousCoefficientSheaf l X E n)
    (hq : ∀ (U : X.ProEtᵒᵖ) (a : finiteCoefficientRing l E n) (x : U.unop.left),
      finiteContinuousCoefficientValue l E X n U
        (q.hom.hom.app U ((toSheafify (ProEt.topology X)
          ((Functor.const X.ProEtᵒᵖ).obj (finiteCoefficientRing l E n))).app U a)) x = a) :
    q.hom = (discreteContinuousCoefficientIso X).hom.app (finiteCoefficientRing l E n) := by
  let : TopologicalSpace (finiteCoefficientRing l E n) := ⊥
  let : DiscreteTopology (finiteCoefficientRing l E n) := ⟨rfl⟩
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (finiteContinuousCoefficientSheaf l X E n).property
  refine Eq.trans ?_
    (continuousCoefficientConstantComparison_unit X (finiteCoefficientRing l E n)).symm
  ext U a
  apply ContinuousMap.ext
  intro x
  exact hq U a x

/-- The completed integral coefficient ring is identified with continuous integral
coefficients, compatibly with constants and with reduction on every finite level. -/
theorem exists_completedCoefficientIso (X : Scheme.{u}) :
    ∃ (s : ULift.{u + 1} (latticeCoefficientIntegers l E) ≃+* PbcIntegralRing l E)
      (c : pbcAdicCompletion X (pbcIntegralDatum l E) ≅
        latticeCoefficientSheaf X (latticeCoefficientIntegers l E)),
      (constantSheaf (ProEt.topology X) CommRingCat.{u + 1}).map
          s.toCommRingCatIso.hom ≫ pbcCompletedScalar X (pbcIntegralDatum l E) =
        continuousCoefficientConstantMap X (latticeCoefficientIntegers l E) ≫ c.inv ∧
      ∀ (n : ℕ) (W : X.ProEt) (t : (latticeCoefficientSheaf X
          (latticeCoefficientIntegers l E)).obj.obj (op W)) (x : W.left),
        (finiteContinuousCoefficientValue l E X n (op W)
          ((c.inv ≫ pbcAdicProjection X (pbcIntegralDatum l E) n ≫
            (finiteComparison l E X n).hom).hom.app (op W) t) x).down =
          Ideal.Quotient.mk (Padic.coefficientExtensionIdeal l E (n + 1))
            ⟨WithAbs.ofAbs (t.down x).val, (t.down x).property⟩ := by
  obtain ⟨i, hi⟩ := continuousCoefficientCompletion l E X
  let b := completedIso X l E
  let k := integerSheafIso X l E
  refine ⟨liftedIntegerEquiv l E, b ≪≫ i.symm ≪≫ k.symm, ?_, ?_⟩
  · apply (cancel_mono b.hom).mp
    change _ ≫ b.hom = _ ≫ (k.hom ≫ i.hom ≫ b.inv) ≫ b.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply limit.hom_ext
    intro n
    dsimp only [b]
    simp only [Category.assoc]
    rw [completedIso_scalar X l E n.unop]
    obtain ⟨q, hq, hiq⟩ := hi n.unop
    apply (cancel_mono q.hom).mp
    apply ((sheafificationAdjunction (ProEt.topology X) CommRingCat.{u + 1}).homEquiv
      ((Functor.const X.ProEtᵒᵖ).obj (CommRingCat.of
        (ULift.{u + 1} (latticeCoefficientIntegers l E)))) _).injective
    simp only [← Functor.map_comp, constantSheaf, Functor.comp_map, Category.assoc]
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    simp only [continuousCoefficientConstantMap, Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext V
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    let : TopologicalSpace (finiteCoefficientRing l E n.unop) := ⊥
    let : DiscreteTopology (finiteCoefficientRing l E n.unop) := ⟨rfl⟩
    apply ContinuousMap.ext
    intro x
    change finiteContinuousCoefficientValue l E X n.unop V
      (q.hom.hom.app V ((toSheafify (ProEt.topology X)
        ((Functor.const X.ProEtᵒᵖ).obj (finiteCoefficientRing l E n.unop))).app V _)) x = _
    rw [hq]
    change integralCoefficientULift l E n.unop
      (Ideal.Quotient.mk _ ((liftedIntegerEquiv l E) a)) = _
    have hu : integralCoefficientULift l E n.unop
        (Ideal.Quotient.mk _ ((liftedIntegerEquiv l E) a)) =
        ULift.up (Ideal.Quotient.mk _ ((liftedIntegerEquiv l E) a).down) :=
      (integralCoefficientULift_exists l E n.unop).exists.choose_spec _
    rw [hu]
    apply ULift.ext
    exact (hiq V (k.hom.hom.app V
      ((continuousCoefficientConstants X (latticeCoefficientIntegers l E)).app V a)) x).symm
  · intro n W t x
    obtain ⟨q, hq, hiq⟩ := hi n
    have hb : b.inv ≫ pbcAdicProjection X (pbcIntegralDatum l E) n ≫
        (finiteComparison l E X n).hom =
          limit.π (finiteCoefficientTower l X E) (op n) ≫ q.hom := by
      rw [finiteConstantComparison_eq l E X n q hq]
      dsimp only [b, completedIso, finiteComparison, pbcAdicProjection, pbcCompletedComparison,
        Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Iso.app_hom,
        Functor.mapIso_hom]
      simp only [Category.assoc, HasLimit.isoOfNatIso_hom_π_assoc]
      rw [show (X.pbcConstantSystemComparison (pbcIntegralDatum l E)).hom.app (op n) =
        (X.pbcLevelConstantComparison (pbcIntegralDatum l E) n).hom from rfl,
        Iso.hom_inv_id_assoc, HasLimit.isoOfNatIso_inv_π_assoc]
      congr 1
      exact Iso.inv_hom_id_app_assoc _ _ _
    have key : (b ≪≫ i.symm ≪≫ k.symm).inv ≫
        pbcAdicProjection X (pbcIntegralDatum l E) n ≫ (finiteComparison l E X n).hom =
          k.hom ≫ i.hom ≫ limit.π (finiteCoefficientTower l X E) (op n) ≫ q.hom := by
      simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, hb]
    rw [key]
    exact hiq (op W) (k.hom.hom.app (op W) t) x

/-- On a Noetherian scheme of finite dimension on which `ℓ` is invertible, a continuous
constructible integral module sheaf is a completed model in degree zero. -/
theorem isCompletedModel_of_isContinuousConstructible (X : Scheme.{u}) [IsNoetherian X]
    (hdim : ∃ n : ℕ, topologicalKrullDim X ≤ n)
    (hl : ∀ x : X, IsUnit (l : X.presheaf.stalk x))
    (H : SheafOfModules.{u + 1} (latticeModuleRing X (latticeCoefficientIntegers l E)))
    (hH : IsContinuousConstructible X (latticeCoefficientIntegers l E) H) :
    IsCompletedModel l E X H := by
  obtain ⟨s, c, hc, hres⟩ := exists_completedCoefficientIso l E X
  refine ⟨c, hres, ?_⟩
  let d := pbcIntegralDatum l E
  let : IsPrincipalIdealRing (PbcIntegralRing l E) := integral_pid l E
  let : IsDomain (PbcIntegralRing l E) :=
    (ULift.ringEquiv : PbcIntegralRing l E ≃+*
      Padic.coefficientExtensionIntegers l E).toMulEquiv.isDomain _
  have hl' : IsUnit (l : Γ(X, ⊤)) := by
    apply RingedSpace.isUnit_of_isUnit_germ X.toSheafedSpace ⊤
    intro x _
    simpa only [map_natCast] using hl x
  have hfp : IsIntegralStratifiedFinitelyPresented X d
      ((CondensedRing.ringModuleEquivalenceOfIso X ((adicLisseForget X).mapIso c)).functor.obj
        H) := by
    obtain ⟨S, hS⟩ := hH
    refine ⟨S, fun k ↦ ?_⟩
    obtain ⟨V, hV, hv⟩ := (localModels_cover_iff_sieve (ProEt.topology (S.domain k))
      (latticeModuleRing (S.domain k) (latticeCoefficientIntegers l E))
      (fun P : ModuleCat.{u + 1} (ULift.{u + 1} (latticeCoefficientIntegers l E)) ↦
        Module.FinitePresentation _ P)
      (continuousCoefficientModule (S.domain k) (latticeCoefficientIntegers l E))
      (continuousModulePullback (S.immersion k) (latticeCoefficientIntegers l E) H)).mp (hS k)
    exact ⟨V, hV, fun U f hf ↦
      (continuousIntegralSliceModelComparison X l E s c hc (S.immersion k) H U).mp (hv U f hf)⟩
  have hM : IsIntegralStratifiedFinitelyPresented X d ((pbcRestrict c.hom).obj H) :=
    fp_iso X d (Iso.refl _) hfp
  exact (integralStratifiedPerfectCharacterization X l E hdim hl' _).1.mpr
    (finitelyPresented_single_perfect X d _ hM)

end AlgebraicGeometry.ProEtale.RationalStratum
