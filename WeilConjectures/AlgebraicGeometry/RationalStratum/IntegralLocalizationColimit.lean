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
import WeilConjectures.AlgebraicGeometry.ProEtale.Ringed.ProEtaleRingedOpenClosed

/-! # Rationalization as the sequential colimit of multiplication by the uniformizer

## Main statements

* `hasNormalizedIntegralLocalization`: the ordinary rationalization of an integral module sheaf
  is the sequential colimit of multiplication by the uniformizer, with legs `h ↦ h / ϖⁿ`.

## References

* Stacks Tags 00CM, 03CY and 03EK
* Bhatt--Scholze, Lemma 6.8.2(2)
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 2048

universe u v
open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings
namespace AlgebraicGeometry.ProEtale.RationalStratum

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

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

/-- Membership in the integral coefficients is norm at most one. -/
private theorem mem_latticeCoefficientIntegers_iff
    (y : WithAbs (Padic.coefficientExtensionAbsoluteValue l E)) :
    y ∈ latticeCoefficientIntegers l E ↔ ‖y‖ ≤ 1 :=
  Iff.rfl

/-- The uniformizer is nonzero and has norm less than one. -/
private theorem uniformizer_ne_zero_and_norm_lt_one :
    uniformizer l E ≠ 0 ∧ ‖uniformizer l E‖ < 1 := by
  let h := (Padic.coefficientExtensionIntegers_dvr l E).choose_spec
  have hm : Padic.coefficientExtensionMaximalIdeal l E ≠ ⊥ := h.2.2.2.2.2.2.2.2.2.1
  have hgen : Ideal.span ({Padic.coefficientExtensionUniformizer l E} :
      Set (Padic.coefficientExtensionIntegers l E)) =
        Padic.coefficientExtensionMaximalIdeal l E :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec
  refine ⟨fun h0 ↦ hm ?_, ?_⟩
  · rw [← hgen, Ideal.span_singleton_eq_bot]
    exact Subtype.ext ((WithAbs.equiv _).symm.injective (h0.trans (map_zero _).symm))
  · have hmem : Padic.coefficientExtensionUniformizer l E ∈
        Padic.coefficientExtensionMaximalIdeal l E := hgen ▸ Ideal.subset_span rfl
    exact (h.2.1 _).mp hmem

/-- The integral uniformizer as a constant section of the integral coefficient sheaf. -/
private abbrev integralUniformizer (T : Scheme.{u}) (W : T.ProEt) :
    (latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj (op W) :=
  latticeConstantCoefficient T (latticeCoefficientIntegers l E) W
    ⟨uniformizer l E, (Padic.coefficientExtensionUniformizer l E).property⟩

/-- Multiplication by the constant integral uniformizer on an integral module sheaf. -/
private def uniformizerEnd (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    H ⟶ H where
  val :=
    { app := fun W ↦ ModuleCat.ofHom
        { toFun := fun h ↦ integralUniformizer l E T W.unop • h
          map_add' := fun x y ↦ smul_add _ x y
          map_smul' := fun r x ↦ by
            rw [RingHom.id_apply, smul_smul, smul_smul, mul_comm] }
      naturality := fun {W V} f ↦ by
        ext x
        exact (H.val.map_smul f (integralUniformizer l E T W.unop) x).symm }

/-- The inclusion of integral coefficients in rational coefficients, as a map of
sheaves of rings. -/
private abbrev coefficientInclusion (T : Scheme.{u}) :
    latticeModuleRing T (latticeCoefficientIntegers l E) ⟶
      latticeModuleRing T (WithAbs (Padic.coefficientExtensionAbsoluteValue l E)) :=
  (sheafCompose (Scheme.ProEt.topology T)
    (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map (integralLatticeCoefficientMap T l E)

/-- The sectionwise scalar extension `W ↦ C(W, E) ⊗ H(W)`, before sheafification. -/
private abbrev tensorPresheaf (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :=
  SheafOfModules.changeOfRingsPresheaf.{u, u + 1, u + 1} (integralLatticeCoefficientMap T l E) H

/-- The integral-coefficient module underlying the rationalization. -/
private abbrev rationalization (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :=
  (SheafOfModules.restrictScalars.{u + 1} (coefficientInclusion l E T)).obj
    (integralModelRationalize l E T H)

/-- The constant rational coefficient `ϖ⁻ⁿ` on `W`. -/
private abbrev inverseUniformizerPower (T : Scheme.{u}) (W : T.ProEt) (n : ℕ) :
    (latticeCoefficientSheaf T (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj.obj
      (op W) :=
  ULift.up (ContinuousMap.const W.left ((uniformizer l E)⁻¹ ^ n))

/-- Restriction in the sectionwise scalar extension, on pure tensors. -/
private theorem tensorPresheaf_map_tmul (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    {W V : T.ProEtᵒᵖ} (f : W ⟶ V)
    (b : (latticeCoefficientSheaf T (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj.obj
      W) (h : H.val.obj W) :
    (tensorPresheaf l E T H).map f (b ⊗ₜ[
        (latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj W,
          ((integralLatticeCoefficientMap T l E).hom.app W).hom] h) =
      (latticeCoefficientSheaf T (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj.map
        f b ⊗ₜ[(latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj V,
          ((integralLatticeCoefficientMap T l E).hom.app V).hom] H.val.restrictₛₗ f h :=
  Classical.choose_spec (SheafOfModules.exists_changeOfRingsMap _ H f) b h

/-- The fraction map `h ↦ ϖ⁻ⁿ ⊗ h` into the sectionwise scalar extension. -/
private def fractionLeg (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (n : ℕ) :
    H.val ⟶ (PresheafOfModules.restrictScalars (coefficientInclusion l E T).hom).obj
      (tensorPresheaf l E T H) where
  app W := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars
      ((coefficientInclusion l E T).hom.app W).hom).obj ((tensorPresheaf l E T H).obj W))
    { toFun := fun h ↦ inverseUniformizerPower l E T W.unop n ⊗ₜ[
        (latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj W,
          ((integralLatticeCoefficientMap T l E).hom.app W).hom] h
      map_add' := fun x y ↦ TensorProduct.tmul_add _ x y
      map_smul' := fun r x ↦
        (TensorProduct.smul_tmul (R := (latticeCoefficientSheaf T
          (latticeCoefficientIntegers l E)).obj.obj W) (R' := (latticeCoefficientSheaf T
          (latticeCoefficientIntegers l E)).obj.obj W) r _ x).symm }
  naturality := fun {W V} f ↦ by
    ext x
    exact (tensorPresheaf_map_tmul l E T H f (inverseUniformizerPower l E T W.unop n) x).symm

/-- The fraction maps are compatible with multiplication by the uniformizer, on sections. -/
private theorem fractionLeg_step_apply (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (n : ℕ) (W : T.ProEtᵒᵖ) (h : H.val.obj W) :
    (fractionLeg l E T H (n + 1)).app W (integralUniformizer l E T W.unop • h) =
      (fractionLeg l E T H n).app W h := by
  refine (TensorProduct.smul_tmul (R := (latticeCoefficientSheaf T
    (latticeCoefficientIntegers l E)).obj.obj W) (R' := (latticeCoefficientSheaf T
      (latticeCoefficientIntegers l E)).obj.obj W) _ _ h).symm.trans ?_
  congr 1
  apply ULift.ext
  ext x
  change uniformizer l E * (uniformizer l E)⁻¹ ^ (n + 1) = (uniformizer l E)⁻¹ ^ n
  rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (uniformizer_ne_zero_and_norm_lt_one l E).1,
    one_mul]

/-- The fraction maps are compatible with multiplication by the uniformizer. -/
private theorem fractionLeg_step (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (n : ℕ) :
    (uniformizerEnd l E T H).val ≫ fractionLeg l E T H (n + 1) = fractionLeg l E T H n := by
  ext W h
  exact fractionLeg_step_apply l E T H n W h

/-- The sheafification unit of the sectionwise scalar extension. -/
private abbrev tensorUnit (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :=
  (PresheafOfModules.sheafificationAdjunction
    (𝟙 (latticeModuleRing T
      (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj)).unit.app
      (tensorPresheaf l E T H)

/-- The leg `h ↦ ϖ⁻ⁿ ⊗ h` into the rationalization. -/
private def sheafLeg (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (n : ℕ) : H ⟶ rationalization l E T H where
  val := fractionLeg l E T H n ≫
    (PresheafOfModules.restrictScalars (coefficientInclusion l E T).hom).map (tensorUnit l E T H)

/-- The cocone of the legs `h ↦ ϖ⁻ⁿ ⊗ h` with point the rationalization. -/
private def rationalCocone (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    Cocone (Functor.ofSequence (X := fun _ : ℕ ↦ H) (fun _ ↦ uniformizerEnd l E T H)) where
  pt := rationalization l E T H
  ι := NatTrans.ofSequence (fun n ↦ sheafLeg l E T H n) (fun n ↦ by
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    apply SheafOfModules.hom_ext
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (fractionLeg_step l E T H n)).trans (Category.comp_id _).symm))

/-- The multiplication sequence `H → H → ⋯` viewed in presheaves of modules. -/
private abbrev sequenceDiagram (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    ℕ ⥤ PresheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)).obj :=
  Functor.ofSequence (X := fun _ : ℕ ↦ H) (fun _ ↦ uniformizerEnd l E T H) ⋙
    SheafOfModules.forget _

/-- The sectionwise colimit of the multiplication sequence. -/
private abbrev sequenceColimit (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :=
  PresheafOfModules.colimitPresheafOfModules (sequenceDiagram l E T H)

/-- The cocone of fraction maps into the sectionwise scalar extension. -/
private def fractionCocone (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    Cocone (sequenceDiagram l E T H) where
  pt := (PresheafOfModules.restrictScalars (coefficientInclusion l E T).hom).obj
    (tensorPresheaf l E T H)
  ι := NatTrans.ofSequence (fun n ↦ fractionLeg l E T H n) (fun n ↦ by
    rw [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    exact (fractionLeg_step l E T H n).trans (Category.comp_id _).symm)

/-- The comparison from the sectionwise colimit to the sectionwise scalar extension. -/
private def fractionComparison (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    sequenceColimit l E T H ⟶ (fractionCocone l E T H).pt :=
  (PresheafOfModules.isColimitColimitCocone (sequenceDiagram l E T H)).desc
    (fractionCocone l E T H)

/-- The comparison from the sectionwise colimit to the rationalization. -/
private def rationalComparison (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    sequenceColimit l E T H ⟶ (rationalization l E T H).val :=
  fractionComparison l E T H ≫
    (PresheafOfModules.restrictScalars (coefficientInclusion l E T).hom).map (tensorUnit l E T H)

/-- The comparison to the rationalization restricts to the legs on each stage. -/
private theorem ι_rationalComparison (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (n : ℕ) :
    (PresheafOfModules.colimitCocone (sequenceDiagram l E T H)).ι.app n ≫
      rationalComparison l E T H = (sheafLeg l E T H n).val := by
  rw [rationalComparison, ← Category.assoc, fractionComparison,
    (PresheafOfModules.isColimitColimitCocone (sequenceDiagram l E T H)).fac]
  rfl

/-- The transition maps of the sectionwise multiplication sequence. -/
private theorem sequenceDiagram_map_succ_apply (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (W : T.ProEtᵒᵖ) (n : ℕ) (h : H.val.obj W) :
    (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W).map
      (homOfLE (n.le_add_right 1)) h = integralUniformizer l E T W.unop • h := by
  rw [Functor.comp_map, Functor.comp_map, Functor.ofSequence_map_homOfLE_succ]
  rfl

/-- In the sectionwise colimit, `ϖ • h` at stage `n + 1` is `h` at stage `n`. -/
private theorem sequenceColimit_ι_succ (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (W : T.ProEtᵒᵖ) (n : ℕ) (h : H.val.obj W) :
    colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W) (n + 1)
      (integralUniformizer l E T W.unop • h) =
      colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W) n h := by
  rw [← sequenceDiagram_map_succ_apply]
  exact ConcreteCategory.congr_hom
    (colimit.w (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W)
      (homOfLE (n.le_add_right 1))) h

/-- In the sectionwise colimit, `ϖᵏ • h` at stage `n + k` is `h` at stage `n`. -/
private theorem sequenceColimit_ι_add (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (W : T.ProEtᵒᵖ) (n k : ℕ) (h : H.val.obj W) :
    colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W) (n + k)
      (integralUniformizer l E T W.unop ^ k • h) =
      colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W) n h := by
  induction k with
  | zero => rw [pow_zero, one_smul, Nat.add_zero]
  | succ k ih => rw [pow_succ', mul_smul, ← Nat.add_assoc, sequenceColimit_ι_succ, ih]

/-- Every section of the sectionwise colimit comes from a finite stage. -/
private theorem sequenceColimit_exists_rep (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (W : T.ProEtᵒᵖ) (x : (sequenceColimit l E T H).obj W) :
    ∃ (n : ℕ) (h : H.val.obj W),
      colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W) n h = x := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink (forget AddCommGrpCat.{u + 1})
  have : PreservesColimit (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W)
      (forget (ModuleCat.{u + 1} ((latticeModuleRing T (latticeCoefficientIntegers l E)).obj.obj
        W))) := by
    rw [← HasForget₂.forget_comp (D := AddCommGrpCat.{u + 1})]
    infer_instance
  exact Concrete.colimit_exists_rep _ x

/-- Restriction in the sectionwise colimit, on representatives. -/
private theorem sequenceColimit_map_ι (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    {W V : T.ProEtᵒᵖ} (f : W ⟶ V) (n : ℕ) (h : H.val.obj W) :
    (sequenceColimit l E T H).map f
      (colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W) n h) =
      colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ V) n
        (H.val.map f h) :=
  (PresheafOfModules.naturality_apply
    ((PresheafOfModules.colimitCocone (sequenceDiagram l E T H)).ι.app n) f h).symm

/-- The comparison to the scalar extension on representatives. -/
private theorem fractionComparison_ι (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (W : T.ProEtᵒᵖ) (n : ℕ) (h : H.val.obj W) :
    (fractionComparison l E T H).app W
      (colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W) n h) =
      (fractionLeg l E T H n).app W h :=
  congrArg (fun φ ↦ PresheafOfModules.Hom.app φ W h)
    ((PresheafOfModules.isColimitColimitCocone (sequenceDiagram l E T H)).fac
      (fractionCocone l E T H) n)

/-- Two sections of the sectionwise colimit come from a common finite stage. -/
private theorem sequenceColimit_exists_rep₂ (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (W : T.ProEtᵒᵖ) (x y : (sequenceColimit l E T H).obj W) :
    ∃ (n : ℕ) (a b : H.val.obj W),
      colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W) n a = x ∧
      colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ W) n b = y := by
  obtain ⟨n, a, rfl⟩ := sequenceColimit_exists_rep l E T H W x
  obtain ⟨m, b, rfl⟩ := sequenceColimit_exists_rep l E T H W y
  refine ⟨n + m, integralUniformizer l E T W.unop ^ m • a,
    integralUniformizer l E T W.unop ^ n • b, sequenceColimit_ι_add l E T H W n m a, ?_⟩
  rw [Nat.add_comm]
  exact sequenceColimit_ι_add l E T H W m n b

/-- If `ϖ⁻ⁿ ⊗ g` vanishes then so does `1 ⊗ g`. -/
private theorem one_tmul_eq_zero (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (W : T.ProEt) (n : ℕ) (g : H.val.obj (op W))
    (hg : (fractionLeg l E T H n).app (op W) g = 0) :
    (1 : (latticeCoefficientSheaf T
        (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj.obj (op W)) ⊗ₜ[
        (latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj (op W),
          ((integralLatticeCoefficientMap T l E).hom.app (op W)).hom] g = 0 := by
  have h := congrArg (fun z : (tensorPresheaf l E T H).obj (op W) ↦
    (ULift.up (ContinuousMap.const W.left (uniformizer l E ^ n)) :
      (latticeCoefficientSheaf T
        (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj.obj (op W)) • z) hg
  refine Eq.trans ?_ (h.trans (smul_zero _))
  refine Eq.trans ?_ (ModuleCat.ExtendScalars.smul_tmul _ _ _ _).symm
  congr 1
  apply ULift.ext
  ext x
  change (1 : WithAbs (Padic.coefficientExtensionAbsoluteValue l E)) =
    uniformizer l E ^ n * (uniformizer l E)⁻¹ ^ n
  rw [← mul_pow, mul_inv_cancel₀ (uniformizer_ne_zero_and_norm_lt_one l E).1, one_pow]

/-- If `b ⊗ₜ m` vanishes in `P ⊗[A] M`, then it is killed by every bilinear map on some
finitely generated submodule of `P` containing `b`. -/
private theorem exists_fg_bilinear_eq_zero_of_tmul_eq_zero {A : Type*} {P M : Type v} [CommRing A]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M] {b : P} {m : M}
    (h : b ⊗ₜ[A] m = 0) :
    ∃ N : Submodule A P, N.FG ∧ ∃ hb : b ∈ N, ∀ {Q : Type v} [AddCommGroup Q]
      [Module A Q] (Φ : N →ₗ[A] M →ₗ[A] Q), Φ ⟨b, hb⟩ m = 0 := by
  have hb := Submodule.mem_span_singleton_self (R := A) b
  obtain ⟨N, hN, hle, heq⟩ :=
    (Submodule.fg_span_singleton (R := A) b).exists_rTensor_fg_inclusion_eq
      (x := (⟨b, hb⟩ : Submodule.span A {b}) ⊗ₜ[A] m) (y := 0) (by
        rw [LinearMap.rTensor_tmul, map_zero]
        exact h)
  refine ⟨N, hN, hle hb, fun Φ ↦ ?_⟩
  rw [LinearMap.rTensor_tmul, map_zero] at heq
  have := congrArg (TensorProduct.lift Φ) heq
  rwa [TensorProduct.lift.tmul, map_zero] at this

/-- The sieve of those `f : V ⟶ W` along which the restriction of `g` is killed by a power of
the uniformizer. -/
private def torsionSieve (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (W : T.ProEt) (g : H.val.obj (op W)) : Sieve W where
  arrows V f := ∃ k : ℕ, integralUniformizer l E T V ^ k • H.val.restrictₛₗ f.op g = 0
  downward_closed := by
    rintro V V' f ⟨k, hk⟩ f'
    refine ⟨k, ?_⟩
    have := congrArg (H.val.restrictₛₗ f'.op) hk
    rw [map_zero, LinearMap.map_smulₛₗ, map_pow] at this
    refine Eq.trans ?_ this
    rw [op_comp, PresheafOfModules.restrictₛₗ_apply, H.val.map_comp_apply]
    rfl

set_option linter.style.whitespace false in
/-- If `1 ⊗ g` vanishes in the sectionwise scalar extension, then `g` is locally killed by a
power of the uniformizer. -/
private theorem exists_covering_uniformizer_pow_smul_eq_zero (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (W : T.ProEt) (g : H.val.obj (op W))
    (hg : (1 : (latticeCoefficientSheaf T
        (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj.obj (op W)) ⊗ₜ[
        (latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj (op W),
          ((integralLatticeCoefficientMap T l E).hom.app (op W)).hom] g = 0) :
    ∃ S ∈ Scheme.ProEt.topology T W, ∀ ⦃V : T.ProEt⦄ (f : V ⟶ W), S f →
      ∃ k : ℕ, integralUniformizer l E T V ^ k • H.val.restrictₛₗ f.op g = 0 := by
  obtain ⟨hne, hlt⟩ := uniformizer_ne_zero_and_norm_lt_one l E
  let : Module ((latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj (op W))
      ((latticeCoefficientSheaf T
        (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj.obj (op W)) :=
    Module.compHom _ ((integralLatticeCoefficientMap T l E).hom.app (op W)).hom
  obtain ⟨N, ⟨s, hs⟩, h1, hΦ⟩ := exists_fg_bilinear_eq_zero_of_tmul_eq_zero hg
  refine ⟨torsionSieve l E T H W g, ?_, fun V f hf ↦ hf⟩
  let O (k : ULift.{u} ℕ) : W.left.Opens :=
    ⟨{x | ∀ p ∈ s, ‖uniformizer l E ^ k.down * p.down x‖ < 1},
      by
        simp only [Set.ofPred_forall]
        exact isOpen_biInter_finset fun p _ ↦
          isOpen_lt (continuous_const.mul p.down.continuous).norm continuous_const⟩
  apply Scheme.ProEt.mem_topology_of_openImmersion _ (fun k ↦ (O k).ι)
  · intro x
    have hev : ∀ᶠ k in Filter.atTop, ∀ p ∈ s, ‖uniformizer l E ^ k * p.down x‖ < 1 := by
      rw [Filter.eventually_all_finset]
      intro p _
      have ht := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).mul_const (p.down x)).norm
      simp only [zero_mul, norm_zero] at ht
      exact ht.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨ULift.up k, ⟨⟨x, hk⟩, rfl⟩⟩
  · intro k
    let V := Scheme.ProEt.ofOpenImmersion W (O k).ι
    let f := Scheme.ProEt.ofOpenImmersionHom W (O k).ι
    have hint (p) (hp : p ∈ N) (x : V.left) :
        uniformizer l E ^ k.down * p.down x.val ∈ latticeCoefficientIntegers l E := by
      rw [← hs] at hp
      induction hp using Submodule.span_induction with
      | mem p hp => exact (mem_latticeCoefficientIntegers_iff l E _).mpr (x.property p hp).le
      | zero =>
        change uniformizer l E ^ k.down * 0 ∈ _
        rw [mul_zero]
        exact zero_mem _
      | add p q _ _ hp hq =>
        change uniformizer l E ^ k.down * (p.down x.val + q.down x.val) ∈ _
        rw [mul_add]
        exact add_mem hp hq
      | smul a p _ hp =>
        change uniformizer l E ^ k.down * ((a.down x.val : _) * p.down x.val) ∈ _
        rw [mul_left_comm]
        exact mul_mem (a.down x.val).property hp
    let ip (p : N) : (latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj (op V) :=
      ULift.up ⟨fun x ↦ ⟨_, hint p.val p.property x⟩,
        Continuous.subtype_mk (continuous_const.mul
          (p.val.down.continuous.comp continuous_subtype_val)) _⟩
    let _ : Module ((latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj (op W))
        (H.val.obj (op V)) :=
      Module.compHom _ ((latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.map
        f.op).hom
    let Φ : N →ₗ[(latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj (op W)]
        H.val.obj (op W) →ₗ[(latticeCoefficientSheaf T
          (latticeCoefficientIntegers l E)).obj.obj (op W)] H.val.obj (op V) :=
      LinearMap.mk₂ _ (fun p m ↦ ip p • H.val.restrictₛₗ f.op m)
        (fun p q m ↦ by
          rw [← add_smul]
          congr 1
          apply ULift.ext
          ext x
          exact mul_add _ _ _)
        (fun a p m ↦ by
          change _ = ((latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.map
            f.op a) • (ip p • H.val.restrictₛₗ f.op m)
          rw [← mul_smul]
          congr 1
          apply ULift.ext
          ext x
          exact mul_left_comm _ _ _)
        (fun p m m' ↦ by rw [map_add, smul_add])
        (fun a p m ↦ by
          change _ = ((latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.map
            f.op a) • (ip p • H.val.restrictₛₗ f.op m)
          rw [LinearMap.map_smulₛₗ, ← mul_smul, ← mul_smul, mul_comm]
          rfl)
    refine ⟨k.down, Eq.trans ?_ (hΦ Φ)⟩
    refine congrArg (· • H.val.restrictₛₗ f.op g) ?_
    apply ULift.ext
    ext x
    exact (mul_one _).symm

/-- The comparison to the scalar extension is locally injective: a fraction vanishing after
scalar extension is locally killed by a power of the uniformizer. -/
private instance fractionComparison_isLocallyInjective (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    PresheafOfModules.IsLocallyInjective (Scheme.ProEt.topology T)
      (fractionComparison l E T H) := by
  constructor
  intro X x y hxy
  obtain ⟨n, a, b, rfl, rfl⟩ := sequenceColimit_exists_rep₂ l E T H X x y
  have h1 : (fractionLeg l E T H n).app X (a - b) = 0 := by
    rw [map_sub, ← fractionComparison_ι, ← fractionComparison_ι]
    exact sub_eq_zero.mpr hxy
  obtain ⟨S, hS, hk⟩ := exists_covering_uniformizer_pow_smul_eq_zero l E T H X.unop (a - b)
    (one_tmul_eq_zero l E T H X.unop n (a - b) h1)
  refine (Scheme.ProEt.topology T).superset_covering (fun V f hf ↦ ?_) hS
  obtain ⟨k, hk⟩ := hk f hf
  have key : colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ (op V)) n
      (H.val.map f.op (a - b)) = 0 := by
    rw [← sequenceColimit_ι_add l E T H (op V) n k]
    exact (congrArg _ hk).trans (map_zero _)
  change (sequenceColimit l E T H).map f.op _ = (sequenceColimit l E T H).map f.op _
  rw [sequenceColimit_map_ι, sequenceColimit_map_ι]
  refine sub_eq_zero.mp (Eq.trans ?_ key)
  exact ((congrArg _ ((H.val.map f.op).hom.map_sub a b)).trans
    ((colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ (op V)) n).hom.map_sub
      _ _)).symm

/-- A pure tensor `b ⊗ h` is locally of the form `ϖ⁻ᵏ ⊗ h'`. -/
private theorem imageSieve_tmul_mem (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E)))
    (W : T.ProEt)
    (b : (latticeCoefficientSheaf T
        (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj.obj (op W))
    (h : H.val.obj (op W)) :
    Presheaf.imageSieve
      ((PresheafOfModules.toPresheaf _).map (fractionComparison l E T H))
      (b ⊗ₜ[(latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj (op W),
          ((integralLatticeCoefficientMap T l E).hom.app (op W)).hom] h) ∈
      Scheme.ProEt.topology T W := by
  obtain ⟨hne, hlt⟩ := uniformizer_ne_zero_and_norm_lt_one l E
  let O (k : ULift.{u} ℕ) : W.left.Opens :=
    ⟨{x | ‖uniformizer l E ^ k.down * b.down x‖ < 1},
      isOpen_lt (continuous_const.mul b.down.continuous).norm continuous_const⟩
  apply Scheme.ProEt.mem_topology_of_openImmersion _ (fun k ↦ (O k).ι)
  · intro x
    have ht := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).mul_const (b.down x)).norm
    simp only [zero_mul, norm_zero] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
    exact ⟨ULift.up k, ⟨⟨x, hk⟩, rfl⟩⟩
  · intro k
    let V := Scheme.ProEt.ofOpenImmersion W (O k).ι
    let c : (latticeCoefficientSheaf T (latticeCoefficientIntegers l E)).obj.obj (op V) :=
      ULift.up ⟨fun x ↦ ⟨uniformizer l E ^ k.down * b.down x.val,
        (mem_latticeCoefficientIntegers_iff l E _).mpr x.property.le⟩,
        Continuous.subtype_mk (continuous_const.mul
          (b.down.continuous.comp continuous_subtype_val)) _⟩
    refine ⟨colimit.ι (sequenceDiagram l E T H ⋙ PresheafOfModules.evaluation _ (op V)) k.down
      (c • H.val.restrictₛₗ (Scheme.ProEt.ofOpenImmersionHom W (O k).ι).op h), ?_⟩
    refine (fractionComparison_ι l E T H (op V) k.down _).trans ?_
    refine (TensorProduct.smul_tmul (R := (latticeCoefficientSheaf T
      (latticeCoefficientIntegers l E)).obj.obj (op V)) (R' := (latticeCoefficientSheaf T
        (latticeCoefficientIntegers l E)).obj.obj (op V)) c _ _).symm.trans
          (Eq.trans ?_ (tensorPresheaf_map_tmul l E T H _ b h).symm)
    congr 1
    apply ULift.ext
    ext x
    change (uniformizer l E ^ k.down * b.down x.val) * (uniformizer l E)⁻¹ ^ k.down =
      b.down x.val
    rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul]

/-- The comparison to the scalar extension is locally surjective: every section of the scalar
extension is locally a fraction. -/
private instance fractionComparison_isLocallySurjective (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    PresheafOfModules.IsLocallySurjective (Scheme.ProEt.topology T)
      (fractionComparison l E T H) := by
  constructor
  intro W s
  induction s using TensorProduct.inductionOn with
  | tmul b h => exact imageSieve_tmul_mem l E T H W b h
  | add s t hs ht =>
    refine (Scheme.ProEt.topology T).superset_covering ?_
      ((Scheme.ProEt.topology T).intersection_covering hs ht)
    rintro V f ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    exact ⟨a + c, (map_add _ a c).trans
      ((congrArg₂ (· + ·) ha hc).trans (map_add _ s t).symm)⟩

/-- The sheafification unit is locally injective. -/
private instance tensorUnit_isLocallyInjective (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    PresheafOfModules.IsLocallyInjective (Scheme.ProEt.topology T)
      ((PresheafOfModules.restrictScalars (coefficientInclusion l E T).hom).map
        (tensorUnit l E T H)) :=
  (inferInstance : Presheaf.IsLocallyInjective _
    (CategoryTheory.toSheafify _ (tensorPresheaf l E T H).presheaf))

/-- The sheafification unit is locally surjective. -/
private instance tensorUnit_isLocallySurjective (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    PresheafOfModules.IsLocallySurjective (Scheme.ProEt.topology T)
      ((PresheafOfModules.restrictScalars (coefficientInclusion l E T).hom).map
        (tensorUnit l E T H)) :=
  (inferInstance : Presheaf.IsLocallySurjective _
    (CategoryTheory.toSheafify _ (tensorPresheaf l E T H).presheaf))

/-- The comparison to the rationalization is locally injective. -/
private instance rationalComparison_isLocallyInjective (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    PresheafOfModules.IsLocallyInjective (Scheme.ProEt.topology T)
      (rationalComparison l E T H) := by
  dsimp only [PresheafOfModules.IsLocallyInjective, rationalComparison]
  rw [Functor.map_comp]
  infer_instance

/-- The comparison to the rationalization is locally surjective. -/
private instance rationalComparison_isLocallySurjective (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    PresheafOfModules.IsLocallySurjective (Scheme.ProEt.topology T)
      (rationalComparison l E T H) := by
  dsimp only [PresheafOfModules.IsLocallySurjective, rationalComparison]
  rw [Functor.map_comp]
  infer_instance

/-- The rationalization is the colimit of the legs `h ↦ ϖ⁻ⁿ ⊗ h`. -/
private def rationalCoconeIsColimit (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    IsColimit (rationalCocone l E T H) :=
  let hc := PresheafOfModules.isColimitColimitCocone (sequenceDiagram l E T H)
  let e (N : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :=
    PresheafOfModules.homEquivOfIsLocallyBijective (rationalComparison l E T H) N.isSheaf
  { desc := fun t ↦ ⟨(e t.pt).symm (hc.desc ((SheafOfModules.forget _).mapCocone t))⟩
    fac := fun t n ↦ by
      apply SheafOfModules.hom_ext
      refine (congrArg (· ≫ _) (ι_rationalComparison l E T H n).symm).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) ((e t.pt).apply_symm_apply _)).trans ?_
      exact hc.fac _ n
    uniq := fun t m hm ↦ by
      apply SheafOfModules.hom_ext
      apply (e t.pt).injective
      refine (hc.hom_ext fun n ↦ ?_).trans ((e t.pt).apply_symm_apply _).symm
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ m.val) (ι_rationalComparison l E T H n)).trans ?_
      exact (congrArg SheafOfModules.Hom.val (hm n)).trans
        (hc.fac ((SheafOfModules.forget _).mapCocone t) n).symm }

/-- Every integral module sheaf is the sequential colimit of multiplication by the uniformizer,
with colimit its ordinary rationalization and legs `h ↦ h / ϖⁿ`. -/
theorem hasNormalizedIntegralLocalization (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    HasNormalizedIntegralLocalization l E T H :=
  ⟨uniformizerEnd l E T H, fun _ _ ↦ rfl, rationalCocone l E T H, Iso.refl _,
    ⟨rationalCoconeIsColimit l E T H⟩, fun _ _ _ ↦ rfl⟩

end AlgebraicGeometry.ProEtale.RationalStratum
