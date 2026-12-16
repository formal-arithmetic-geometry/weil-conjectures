/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.AffineLineCanonicalTrace
public import WeilConjectures.EtaleCohomology.Purity.Smooth.AffineLineTraceIso
public import WeilConjectures.SmoothPurity.IntegralPurityIso
public import WeilConjectures.SmoothPurity.IntegralTraceCoefficientChange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleAdditive
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalUnique
public import WeilConjectures.WeilSheaf.SmoothPurityTraceNormalization
public import WeilConjectures.SmoothPurity.Integral.IntegralPullbackTensorCompositionTransport
public import WeilConjectures.Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The trace map of the affine line with coefficients in `𝒪_E`

Let `Y` be a separated `k`-scheme of finite type, `p : 𝔸¹_Y ⟶ Y` the affine line and
`E ⊆ ℚ̄_ℓ` a finite extension of `ℚ_ℓ`. The trace map of the affine line
`Tr_p : Rp_! 𝒪_E(1)[2] ⟶ 𝒪_E` is the morphism whose reductions modulo `ℓⁿ`, read on the étale
site, are the trace maps of the affine line with coefficients `𝒪_E ⧸ ℓⁿ`
(`AlgebraicGeometry.Etale.affineLineTrace`). Such a lift is unique, since the obstruction
`Hom(Λ[1], Λ)` vanishes.

The canonical purity isomorphism of `p` is oriented by the Kummer classes, whose trace is
`-Tr_p` already with finite coefficients; the standard purity isomorphism `γ^std = (-1)^d • γ`
is normalized by `Tr_p`, as soon as the canonical finite orientations of `p` are compatible with
the change of level (`ProEtale.CondensedRing.CanonicalIntegralOrientationCompatible`).

## Main definitions

- `ProEtale.CondensedRing.PadicIntegersRingObj.affineLineTrace`: the trace map `Tr_p`.
- `ProEtale.CondensedRing.PadicIntegersRingObj.standardSmoothPurityIso`: the standard purity
  isomorphism `γ^std_f`.

## Main statements

- `ProEtale.CondensedRing.PadicIntegersRingObj.eq_affineLineTrace_of_isAffineLineTrace`: a lift
  of the finite trace maps is `Tr_p`.
- `ProEtale.CondensedRing.PadicIntegersRingObj.smoothTrace_standardSmoothPurityIso_affineLine`:
  `ε_p ∘ Rp_!(γ^std_p) = Tr_p`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry

open Scheme

namespace Etale

section AffineLine

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ] (Y : Scheme.{u}) [HasInvertibleExponent Λ Y]
  [SmoothOfRelativeDimension 1 (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)]
  [HasInvertibleExponent Λ 𝔸(ULift.{u} (Fin 1); Y)]
  {k : Type u} [Field k] (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]

/-- The smooth trace of the canonical orientation `θ_p` of the affine line is `-Tr_p`: the
canonical orientation differs from the standard one by the sign `(-1)^1`
(`AlgebraicGeometry.Etale.smoothPurityTrace_standardSmoothPurityIso_affineLine`). -/
theorem lowerShriek_map_dualizingComplexTwistShiftIso_inv_comp_counit_affineLine
    [HasCompactification (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
      {AffineSpace.coord Y (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))] :
    (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        (eqToHom (by norm_num) ≫
          (twistShiftConstantComplexIso Λ 𝔸(ULift.{u} (Fin 1); Y) ((1 : ℕ) : ℤ)).inv ≫
          (dualizingComplexTwistShiftIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).inv) ≫
      (rightDerivedUpperShriekAdjunction Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)).counit.app
        (constantComplex Λ Y) = -affineLineTrace Λ Y := by
  rw [← smoothPurityTrace_standardSmoothPurityIso_affineLine Λ Y aY,
    smoothPurityTrace_standardSmoothPurityIso,
    ← affineLineTwistShiftIso_inv_comp_canonicalSmoothPurityIso Λ Y aY]
  simp [smoothPurityTrace]

/-- The smooth trace of the canonical orientation `θ_p` of the affine line, read through the left
unitor `Λ(1) ≅ Λ ⊗ Λ(1)`, is `-Tr_p`. -/
theorem lowerShriek_map_leftUnitor_inv_comp_counit_affineLine
    [HasCompactification (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
      {AffineSpace.coord Y (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y))] :
    (R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map
        ((λ_ (tateObject Λ 𝔸(ULift.{u} (Fin 1); Y) ((1 : ℕ) : ℤ))).inv⟦2 * ((1 : ℕ) : ℤ)⟧' ≫
          (dualizingComplexTwistShiftIso Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) 1 aY).inv) ≫
      (rightDerivedUpperShriekAdjunction Λ (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)).counit.app (𝟙_ _) =
    -((R(𝔸(ULift.{u} (Fin 1); Y) ↘ Y)_![ModuleCat.{u + 1} Λ]).map (eqToHom (by norm_num)) ≫
      affineLineTrace Λ Y) := by
  refine Eq.trans ?_ (Preadditive.comp_neg _ _)
  rw [← lowerShriek_map_dualizingComplexTwistShiftIso_inv_comp_counit_affineLine Λ Y aY,
    ← Functor.map_comp_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

end AffineLine

end Etale

namespace ProEtale.CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)]
  (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The affine line `𝔸¹_Y` over a `k`-scheme `Y`, as a `k`-scheme. -/
noncomputable abbrev relativeAffineLine : Over (Spec (.of k)) where
  left := 𝔸(ULift.{u} (Fin 1); Y.left)
  right := ⟨⟨⟩⟩
  hom := (𝔸(ULift.{u} (Fin 1); Y.left) ↘ Y.left) ≫ Y.hom

instance : LocallyOfFiniteType (relativeAffineLine Y).hom := by
  dsimp [relativeAffineLine]; infer_instance

instance : QuasiCompact (relativeAffineLine Y).hom := by
  dsimp [relativeAffineLine]; infer_instance

instance : IsSeparated (relativeAffineLine Y).hom := by
  dsimp [relativeAffineLine]; infer_instance

instance : IsNoetherian (relativeAffineLine Y).left :=
  isNoetherian_of_locallyOfFiniteType (relativeAffineLine Y).hom

/-- The projection `p : 𝔸¹_Y ⟶ Y` of the affine line, as a morphism of `k`-schemes. -/
noncomputable abbrev relativeAffineLineProj : relativeAffineLine Y ⟶ Y where
  left := 𝔸(ULift.{u} (Fin 1); Y.left) ↘ Y.left
  right := 𝟙 _
  w := by simp

instance : SmoothOfRelativeDimension 1 (relativeAffineLineProj Y).left := by
  dsimp [relativeAffineLineProj]; infer_instance

namespace PadicIntegersRingObj

variable (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- Modulo `ℓⁿ`, read on the étale site, the integral Tate twist `𝒪_E(1)[2]` of the affine line
is `Λ(1)[2]`, `Λ = 𝒪_E ⧸ ℓⁿ`. -/
noncomputable def etaleReductionAffineLineTateTwistIso (n : ℕ) :
    (etaleReduction ℓ E.val n (relativeAffineLine Y)).obj
        (boundedConstructibleTateTwist ℓ E (relativeAffineLine Y) 1 (2 * (1 : ℕ))) ≅
      (shiftFunctor _ (2 : ℤ)).obj
        (Etale.tateObject (integersModPowCoeff.{u} ℓ E.val n) 𝔸(ULift.{u} (Fin 1); Y.left) 1) :=
  haveI := commShift_finiteEtaleReading ℓ E.val n (relativeAffineLine Y)
  (finiteEtaleReading ℓ E.val n (relativeAffineLine Y)).mapIso
      (boundedConstructibleIntegersModPowReductionShiftIso ℓ E.val n _ _ (2 * (1 : ℕ))) ≪≫
    ((finiteEtaleReading ℓ E.val n (relativeAffineLine Y)).commShiftIso (2 * (1 : ℕ) : ℤ)).app _ ≪≫
    (shiftFunctor _ (2 * (1 : ℕ) : ℤ)).mapIso (etaleReductionIntegralTateTwistIso ℓ E.val n _ 1) ≪≫
    eqToIso (by norm_num)

/-- A morphism `φ : Rp_! 𝒪_E(1)[2] ⟶ 𝒪_E` **lifts the finite affine-line traces** if for every
`n ≥ 1` its reduction modulo `ℓⁿ`, read on the étale site, is the trace map of the affine line
`Tr_p : Rp_! Λ(1)[2] ⟶ Λ` (`Etale.affineLineTrace`), `Λ = 𝒪_E ⧸ ℓⁿ`. -/
def IsAffineLineTrace
    (φ : (boundedConstructibleLowerShriek ℓ E.val (relativeAffineLineProj Y)).obj
      (boundedConstructibleTateTwist ℓ E (relativeAffineLine Y) 1 (2 * (1 : ℕ))) ⟶ 𝟙_ _) : Prop :=
  ∀ n : ℕ, have := HasCompactification.of_over (relativeAffineLineProj Y)
    have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) Y.left :=
      HasInvertibleExponent.of_hom Y.hom
    (etaleReduction ℓ E.val (n + 1) Y).map φ =
      (etaleReductionLowerShriekIsoOfCompactification ℓ E.val (n + 1)
          (compactificationOverField (relativeAffineLineProj Y))).hom.app _ ≫
        (Etale.rightDerivedLowerShriek _ (relativeAffineLineProj Y).left).map
          (etaleReductionAffineLineTateTwistIso ℓ Y E (n + 1)).hom ≫
        Etale.affineLineTrace (integersModPowCoeff.{u} ℓ E.val (n + 1)) Y.left ≫
        (etaleReductionUnitIso ℓ E.val (n + 1) Y).inv

/-- The **trace map of the affine line** `Tr_p : Rp_! 𝒪_E(1)[2] ⟶ 𝒪_E` with coefficients in `𝒪_E`:
the morphism lifting the finite affine-line traces (`IsAffineLineTrace`), which is unique
(`eq_of_isAffineLineTrace`), when one exists, and `0` otherwise. -/
noncomputable def affineLineTrace :
    (boundedConstructibleLowerShriek ℓ E.val (relativeAffineLineProj Y)).obj
      (boundedConstructibleTateTwist ℓ E (relativeAffineLine Y) 1 (2 * (1 : ℕ))) ⟶ 𝟙_ _ := by
  classical
  exact if h : ∃ φ, IsAffineLineTrace ℓ Y E φ then h.choose else 0

/-- The trace map of the affine line lifts the finite affine-line traces as soon as some morphism
does. -/
theorem isAffineLineTrace_affineLineTrace_of_exists (h : ∃ φ, IsAffineLineTrace ℓ Y E φ) :
    IsAffineLineTrace ℓ Y E (affineLineTrace ℓ Y E) := by
  classical
  rw [affineLineTrace, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- The groups controlling the uniqueness of lifts of the finite affine-line traces are finite:
after adjunction and étale reading, they are `Hom(Λ[1], Λ) = 0`, through the finite trace
isomorphism `Rp_! Λ(1)[2] ≅ Λ` (`Etale.isIso_affineLineTrace`). -/
theorem finite_shift_hom_affineLineTrace_reduction (n : ℕ) :
    Finite
      ((shiftFunctor _ (1 : ℤ)).obj
          ((boundedConstructibleLowerShriek ℓ E.val (relativeAffineLineProj Y)).obj
            (boundedConstructibleTateTwist ℓ E (relativeAffineLine Y) 1 (2 * (1 : ℕ)))).obj ⟶
        (Mod.comap (integersModPowReduction Y.left ℓ E.val n)).mapDerivedCategory.obj
          ((Mod.extendScalars (integersModPowReduction Y.left ℓ E.val n)).leftDerivedFunctor.obj
            (𝟙_ (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)).obj)) := by
  have := HasCompactification.of_over (relativeAffineLineProj Y)
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) Y.left :=
    HasInvertibleExponent.of_hom Y.hom
  let K := (boundedConstructibleLowerShriek ℓ E.val (relativeAffineLineProj Y)).obj
    (boundedConstructibleTateTwist ℓ E (relativeAffineLine Y) 1 (2 * (1 : ℕ)))
  let L := 𝟙_ (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
  let red := boundedConstructibleIntegersModPowReduction Y.left ℓ E.val n
  let ρ := finiteEtaleReading ℓ E.val n Y
  let ιn := (boundedConstructible (condensedRingObj
    (Profinite.integersModPowRingObj ℓ E.val n) Y.left)).ι
  let Lred := (Mod.extendScalars (integersModPowReduction Y.left ℓ E.val n)).leftDerivedFunctor
  have := Etale.isIso_affineLineTrace (integersModPowCoeff.{u} ℓ E.val n) Y.left
  let eK : ρ.obj (red.obj K) ≅ Etale.constantComplex (integersModPowCoeff.{u} ℓ E.val n) Y.left :=
    (etaleReductionLowerShriekIsoOfCompactification ℓ E.val n
        (compactificationOverField (relativeAffineLineProj Y))).app _ ≪≫
      (Etale.rightDerivedLowerShriek _ (relativeAffineLineProj Y).left).mapIso
        (etaleReductionAffineLineTateTwistIso ℓ Y E n) ≪≫
      asIso (Etale.affineLineTrace (integersModPowCoeff.{u} ℓ E.val n) Y.left)
  let eL : ρ.obj (red.obj L) ≅ Etale.constantComplex (integersModPowCoeff.{u} ℓ E.val n) Y.left :=
    etaleReductionUnitIso ℓ E.val n Y
  have : (ρ.obj (red.obj K)).IsLE 0 := DerivedCategory.TStructure.t.isLE_of_iso eK.symm 0
  have : (ρ.obj (red.obj L)).IsGE 0 := DerivedCategory.TStructure.t.isGE_of_iso eL.symm 0
  have := DerivedCategory.TStructure.t.isLE_shift (ρ.obj (red.obj K)) 0 1 (-1) (by omega)
  have : Subsingleton ((ρ.obj (red.obj K)) ⟦(1 : ℤ)⟧ ⟶ ρ.obj (red.obj L)) :=
    ⟨fun a b ↦ (DerivedCategory.TStructure.t.zero a (-1) 0 (by omega)).trans
      (DerivedCategory.TStructure.t.zero b (-1) 0 (by omega)).symm⟩
  have h₁ : Finite ((ρ.obj (red.obj K)) ⟦(1 : ℤ)⟧ ⟶ ρ.obj (red.obj L)) := inferInstance
  have h₂ := finite_shift_hom_of_finiteEtaleReading (1 : ℤ) h₁
  let A : Lred.obj (K.obj⟦(1 : ℤ)⟧) ≅ ιn.obj ((red.obj K) ⟦(1 : ℤ)⟧) :=
    (Lred.commShiftIso (1 : ℤ)).app K.obj ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso
        ((boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E.val n).app K).symm ≪≫
      ((ιn.commShiftIso (1 : ℤ)).app (red.obj K)).symm
  let B := ((boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E.val n).app L).symm
  have h₃ : Finite (Lred.obj (K.obj⟦(1 : ℤ)⟧) ⟶ Lred.obj L.obj) :=
    @Finite.of_equiv _ _ h₂
      ((ObjectProperty.fullyFaithfulι _).homEquiv.trans (A.homCongr B).symm)
  exact @Finite.of_equiv _ _ h₃
    ((Mod.derivedExtendMapDerivedCategoryAdjunction
      (integersModPowReduction Y.left ℓ E.val n)).homEquiv _ _)

/-- A lift of the finite affine-line traces is unique. -/
theorem eq_of_isAffineLineTrace
    {φ ψ : (boundedConstructibleLowerShriek ℓ E.val (relativeAffineLineProj Y)).obj
      (boundedConstructibleTateTwist ℓ E (relativeAffineLine Y) 1 (2 * (1 : ℕ))) ⟶ 𝟙_ _}
    (hφ : IsAffineLineTrace ℓ Y E φ) (hψ : IsAffineLineTrace ℓ Y E ψ) : φ = ψ := by
  have hL : derivedCompleteIntegers ℓ E.val Y.left
      (𝟙_ (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)).obj := by
    have : IsNoetherian Y.left := isNoetherian_of_locallyOfFiniteType Y.hom
    exact derivedCompleteIntegers_of_boundedConstructible (𝟙_ _ : Dᵇc(Y.left)⟦_⟧).property
  have := fun n : ℕ ↦ finite_shift_hom_affineLineTrace_reduction ℓ Y E (n + 1)
  apply (ObjectProperty.fullyFaithfulι _).map_injective
  refine eq_of_derivedReduction_map_eq (K := ((boundedConstructibleLowerShriek ℓ E.val
    (relativeAffineLineProj Y)).obj
      (boundedConstructibleTateTwist ℓ E (relativeAffineLine Y) 1 (2 * (1 : ℕ)))).obj)
    (L := (𝟙_ (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)).obj) hL fun n ↦ ?_
  have hred : (boundedConstructibleIntegersModPowReduction Y.left ℓ E.val (n + 1)).map φ =
      (boundedConstructibleIntegersModPowReduction Y.left ℓ E.val (n + 1)).map ψ :=
    (finiteEtaleReadingFullyFaithful (etaleOriginReading ℓ E.val (n + 1) Y)).map_injective
      ((hφ n).trans (hψ n).symm)
  let β := (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E.val (n + 1)).symm
  exact (WeilConjectures.map_map_eq_of_comparison β φ).trans
    ((congrArg (fun g ↦ β.hom.app _ ≫ (ObjectProperty.ι _).map g ≫ β.inv.app _) hred).trans
      (WeilConjectures.map_map_eq_of_comparison β ψ).symm)

/-- A lift of the finite affine-line traces is the trace map of the affine line. -/
theorem eq_affineLineTrace_of_isAffineLineTrace
    {φ : (boundedConstructibleLowerShriek ℓ E.val (relativeAffineLineProj Y)).obj
      (boundedConstructibleTateTwist ℓ E (relativeAffineLine Y) 1 (2 * (1 : ℕ))) ⟶ 𝟙_ _}
    (hφ : IsAffineLineTrace ℓ Y E φ) : φ = affineLineTrace ℓ Y E :=
  eq_of_isAffineLineTrace ℓ Y E hφ (isAffineLineTrace_affineLineTrace_of_exists ℓ Y E ⟨φ, hφ⟩)

section Purity

variable {X Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

/-- The unit comparison `𝒪_E ≅ Lf^* 𝒪_E` of the derived pullback. -/
noncomputable abbrev upperStarUnitIso (f : X ⟶ Z) :
    𝟙_ (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) ≅
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f).obj (𝟙_ _) :=
  Functor.Monoidal.εIso _


omit [NeZero (ℓ : k)] in
attribute [local instance] boundedConstructibleBraiding in
/-- At the unit, the purity map `Lf^* 𝒪_E ⊗ Rf^! 𝒪_E ⟶ Rf^! 𝒪_E` is the unit isomorphism
`Lf^* 𝒪_E ≅ 𝒪_E` followed by the left unitor. -/
lemma upperShriekUnitTensorMap_tensorUnit (f : X ⟶ Z) :
    upperShriekUnitTensorMap ℓ E.val f (𝟙_ (Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)) =
      ((upperStarUnitIso ℓ E f).inv ▷ _) ≫
        (λ_ _).hom := by
  rw [upperShriekUnitTensorMap, ← Equiv.eq_symm_apply, Adjunction.homEquiv_counit]
  have hinv : inv (((boundedConstructibleExceptionalProjection ℓ E.val f).app
        ((boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _))).app (𝟙_ _)) =
      (boundedConstructibleLowerShriek ℓ E.val f).map
        (_ ◁ (upperStarUnitIso ℓ E f).inv ≫ (ρ_ _).hom) ≫ (ρ_ _).inv := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [boundedConstructibleExceptionalProjection_unit]
    have hε : Functor.LaxMonoidal.ε
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f) =
      (upperStarUnitIso ℓ E f).hom := rfl
    rw [hε]
    simp only [Category.assoc, ← Functor.map_comp_assoc, whiskerLeft_hom_inv_assoc,
      Iso.inv_hom_id]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  rw [hinv]
  simp only [Category.assoc, Functor.id_obj]
  rw [← rightUnitor_inv_naturality_assoc, ← unitors_inv_equal,
    Iso.inv_hom_id, Category.comp_id, ← Functor.map_comp_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc,
    braiding_rightUnitor]

variable (f : X ⟶ Z) (d : ℕ) [SmoothOfRelativeDimension d f.left]

/-- The twisted pullback of the unit: `Lf^* 𝒪_E ⊗ 𝒪_E(d)[2d] ≅ 𝒪_E(d)[2d]`. -/
noncomputable def twistedUpperStarUnitIso :
    (twistedUpperStar ℓ E f d).obj (𝟙_ _) ≅ boundedConstructibleTateTwist ℓ E X d (2 * d) :=
  whiskerRightIso (upperStarUnitIso ℓ E f).symm _ ≪≫
    λ_ _

/-- At the unit, the purity isomorphism is the orientation. -/
lemma twistedUpperStarUnitIso_inv_comp_smoothPurityIso_hom_app :
    (twistedUpperStarUnitIso ℓ E f d).inv ≫ (smoothPurityIso ℓ E f d).hom.app (𝟙_ _) =
      smoothOrientation ℓ E f d := by
  rw [smoothPurityIso_hom_app, upperShriekUnitTensorMap_tensorUnit]
  simp only [twistedUpperStarUnitIso, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv,
    Category.assoc]
  rw [whisker_exchange_assoc, hom_inv_whiskerRight_assoc, ← leftUnitor_inv_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The **standard purity isomorphism** `γ^std_f = (-1)^d • γ_f` with coefficients in `𝒪_E`,
normalized on the affine line by the trace map (`smoothTrace_standardSmoothPurityIso_affineLine`),
like its finite counterpart `Etale.standardSmoothPurityIso`. -/
noncomputable def standardSmoothPurityIso :
    twistedUpperStar ℓ E f d ≅ boundedConstructibleUpperShriek ℓ E.val f :=
  ((-1 : ℤˣ) ^ d) • smoothPurityIso ℓ E f d

lemma standardSmoothPurityIso_hom_app (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (standardSmoothPurityIso ℓ E f d).hom.app K =
      ((-1 : ℤˣ) ^ d) • (smoothPurityIso ℓ E f d).hom.app K := by
  simp only [standardSmoothPurityIso, Preadditive.smul_iso_hom, Units.smul_def, NatTrans.app_zsmul]

end Purity

section AffineLineOrientation

/-- The canonical finite orientation followed by the exceptional comparison at the unit. -/
lemma etaleReductionSmoothOrientationIso_hom_comp_etaleReductionUpperShriekIso_hom_app
    {X Z : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (f : X ⟶ Z) (d n : ℕ) [SmoothOfRelativeDimension d f.left] :
    have := HasCompactification.of_over f
    have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) Z.left :=
      HasInvertibleExponent.of_hom Z.hom
    have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    (etaleReductionSmoothOrientationIso ℓ E f d n).hom ≫
        ((etaleReductionUpperShriekIso ℓ E.val n f).app (𝟙_ _) ≪≫
          (Etale.rightDerivedUpperShriek _ f.left).mapIso (etaleReductionUnitIso ℓ E.val n Z)).hom =
      ((shiftFunctor _ (2 * d : ℤ)).mapIso
          (etaleReductionIntegralTateTwistIso ℓ E.val n X d ≪≫ (λ_ _).symm)).hom ≫
        (Etale.dualizingComplexTwistShiftIso _ f.left d Z.hom).inv := by
  intro _ _ _
  unfold etaleReductionSmoothOrientationIso
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The canonical finite orientation followed by the exceptional comparison at the unit, as a
composite of morphisms. -/
lemma etaleReductionSmoothOrientationIso_hom_comp_etaleReductionUpperShriekIso_hom_app'
    {X Z : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (f : X ⟶ Z) (d n : ℕ) [SmoothOfRelativeDimension d f.left] :
    have := HasCompactification.of_over f
    have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) Z.left :=
      HasInvertibleExponent.of_hom Z.hom
    have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    (etaleReductionSmoothOrientationIso ℓ E f d n).hom ≫
        (etaleReductionUpperShriekIso ℓ E.val n f).hom.app (𝟙_ _) =
      ((shiftFunctor _ (2 * d : ℤ)).mapIso
          (etaleReductionIntegralTateTwistIso ℓ E.val n X d ≪≫ (λ_ _).symm)).hom ≫
        (Etale.dualizingComplexTwistShiftIso _ f.left d Z.hom).inv ≫
        (Etale.rightDerivedUpperShriek _ f.left).map (etaleReductionUnitIso ℓ E.val n Z).inv := by
  intro _ _ _
  have h :=
    etaleReductionSmoothOrientationIso_hom_comp_etaleReductionUpperShriekIso_hom_app ℓ E f d n
  dsimp only at h
  rw [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at h
  rw [← reassoc_of% h, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- If `S.map φ ≫ β.hom.app U = θ`, where `β` is the mate of `α : L ⋙ T ≅ S ⋙ L'`, then the
counit transpose of `φ` is carried by `T` to `α ≫ L'(θ) ≫ ε'`. -/
lemma _root_.CategoryTheory.Adjunction.map_homEquiv_symm_eq_of_map_comp_eq
    {A B A' B' : Type*} [Category A] [Category B] [Category A'] [Category B']
    (S : A ⥤ A') (T : B ⥤ B') {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
    {L' : A' ⥤ B'} {R' : B' ⥤ A'} {K : A} {U : B} (φ : K ⟶ R.obj U)
    (θ : S.obj K ⟶ R'.obj (T.obj U)) (β : R ⋙ S ≅ T ⋙ R') (h : S.map φ ≫ β.hom.app U = θ)
    (adj' : L' ⊣ R') (α : L ⋙ T ≅ S ⋙ L')
    (hβ : mateEquiv adj adj' (TwoSquare.mk _ _ _ _ α.inv) = β.hom) :
    T.map ((adj.homEquiv _ _).symm φ) = α.hom.app K ≫ L'.map θ ≫ adj'.counit.app (T.obj U) := by
  rw [(purity_orientation_eq_iff_trace_eq adj adj' S T α φ θ).mp (by rw [hβ]; exact h),
    Adjunction.homEquiv_counit]

/-- The smooth trace of the standard purity isomorphism of the affine line at `𝒪_E`, read from
`𝒪_E(1)[2]`, is the opposite of the counit transpose of the orientation. -/
lemma lowerShriek_map_twistedUpperStarUnitIso_inv_comp_smoothTrace_standardSmoothPurityIso :
    (boundedConstructibleLowerShriek ℓ E.val (relativeAffineLineProj Y)).map
        (twistedUpperStarUnitIso ℓ E (relativeAffineLineProj Y) 1).inv ≫
      smoothTrace ℓ E (relativeAffineLineProj Y) 1
        ((standardSmoothPurityIso ℓ E (relativeAffineLineProj Y) 1).app (𝟙_ _)) =
    -((boundedConstructibleUpperShriekAdjunction ℓ E.val (relativeAffineLineProj Y)).homEquiv
      _ _).symm
      (smoothOrientation ℓ E (relativeAffineLineProj Y) 1) := by
  have : (boundedConstructibleLowerShriek ℓ E.val (relativeAffineLineProj Y)).Additive :=
    additive_boundedConstructibleLowerShriek ℓ E.val _
  rw [smoothTrace, Iso.app_hom, standardSmoothPurityIso_hom_app, pow_one, Units.neg_smul,
    one_smul, Functor.map_neg,
    Preadditive.neg_comp, Preadditive.comp_neg, ← Functor.map_comp_assoc,
    twistedUpperStarUnitIso_inv_comp_smoothPurityIso_hom_app, Adjunction.homEquiv_counit]

omit [NeZero (ℓ : k)] in
/-- The finite sign lemma `Etale.lowerShriek_map_leftUnitor_inv_comp_counit_affineLine` for the
coefficients `𝒪_E ⧸ ℓⁿ`. -/
lemma lowerShriek_map_leftUnitor_inv_comp_counit_affineLine (n : ℕ) :
    have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) Y.left :=
      HasInvertibleExponent.of_hom Y.hom
    have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n)
        𝔸(ULift.{u} (Fin 1); Y.left) :=
      HasInvertibleExponent.of_hom (relativeAffineLine Y).hom
    (Etale.rightDerivedLowerShriek _ (relativeAffineLineProj Y).left).map
        ((λ_ (Etale.tateObject (integersModPowCoeff.{u} ℓ E.val n) (relativeAffineLine Y).left
          ((1 : ℕ) : ℤ))).inv⟦2 * ((1 : ℕ) : ℤ)⟧' ≫
          (Etale.dualizingComplexTwistShiftIso _ (relativeAffineLineProj Y).left 1 Y.hom).inv) ≫
      (Etale.rightDerivedUpperShriekAdjunction _ (relativeAffineLineProj Y).left).counit.app
        (𝟙_ _) =
    -((Etale.rightDerivedLowerShriek _ (relativeAffineLineProj Y).left).map
        (eqToHom (by norm_num)) ≫
      Etale.affineLineTrace (integersModPowCoeff.{u} ℓ E.val n) Y.left) := by
  intro _ _
  have : HasCompactification (𝔸(ULift.{u} (Fin 1); Y.left).zeroLocusSubschemeι
      {AffineSpace.coord Y.left (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y.left) ↘ Y.left)) :=
    HasCompactification.of_comp_eq _ _ Y.hom rfl
  exact Etale.lowerShriek_map_leftUnitor_inv_comp_counit_affineLine _ Y.left Y.hom

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] in
/-- The étale reduction modulo `ℓⁿ` is additive. -/
lemma etaleReduction_additive {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℕ) :
    (etaleReduction ℓ E.val n X).Additive := by
  have : (finiteCoefficientDerivedEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E.val n)).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  have := (Mod.derivedExtendMapDerivedCategoryAdjunction
    (integersModPowReduction X.left ℓ E.val n)).left_adjoint_additive_of_hasBinaryProducts
  have : (boundedConstructibleIntegersModPowReduction X.left ℓ E.val n).Additive := by
    dsimp only [boundedConstructibleIntegersModPowReduction]
    infer_instance
  unfold etaleReduction
  infer_instance

/-- If the canonical finite orientations of the affine line are compatible with the change of
level, the opposite of the counit transpose of the orientation lifts the finite affine-line
traces. -/
theorem isAffineLineTrace_neg_homEquiv_symm_smoothOrientation
    (h : CanonicalIntegralOrientationCompatible ℓ E (relativeAffineLineProj Y) 1) :
    IsAffineLineTrace ℓ Y E
      (-((boundedConstructibleUpperShriekAdjunction ℓ E.val (relativeAffineLineProj Y)).homEquiv _
        (𝟙_ (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧))).symm
        (smoothOrientation ℓ E (relativeAffineLineProj Y) 1)) := by
  intro n
  dsimp only
  have := HasCompactification.of_over (relativeAffineLineProj Y)
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) Y.left :=
    HasInvertibleExponent.of_hom Y.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1))
      𝔸(ULift.{u} (Fin 1); Y.left) :=
    HasInvertibleExponent.of_hom (relativeAffineLine Y).hom
  have : HasCompactification (𝔸(ULift.{u} (Fin 1); Y.left).zeroLocusSubschemeι
      {AffineSpace.coord Y.left (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); Y.left) ↘ Y.left)) :=
    HasCompactification.of_comp_eq _ _ Y.hom rfl
  have := etaleReduction_additive ℓ E (X := Y) (n + 1)
  have := commShift_finiteEtaleReading ℓ E.val (n + 1) (relativeAffineLine Y)
  have ho := isIntegralSmoothOrientation_smoothOrientation ℓ E (relativeAffineLineProj Y) 1 h n
  have hG := etaleReductionSmoothOrientationIso_hom_comp_etaleReductionUpperShriekIso_hom_app' ℓ E
    (relativeAffineLineProj Y) 1 (n + 1)
  dsimp only at hG
  have key := Adjunction.map_homEquiv_symm_eq_of_map_comp_eq
    (U := 𝟙_ (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧))
    (etaleReduction ℓ E.val (n + 1) (relativeAffineLine Y)) (etaleReduction ℓ E.val (n + 1) Y)
    (boundedConstructibleUpperShriekAdjunction ℓ E.val (relativeAffineLineProj Y))
    (smoothOrientation ℓ E (relativeAffineLineProj Y) 1) _
    (etaleReductionUpperShriekIso ℓ E.val (n + 1) (relativeAffineLineProj Y)) (by
      change (finiteEtaleReading ℓ E.val (n + 1) (relativeAffineLine Y)).map
        ((boundedConstructibleIntegersModPowReduction _ ℓ E.val (n + 1)).map _) ≫ _ = _
      rw [ho, Category.assoc, Category.assoc, hG])
    (Etale.rightDerivedUpperShriekAdjunction _ (relativeAffineLineProj Y).left)
    (etaleReductionLowerShriekIsoOfCompactification ℓ E.val (n + 1)
      (compactificationOverField (relativeAffineLineProj Y)))
    (etaleReductionUpperShriekIso_hom ℓ E.val (n + 1) (relativeAffineLineProj Y)).symm
  rw [Functor.map_neg, key]
  unfold etaleReductionAffineLineTateTwistIso
  simp only [Functor.map_comp, Category.assoc, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, eqToIso.hom, Iso.app_hom]
  have hfin := neg_eq_iff_eq_neg.mp
    (lowerShriek_map_leftUnitor_inv_comp_counit_affineLine ℓ Y E (n + 1)).symm
  erw [reassoc_of% hfin]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Functor.map_comp, Category.assoc]
  erw [Adjunction.counit_naturality]

/-- **Normalization of the standard purity isomorphism on the affine line, with coefficients in
`𝒪_E`.** For the affine line `p : 𝔸¹_Y ⟶ Y`, the smooth trace `ε_p ∘ Rp_!(γ^std_p)` of the
standard purity isomorphism at `𝒪_E` (`standardSmoothPurityIso`), read from `𝒪_E(1)[2]`, is the
trace map of the affine line (`affineLineTrace`), as soon as the canonical finite orientations of
`p` are compatible with the change of level. -/
theorem smoothTrace_standardSmoothPurityIso_affineLine
    (h : CanonicalIntegralOrientationCompatible ℓ E (relativeAffineLineProj Y) 1) :
    (boundedConstructibleLowerShriek ℓ E.val (relativeAffineLineProj Y)).map
        (twistedUpperStarUnitIso ℓ E (relativeAffineLineProj Y) 1).inv ≫
      smoothTrace ℓ E (relativeAffineLineProj Y) 1
        ((standardSmoothPurityIso ℓ E (relativeAffineLineProj Y) 1).app (𝟙_ _)) =
    affineLineTrace ℓ Y E := by
  rw [lowerShriek_map_twistedUpperStarUnitIso_inv_comp_smoothTrace_standardSmoothPurityIso]
  exact eq_affineLineTrace_of_isAffineLineTrace ℓ Y E
    (isAffineLineTrace_neg_homEquiv_symm_smoothOrientation ℓ Y E h)

end AffineLineOrientation

end PadicIntegersRingObj

end ProEtale.CondensedRing

end AlgebraicGeometry
