/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersShift
import WeilConjectures.AlgebraicGeometry.ProEtale.Bounded.ProEtaleBoundedConstructibleTriangulated
import WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport
import all WeilConjectures.AlgebraicGeometry.Finite.FiniteCtfTriangulated

/-!
# Constructible coefficient towers form a triangulated subcategory

We show that the constructible finite-Tor coefficient towers `spConstructibleTorTowers l E T D`
form a triangulated subcategory of the derived category of coefficient towers.

## Main statements

* `AlgebraicGeometry.Scheme.HasProEtaleTorAmplitude.of_distinguished₂`: pro-étale Tor amplitude
  in a fixed interval satisfies the two-out-of-three property for distinguished triangles.
* `AlgebraicGeometry.ProEtale.spFiniteConstructibleTor_ext₂`: finite-level `D^b_ctf` is closed
  under extensions.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.spConstructibleTorTowers_ext₂`: constructible
  towers are closed under extensions.
* The instance `(spConstructibleTorTowers l E T D).IsTriangulated`.
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace AlgebraicGeometry.Scheme

/-- Pro-étale Tor amplitude is monotone in the interval. -/
theorem HasProEtaleTorAmplitude.mono {Y : Scheme.{u}} {A : Type u} [CommRing A]
    {K : proEtaleDerivedCategory Y A} {a b c d : ℤ} (h : HasProEtaleTorAmplitude Y A K a b)
    (hc : c ≤ a) (hd : b ≤ d) : HasProEtaleTorAmplitude Y A K c d :=
  amplitude_mono Y A h hc hd

/-- If the outer vertices of a distinguished triangle have pro-étale Tor amplitude in `[a, b]`,
then so does the middle vertex. -/
theorem HasProEtaleTorAmplitude.of_distinguished₂ {Y : Scheme.{u}} {A : Type u} [CommRing A]
    (Tr : Triangle (proEtaleDerivedCategory Y A)) (hT : Tr ∈ distTriang _) {a b : ℤ}
    (h₁ : HasProEtaleTorAmplitude Y A Tr.obj₁ a b)
    (h₃ : HasProEtaleTorAmplitude Y A Tr.obj₃ a b) :
    HasProEtaleTorAmplitude Y A Tr.obj₂ a b := by
  refine ⟨h₁.1, fun L P hL f hf hP M i hi ↦ ?_⟩
  obtain ⟨F, _, _, hcomp⟩ := tensor_functor Y A M
  obtain ⟨e⟩ := hL
  obtain ⟨q⟩ := hcomp L P f hf hP
  have hz := (DerivedCategory.HomologySequence.exact₂ (F.mapTriangle.obj Tr)
    (F.map_distinguished Tr hT) i).isZero_of_both_isZero
    (tensor_homology_vanishes Y A Tr.obj₁ a b M F hcomp h₁ i hi)
    (tensor_homology_vanishes Y A Tr.obj₃ a b M F hcomp h₃ i hi)
  exact hz.of_iso ((DerivedCategory.homologyFunctor (torModules Y A) i).mapIso
    (q.symm ≪≫ F.mapIso e))

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (T : Scheme.{u})

/-- If the outer vertices of a distinguished triangle in `D(T, A)` have vanishing `i`-th
cohomology sheaf, then so does the middle vertex. -/
theorem proEtaleDerivedCategory_homology_isZero_obj₂ {T : Scheme.{u}} {A : Type u} [CommRing A]
    (Tr : Triangle (Scheme.proEtaleDerivedCategory T A)) (hT : Tr ∈ distTriang _) (i : ℤ)
    (h₁ : IsZero ((@DerivedCategory.homologyFunctor
      (Scheme.proEtaleRingModules T (Scheme.proEtaleConstantRing T A))
      _ _ (HasDerivedCategory.standard _) i).obj Tr.obj₁))
    (h₃ : IsZero ((@DerivedCategory.homologyFunctor
      (Scheme.proEtaleRingModules T (Scheme.proEtaleConstantRing T A))
      _ _ (HasDerivedCategory.standard _) i).obj Tr.obj₃)) :
    IsZero ((@DerivedCategory.homologyFunctor
      (Scheme.proEtaleRingModules T (Scheme.proEtaleConstantRing T A))
      _ _ (HasDerivedCategory.standard _) i).obj Tr.obj₂) :=
  (DerivedCategory.HomologySequence.exact₂ Tr hT i).isZero_of_both_isZero h₁ h₃

/-- Uniformly bounded cohomology has finite support. -/
private theorem finite_homology_support_of_bounded {T : Scheme.{u}} {A : Type u} [CommRing A]
    {K : Scheme.proEtaleDerivedCategory T A} {a b : ℤ}
    (hz : ∀ i : ℤ, (i < a ∨ b < i) → IsZero ((@DerivedCategory.homologyFunctor
      (Scheme.proEtaleRingModules T (Scheme.proEtaleConstantRing T A))
      _ _ (HasDerivedCategory.standard _) i).obj K)) :
    Set.Finite {i : ℤ | ¬ IsZero ((@DerivedCategory.homologyFunctor
      (Scheme.proEtaleRingModules T (Scheme.proEtaleConstantRing T A))
      _ _ (HasDerivedCategory.standard _) i).obj K)} :=
  (Set.finite_Icc a b).subset fun i hi ↦ by
    by_contra h
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
    exact hi (hz i h)

/-- Finite-level `D^b_ctf` is invariant under isomorphism. -/
private theorem spFiniteConstructibleTor_of_iso' {T : Scheme.{u}} (A : Type u) [CommRing A]
    [Finite A] {K L : Scheme.proEtaleDerivedCategory T A} (e : K ≅ L)
    (h : spFiniteConstructibleTor T A K) : spFiniteConstructibleTor T A L := by
  obtain ⟨⟨a, b, hab, hz⟩, hc, c, d, ht⟩ := h
  obtain ⟨hPi, -⟩ := Scheme.proEtale_bounded_constructible_isTriangulated T A
  refine ⟨⟨a, b, hab, fun i hi ↦ (hz i hi).of_iso ?_⟩,
    (hPi.of_iso e ⟨finite_homology_support_of_bounded hz, hc⟩).2, c, d,
    Scheme.HasProEtaleTorAmplitude.of_iso e ht⟩
  exact (@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).mapIso e.symm

/-- A zero object lies in finite-level `D^b_ctf` and has Tor amplitude in `[0, 0]`. -/
private theorem spFiniteConstructibleTor_of_isZero' {T : Scheme.{u}} (A : Type u) [CommRing A]
    [Finite A] {K : Scheme.proEtaleDerivedCategory T A} (hK : IsZero K) :
    spFiniteConstructibleTor T A K ∧ Scheme.HasProEtaleTorAmplitude T A K 0 0 := by
  obtain ⟨hPi, hPt⟩ := Scheme.proEtale_bounded_constructible_isTriangulated T A
  have hamp : Scheme.HasProEtaleTorAmplitude T A K 0 0 := by
    refine ⟨le_rfl, fun L P hL f hf hP M i _ ↦ ?_⟩
    obtain ⟨F, _, _, hcomp⟩ := Scheme.tensor_functor T A M
    obtain ⟨e⟩ := hL
    obtain ⟨q⟩ := hcomp L P f hf hP
    exact ((DerivedCategory.homologyFunctor (Scheme.torModules T A) i).map_isZero
      (F.map_isZero (hK.of_iso e))).of_iso
      ((DerivedCategory.homologyFunctor (Scheme.torModules T A) i).mapIso q.symm)
  obtain ⟨Z, hZ, hPZ⟩ := hPt.exists_zero
  exact ⟨⟨⟨0, 0, le_rfl, fun i _ ↦
      (@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).map_isZero hK⟩,
    (hPi.of_iso (hZ.iso hK) hPZ).2, 0, 0, hamp⟩, hamp⟩

/-- Finite-level `D^b_ctf` is closed under extensions. -/
theorem spFiniteConstructibleTor_ext₂ {T : Scheme.{u}} (A : Type u) [CommRing A] [Finite A]
    (Tr : Triangle (Scheme.proEtaleDerivedCategory T A)) (hT : Tr ∈ distTriang _)
    (h₁ : spFiniteConstructibleTor T A Tr.obj₁)
    (h₃ : spFiniteConstructibleTor T A Tr.obj₃) :
    spFiniteConstructibleTor T A Tr.obj₂ := by
  obtain ⟨⟨a₁, b₁, hab₁, hz₁⟩, hc₁, c₁, d₁, ht₁⟩ := h₁
  obtain ⟨⟨a₃, b₃, hab₃, hz₃⟩, hc₃, c₃, d₃, ht₃⟩ := h₃
  obtain ⟨hPi, hPt⟩ := Scheme.proEtale_bounded_constructible_isTriangulated T A
  obtain ⟨Y, hY, ⟨e⟩⟩ := hPt.ext₂' Tr hT
    ⟨finite_homology_support_of_bounded hz₁, hc₁⟩ ⟨finite_homology_support_of_bounded hz₃, hc₃⟩
  refine ⟨⟨min a₁ a₃, max b₁ b₃, by omega, fun i hi ↦
      proEtaleDerivedCategory_homology_isZero_obj₂ Tr hT i (hz₁ i (by omega))
        (hz₃ i (by omega))⟩,
    (hPi.of_iso e.symm hY).2,
    min c₁ c₃, max d₁ d₃, Scheme.HasProEtaleTorAmplitude.of_distinguished₂ Tr hT
      (Scheme.HasProEtaleTorAmplitude.mono ht₁ (min_le_left _ _) (le_max_left _ _))
      (Scheme.HasProEtaleTorAmplitude.mono ht₃ (min_le_right _ _) (le_max_right _ _))⟩

/-- Level evaluation on derived coefficient towers is a triangulated functor. -/
instance isTriangulated_spDerivedCoefficientEvaluation
    (D : SpCoefficientTowersAbelian l E T) (m : ℕ) :
    (spDerivedCoefficientEvaluation l E T D m).IsTriangulated := by
  let := D.hasDerived
  let : (spCoefficientEvaluation l E T D.equivalence m).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact @Functor.instIsTriangulatedDerivedCategoryMapDerivedCategory _ _ _ D.hasDerived _ _ _
    (HasDerivedCategory.standard _) _ _ (D.evaluationLimits m) (D.evaluationColimits m)

namespace SpTowerCalculus

/-- Constructible towers are closed under isomorphisms. -/
instance (D : SpCoefficientTowersAbelian l E T) :
    (spConstructibleTorTowers l E T D).IsClosedUnderIsomorphisms where
  of_iso {_ _} e := fun ⟨hlev, a, b, c, d, hab, hcd, hu⟩ ↦
    ⟨fun n ↦ spFiniteConstructibleTor_of_iso' _
        ((spDerivedCoefficientEvaluation l E T D n).mapIso e) (hlev n),
      a, b, c, d, hab, hcd, fun n ↦
        ⟨fun i hi ↦ ((hu n).1 i hi).of_iso
          ((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).mapIso
            ((spDerivedCoefficientEvaluation l E T D n).mapIso e).symm),
          Scheme.HasProEtaleTorAmplitude.of_iso
            ((spDerivedCoefficientEvaluation l E T D n).mapIso e) (hu n).2⟩⟩

/-- Constructible towers are closed under extensions. -/
theorem spConstructibleTorTowers_ext₂ {T : Scheme.{u}} (D : SpCoefficientTowersAbelian l E T)
    (Tr : Triangle (spDerivedCoefficientTowers l E T D)) (hT : Tr ∈ distTriang _)
    (h₁ : spConstructibleTorTowers l E T D Tr.obj₁)
    (h₃ : spConstructibleTorTowers l E T D Tr.obj₃) :
    spConstructibleTorTowers l E T D Tr.obj₂ := by
  obtain ⟨hlev₁, a₁, b₁, c₁, d₁, hab₁, hcd₁, hu₁⟩ := h₁
  obtain ⟨hlev₃, a₃, b₃, c₃, d₃, hab₃, hcd₃, hu₃⟩ := h₃
  have hT' (n : ℕ) := (spDerivedCoefficientEvaluation l E T D n).map_distinguished Tr hT
  refine ⟨fun n ↦ spFiniteConstructibleTor_ext₂ _ _ (hT' n) (hlev₁ n) (hlev₃ n),
    min a₁ a₃, max b₁ b₃, min c₁ c₃, max d₁ d₃, by omega, by omega, fun n ↦
      ⟨fun i hi ↦ proEtaleDerivedCategory_homology_isZero_obj₂ _ (hT' n) i
        ((hu₁ n).1 i (by omega)) ((hu₃ n).1 i (by omega)),
      Scheme.HasProEtaleTorAmplitude.of_distinguished₂ _ (hT' n)
        (Scheme.HasProEtaleTorAmplitude.mono (hu₁ n).2 (min_le_left _ _) (le_max_left _ _))
        (Scheme.HasProEtaleTorAmplitude.mono (hu₃ n).2 (min_le_right _ _)
          (le_max_right _ _))⟩⟩

/-- Zero objects are constructible towers. -/
theorem spConstructibleTorTowers_of_isZero {T : Scheme.{u}} (D : SpCoefficientTowersAbelian l E T)
    {K : spDerivedCoefficientTowers l E T D} (hK : IsZero K) :
    spConstructibleTorTowers l E T D K := by
  have h (n : ℕ) := spFiniteConstructibleTor_of_isZero' _
    ((spDerivedCoefficientEvaluation l E T D n).map_isZero hK)
  exact ⟨fun n ↦ (h n).1, 0, 0, 0, 0, le_rfl, le_rfl, fun n ↦
    ⟨fun i _ ↦
      (@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).map_isZero
        ((spDerivedCoefficientEvaluation l E T D n).map_isZero hK), (h n).2⟩⟩

/-- Constructible towers form a triangulated subcategory. -/
instance (D : SpCoefficientTowersAbelian l E T) :
    (spConstructibleTorTowers l E T D).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, spConstructibleTorTowers_of_isZero l E D (isZero_zero _)⟩
  isStableUnderShiftBy n := ⟨fun _ hK ↦ spConstructibleTorTowers_shift l E D hK n⟩
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' fun Tr hT h₁ h₃ ↦
    spConstructibleTorTowers_ext₂ l E D Tr hT h₁ h₃

/-- Constructible towers are closed under cones. -/
theorem spConstructibleTorTowers_ext₃ {T : Scheme.{u}} (D : SpCoefficientTowersAbelian l E T)
    (Tr : Triangle (spDerivedCoefficientTowers l E T D)) (hT : Tr ∈ distTriang _)
    (h₁ : spConstructibleTorTowers l E T D Tr.obj₁)
    (h₂ : spConstructibleTorTowers l E T D Tr.obj₂) :
    spConstructibleTorTowers l E T D Tr.obj₃ :=
  ObjectProperty.ext_of_isTriangulatedClosed₃ _ Tr hT h₁ h₂

/-- Constructible towers are closed under binary biproducts. -/
theorem spConstructibleTorTowers_biprod {T : Scheme.{u}} (D : SpCoefficientTowersAbelian l E T)
    {X Y : spDerivedCoefficientTowers l E T D} (hX : spConstructibleTorTowers l E T D X)
    (hY : spConstructibleTorTowers l E T D Y) :
    spConstructibleTorTowers l E T D (X ⊞ Y) :=
  spConstructibleTorTowers_ext₂ l E D _ (binaryBiproductTriangle_distinguished X Y) hX hY

end SpTowerCalculus

end AlgebraicGeometry.ProEtale
