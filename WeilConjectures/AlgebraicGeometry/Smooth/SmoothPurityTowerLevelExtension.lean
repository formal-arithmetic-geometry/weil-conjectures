/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityNormalizedTowers
public import WeilConjectures.Algebra.Homology.System.SystemSingleDerivedEvaluation
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import all WeilConjectures.AlgebraicGeometry.Finite.FiniteCtfTriangulated
import all WeilConjectures.AlgebraicGeometry.Constructible.ConstructibleSingleSupport

/-!
# The left adjoint of level evaluation on coefficient towers

For a scheme `T` and the coefficient tower data `D`, the exact level evaluation
`D(T, 𝒪_E/ℓ^•) ⥤ D(T, 𝒪_E/ℓ^{n+1})` has a left adjoint `L_n`: the derived extension from one
coefficient level, whose level `m ≤ n` is the derived scalar extension along
`𝒪_E/ℓ^{n+1} → 𝒪_E/ℓ^{m+1}` and whose levels above `n` vanish.

## Main results

* `AlgebraicGeometry.ProEtale.spDerivedCoefficientLevelAdjunction`: the adjunction
  `L_n ⊣ Ev_n`.
* `AlgebraicGeometry.ProEtale.spDerivedCoefficientEvaluation_isRightAdjoint`: level evaluation is a
  right adjoint.
* `AlgebraicGeometry.ProEtale.spConstructibleTorTowers_levelExtension_obj`: `L_n` sends an object of
  `D^b_ctf(T, 𝒪_E/ℓ^{n+1})` to a constructible tower.

## Implementation details

The constructibility statement is reduced to the finite-level statement that derived scalar
extension along `𝒪_E/ℓ^{n+1} → 𝒪_E/ℓ^{m+1}` preserves constructibility of cohomology and Tor
amplitude (`spFiniteConstructibleTor_systemDerivedTensor`), which is not formalised.
-/

@[expose] public noncomputable section

set_option autoImplicit false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (T : Scheme.{u})
  (D : SpCoefficientTowersAbelian l E T)

/-- The derived equivalence of coefficient towers with strict semilinear systems. -/
def spDerivedCoefficientSystemEquivalence :
    spDerivedCoefficientTowers l E T D ≌
      DerivedCategory (SheafOfModules.StrictRingSystem.{u + 1, u, u + 1}
        (spCoefficientCommRings l E T)) :=
  letI := D.hasDerived
  letI := D.equivalenceAdditive
  D.equivalence.mapDerivedCategory

/-- The left adjoint `L_n` of level evaluation: derived extension from the level `n`. -/
def spDerivedCoefficientLevelExtension (n : ℕ) :
    Scheme.proEtaleDerivedCategory T
        (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) ⥤
      spDerivedCoefficientTowers l E T D :=
  (SheafOfModules.systemSingleDerivedExtension (spCoefficientCommRings l E T) n
    D.scalar D.tensor).derived ⋙ (spDerivedCoefficientSystemEquivalence l E T D).inverse

/-- The adjunction `L_n ⊣ Ev_n` between the derived extension from level `n` and level
evaluation. -/
def spDerivedCoefficientLevelAdjunction (n : ℕ) :
    spDerivedCoefficientLevelExtension l E T D n ⊣ spDerivedCoefficientEvaluation l E T D n :=
  letI := D.hasDerived
  letI := D.equivalenceAdditive
  ((SheafOfModules.systemSingleDerivedExtension (spCoefficientCommRings l E T) n
    D.scalar D.tensor).adjunction.comp
      (spDerivedCoefficientSystemEquivalence l E T D).symm.toAdjunction).ofNatIsoRight
    (Functor.mapDerivedCategoryCompIso D.equivalence.functor
      (SheafOfModules.systemEvaluation (spCoefficientCommRings l E T) n))

/-- Level evaluation on the derived category of coefficient towers is a right adjoint. -/
theorem spDerivedCoefficientEvaluation_isRightAdjoint (n : ℕ) :
    (spDerivedCoefficientEvaluation l E T D n).IsRightAdjoint :=
  (spDerivedCoefficientLevelAdjunction l E T D n).isRightAdjoint

/-- The level `m` of `L_n M` is the level `m` of the derived extension of `M` in strict
systems. -/
def spDerivedCoefficientEvaluationLevelExtensionIso (n m : ℕ)
    (M : Scheme.proEtaleDerivedCategory T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1))) :
    (spDerivedCoefficientEvaluation l E T D m).obj
        ((spDerivedCoefficientLevelExtension l E T D n).obj M) ≅
      (SheafOfModules.derivedSystemEvaluation (spCoefficientCommRings l E T) m).obj
        ((SheafOfModules.systemSingleDerivedExtension (spCoefficientCommRings l E T) n
          D.scalar D.tensor).derived.obj M) :=
  letI := D.hasDerived
  letI := D.equivalenceAdditive
  (Functor.mapDerivedCategoryCompIso D.equivalence.functor
      (SheafOfModules.systemEvaluation (spCoefficientCommRings l E T) m)).symm.app _ ≪≫
    (SheafOfModules.derivedSystemEvaluation (spCoefficientCommRings l E T) m).mapIso
      ((spDerivedCoefficientSystemEquivalence l E T D).counitIso.app _)

section Constructibility

variable {T}

/-- Membership in `D^b_ctf` is invariant under isomorphism. -/
theorem spFiniteConstructibleTor_of_iso (A : Type u) [CommRing A] [Finite A]
    {K L : Scheme.proEtaleDerivedCategory T A} (e : K ≅ L)
    (h : spFiniteConstructibleTor T A K) : spFiniteConstructibleTor T A L := by
  obtain ⟨⟨a, b, hab, hz⟩, hc, c, d, ht⟩ := h
  refine ⟨⟨a, b, hab, fun i hi ↦ (hz i hi).of_iso ?_⟩, fun i ↦ ?_, c, d, ht.of_iso e⟩
  · exact (@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).mapIso e.symm
  · exact Scheme.constructible_of_iso T A
      ((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).mapIso e) (hc i)

/-- A zero object lies in `D^b_ctf` and has Tor amplitude in every interval. -/
theorem spFiniteConstructibleTor_of_isZero (A : Type u) [CommRing A] [Finite A]
    {K : Scheme.proEtaleDerivedCategory T A} (hK : Limits.IsZero K) {c d : ℤ} (hcd : c ≤ d) :
    spFiniteConstructibleTor T A K ∧ Scheme.HasProEtaleTorAmplitude T A K c d := by
  have hH (i : ℤ) : Limits.IsZero
      ((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).obj K) :=
    (@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).map_isZero hK
  have hamp : Scheme.HasProEtaleTorAmplitude T A K c d := by
    refine ⟨hcd, ?_⟩
    intro L P hL f hf hP M i _hi
    obtain ⟨F, _, _, hcomp⟩ := Scheme.tensor_functor T A M
    obtain ⟨e⟩ := hL
    obtain ⟨q⟩ := hcomp L P f hf hP
    have hz := F.map_isZero (hK.of_iso e)
    exact ((DerivedCategory.homologyFunctor (Scheme.torModules T A) i).map_isZero hz).of_iso
      ((DerivedCategory.homologyFunctor (Scheme.torModules T A) i).mapIso q.symm)
  exact ⟨⟨⟨0, 0, le_rfl, fun i _ ↦ hH i⟩,
    fun i ↦ Scheme.constructibleProEtale_of_isZero T A _ (hH i), c, d, hamp⟩, hamp⟩

/-- **Derived scalar extension preserves `D^b_ctf`.** For `T` separated and of finite type over a
field `k` and `m ≤ n`, derived scalar extension along `𝒪_E/ℓ^{n+1} → 𝒪_E/ℓ^{m+1}` sends an
object of `D^b_ctf(T, 𝒪_E/ℓ^{n+1})` with Tor amplitude in `[c, d]` to an object of
`D^b_ctf(T, 𝒪_E/ℓ^{m+1})` with Tor amplitude in `[c, d]`. -/
theorem spFiniteConstructibleTor_systemDerivedTensor (k : Type u) [Field k]
    [T.Over (Spec (.of k))] [IsSeparated (T ↘ Spec (.of k))]
    [LocallyOfFiniteType (T ↘ Spec (.of k))] [QuasiCompact (T ↘ Spec (.of k))]
    {m n : ℕ} (h : m ≤ n)
    (M : Scheme.proEtaleDerivedCategory T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)))
    (hM : spFiniteConstructibleTor T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) M)
    {c d : ℤ} (hTor : Scheme.HasProEtaleTorAmplitude T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) M c d) :
    spFiniteConstructibleTor T (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1))
        ((SheafOfModules.systemDerivedTensor D.scalar (spCoefficientCommRings l E T) h).obj M) ∧
      Scheme.HasProEtaleTorAmplitude T
        (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1))
        ((SheafOfModules.systemDerivedTensor D.scalar (spCoefficientCommRings l E T) h).obj M)
        c d := by
  sorry

/-- **`L_n` preserves constructibility.** For `T` separated and of finite type over a field `k`,
the derived extension from level `n` sends an object of `D^b_ctf(T, 𝒪_E/ℓ^{n+1})` to a
constructible tower. -/
theorem spConstructibleTorTowers_levelExtension_obj (k : Type u) [Field k]
    [T.Over (Spec (.of k))] [IsSeparated (T ↘ Spec (.of k))]
    [LocallyOfFiniteType (T ↘ Spec (.of k))] [QuasiCompact (T ↘ Spec (.of k))] (n : ℕ)
    (M : Scheme.proEtaleDerivedCategory T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)))
    (hM : spFiniteConstructibleTor T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) M) :
    spConstructibleTorTowers l E T D ((spDerivedCoefficientLevelExtension l E T D n).obj M) := by
  obtain ⟨c, d, hcd⟩ := hM.2.2
  have hlev (m : ℕ) :
      spFiniteConstructibleTor T
          (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1))
          ((spDerivedCoefficientEvaluation l E T D m).obj
            ((spDerivedCoefficientLevelExtension l E T D n).obj M)) ∧
        Scheme.HasProEtaleTorAmplitude T
          (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1))
          ((spDerivedCoefficientEvaluation l E T D m).obj
            ((spDerivedCoefficientLevelExtension l E T D n).obj M)) c d := by
    by_cases hm : m ≤ n
    · obtain ⟨h₁, h₂⟩ := spFiniteConstructibleTor_systemDerivedTensor l E D k hm M hM hcd
      let e := spDerivedCoefficientEvaluationLevelExtensionIso l E T D n m M ≪≫
        (SheafOfModules.systemSingleDerivedBelow (spCoefficientCommRings l E T) hm
          D.scalar D.tensor).app M
      exact ⟨spFiniteConstructibleTor_of_iso _ e.symm h₁, h₂.of_iso e.symm⟩
    · exact spFiniteConstructibleTor_of_isZero _
        ((SheafOfModules.systemSingleDerivedAbove D.scalar D.tensor
          (spCoefficientCommRings l E T) m n (Nat.lt_of_not_ge hm) M).of_iso
          (spDerivedCoefficientEvaluationLevelExtensionIso l E T D n m M)) hcd.1
  refine ⟨fun m ↦ (hlev m).1, c, d, c, d, hcd.1, hcd.1, fun m ↦ ⟨fun i hi ↦ ?_, (hlev m).2⟩⟩
  by_contra hne
  have := Scheme.proEtaleCohomologicalSupport_subset_of_hasProEtaleTorAmplitude _ _ _ c d
    (hlev m).2 hne
  rw [Set.mem_Icc] at this
  omega

end Constructibility

end AlgebraicGeometry.ProEtale
