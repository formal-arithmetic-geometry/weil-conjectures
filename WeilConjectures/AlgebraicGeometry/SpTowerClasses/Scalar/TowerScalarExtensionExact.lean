/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassChern
public import WeilConjectures.CategoryTheory.DerivedCategory.SingleCounitComparison
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityCoefficientTowersFree
public import WeilConjectures.CategoryTheory.Sites.ConstantSheafFreeAlgebra
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsFlat

/-!
# Scalar extension of towers along `ℤ/ℓ^{n+1} ⟶ O_E/ℓ^{n+1}` is exact

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerClasses.coefficientMap_flat`: the sections of the constant
  sheaf `O_E/ℓ^{n+1}` are flat over those of `ℤ/ℓ^{n+1}`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The ring map `ℤ/ℓ^{n+1} ⟶ O_E/ℓ^{n+1}` underlying the coefficient map. -/
abbrev coefficientRingHom (n : ℕ) :
    ULift.{u + 1} (ZMod (l ^ (n + 1))) →+* ULift.{u + 1} (SpTowerShriek.R l E n) :=
  ULift.ringEquiv.{u, u + 1}.symm.toRingHom.comp
    ((ZMod.castHom (ringChar.dvd (coefficient_annihilates l E n))
      (SpTowerShriek.R l E n)).comp ULift.ringEquiv.{0, u + 1}.toRingHom)

/-- If `O_E/ℓ^{n+1}` is finite, it has a finite basis over `ℤ/ℓ^{n+1}`. -/
theorem exists_bijective_sum_coefficientRingHom (n : ℕ) [Finite (SpTowerShriek.R l E n)] :
    ∃ (ι : Type (u + 1)) (_ : Fintype ι) (b : ι → ULift.{u + 1} (SpTowerShriek.R l E n)),
      Function.Bijective fun a : ι → ULift.{u + 1} (ZMod (l ^ (n + 1))) ↦
        ∑ i, coefficientRingHom l E n (a i) * b i := by
  obtain ⟨d, b₀, hb₀⟩ := exists_bijective_sum_spEllIdeal_quotient l E n
    (ZMod.castHom (ringChar.dvd (coefficient_annihilates l E n)) (SpTowerShriek.R l E n))
  refine ⟨ULift.{u + 1} (Fin d), inferInstance, fun i ↦ ULift.up (b₀ i.down), ?_⟩
  let e : (ULift.{u + 1} (Fin d) → ULift.{u + 1} (ZMod (l ^ (n + 1)))) ≃
      (Fin d → ZMod (l ^ (n + 1))) := Equiv.arrowCongr Equiv.ulift Equiv.ulift
  have h : (fun a : ULift.{u + 1} (Fin d) → ULift.{u + 1} (ZMod (l ^ (n + 1))) ↦
      ∑ i, coefficientRingHom l E n (a i) * ULift.up (b₀ i.down)) =
      Equiv.ulift.symm ∘ (fun a : Fin d → ZMod (l ^ (n + 1)) ↦
        ∑ i, ZMod.castHom (ringChar.dvd (coefficient_annihilates l E n))
          (SpTowerShriek.R l E n) (a i) * b₀ i) ∘ e := by
    funext a
    apply ULift.ext
    change (ULift.ringEquiv (∑ i, coefficientRingHom l E n (a i) * ULift.up (b₀ i.down))) = _
    rw [map_sum]
    exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ ↦ rfl)
  rw [h]
  exact Equiv.ulift.symm.bijective.comp (hb₀.comp e.bijective)

/-- The sections of the constant sheaf `O_E/ℓ^{n+1}` are flat over those of `ℤ/ℓ^{n+1}`. -/
theorem coefficientMap_flat (T : Scheme.{u}) (n : ℕ) [Finite (SpTowerShriek.R l E n)]
    (U : T.ProEtᵒᵖ) :
    Module.Flat ((Rlevel l T n).obj.obj U)
      ((ModuleCat.restrictScalars ((coefficientMap l E T n).hom.app U).hom).obj
        (ModuleCat.of _ (((Arings l E T).obj (op n)).obj.obj U))) := by
  obtain ⟨ι, _, b, hb⟩ := exists_bijective_sum_coefficientRingHom l E n
  let J := Scheme.ProEt.topology T
  let A := ULift.{u + 1} (ZMod (l ^ (n + 1)))
  let A' := ULift.{u + 1} (SpTowerShriek.R l E n)
  let σ := constantAlgebraMap J A A' (coefficientRingHom l E n)
  have hL := constantSheaf_bijective_sum_basis J A A' (coefficientRingHom l E n) b hb U
  let L : (ι → (realizationRing J A).obj.obj U) →ₗ[(realizationRing J A).obj.obj U]
      (ModuleCat.restrictScalars (σ.hom.app U).hom).obj
        (ModuleCat.of _ ((realizationRing J A').obj.obj U)) :=
    { toFun := fun r ↦ ∑ i, σ.hom.app U (r i) * constantSection J A' U (b i)
      map_add' := fun r s ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a r ↦ by
        change ∑ i, σ.hom.app U (a * r i) * constantSection J A' U (b i) =
          σ.hom.app U a * ∑ i, σ.hom.app U (r i) * constantSection J A' U (b i)
        simp only [map_mul, Finset.mul_sum, mul_assoc] }
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective L hL).symm

/-- On the sections at level `n`, the coefficient system map is the coefficient map at level `n`. -/
theorem coefficientSystemMap_app (T : Scheme.{u}) (n : ℕ) (U : T.ProEtᵒᵖ) :
    (coefficientSystemMap l E T).hom.app (op (n, U.unop)) =
      (coefficientMap l E T n).hom.app U :=
  (SemilinearSections.systemMap_existsUnique.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
    (fun n ↦ (Rrings l T).obj (op n)) (fun n ↦ (Rrings l T).map (homOfLE (Nat.le_succ n)).op)
    (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T)
    (coefficientMap l E T) (coefficientMap_transition l E T)).exists.choose_spec n U

/-- The sections of the coefficient tower `O_E/ℓ^{•+1}` on the sequence site are flat over those
of `ℤ/ℓ^{•+1}`. -/
theorem coefficientSystemMap_flat (T : Scheme.{u}) [∀ n, Finite (SpTowerShriek.R l E n)]
    (X : (ℕ × T.ProEt)ᵒᵖ) :
    Module.Flat (((SemilinearSections.systemRing.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
        (fun n ↦ (Rrings l T).obj (op n))
        (fun n ↦ (Rrings l T).map (homOfLE (Nat.le_succ n)).op)).obj.obj X))
      ((ModuleCat.restrictScalars ((coefficientSystemMap l E T).hom.app X).hom).obj
        (ModuleCat.of _ ((SemilinearSections.systemRing.{u + 1, u, u + 1}
          (Scheme.ProEt.topology T) (SpTowerShriek.B l E T)
          (SpTowerShriek.tau l E T)).obj.obj X))) := by
  have hφ := coefficientSystemMap_app l E T
  obtain ⟨⟨n, U⟩⟩ := X
  have h : (coefficientSystemMap l E T).hom.app (op (n, U)) =
      (coefficientMap l E T n).hom.app (op U) := hφ n (op U)
  rw [h]
  exact coefficientMap_flat l E T n (op U)

variable {l E} in
/-- Scalar extension of towers along `ℤ/ℓ^{•+1} ⟶ O_E/ℓ^{•+1}` preserves monomorphisms. -/
theorem scalarExtension_mono {T : Scheme.{u}} [∀ n, Finite (SpTowerShriek.R l E n)]
    (c : Chern l E T) {M N : Systems T (Rrings l T)} (f : M ⟶ N) [Mono f] :
    Mono (c.scalar.model.E.map f) := by
  have := SheafOfModules.mono_changeOfRingsHom (coefficientSystemMap l E T)
    (coefficientSystemMap_flat l E T) f
  rw [c.scalar.model.map_eq]
  infer_instance

variable {l E} in
/-- Scalar extension of towers along `ℤ/ℓ^{•+1} ⟶ O_E/ℓ^{•+1}` is exact. -/
theorem scalarExtension_exact {T : Scheme.{u}} [∀ n, Finite (SpTowerShriek.R l E n)]
    (c : Chern l E T) :
    PreservesFiniteLimits c.scalar.model.E ∧ PreservesFiniteColimits c.scalar.model.E := by
  have : PreservesColimitsOfSize.{0, 0} c.scalar.model.E :=
    c.scalar.ordinaryAdjunction.leftAdjoint_preservesColimits
  have hc : PreservesFiniteColimits c.scalar.model.E :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  refine (((Functor.exact_tfae c.scalar.model.E).out 1 4).1 fun S hS ↦ ?_)
  have := hS.mono_f
  have := hS.epi_g
  have : Mono (S.map c.scalar.model.E).f := scalarExtension_mono c S.f
  have : Epi (S.map c.scalar.model.E).g := by
    change Epi (c.scalar.model.E.map S.g)
    infer_instance
  exact ⟨hS.exact.map_of_epi_of_preservesCokernel _ inferInstance inferInstance⟩

variable {l E} in
/-- The derived scalar extension of towers is computed by the ordinary one on every complex. -/
theorem isIso_scalar_epsilon {T : Scheme.{u}} [∀ n, Finite (SpTowerShriek.R l E n)]
    (c : Chern l E T) : IsIso c.scalar.model.ε := by
  have := (scalarExtension_exact c).1
  have := (scalarExtension_exact c).2
  have := c.scalar.model.universal
  exact DerivedCategory.isIso_counit_of_exact c.scalar.model.ε

end AlgebraicGeometry.ProEtale.SpTowerClasses
