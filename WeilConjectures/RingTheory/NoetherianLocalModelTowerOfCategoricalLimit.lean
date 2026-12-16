/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.RingTheory.NoetherianLocalModelTower
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.RingTheory.EssentialFiniteness
import WeilConjectures.RingTheory.TensorLocalizationTowerTransition
import WeilConjectures.RingTheory.LocalizedModuleOfLiftedTensorComparison
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Noetherian local model towers from categorical limit systems

An already specified categorical system of Noetherian local models, with the required transition
and limit localizations, gives a Noetherian local model tower.

## Implementation details

The elementwise clauses follow because the forgetful functors from commutative rings and abelian
groups to types preserve filtered colimits. The base transition localization is obtained by
base-changing the middle-ring transition localization and composing with the top-ring one; the
limit module localization uses localization-tensor compatibility and tensor associativity.

## References

* [Stacks, Tag 00R7] (first two paragraphs of the proof)
* [Stacks, Tag 00QU]
* [Stacks, Tag 00QV]
* [Stacks, Tag 00QX]
-/

@[expose] public section

universe u v w t

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Module

private theorem directedSystem_commRingCat {Λ : Type*} [Preorder Λ] (A : Λ ⥤ CommRingCat.{u}) :
    DirectedSystem (fun i ↦ A.obj i) (fun _ _ h ↦ (A.map (homOfLE h)).hom) := by
  constructor
  · intro i x
    change (A.map (𝟙 i)).hom x = x
    simp
  · intro k j i hij hjk x
    change (A.map (homOfLE hij) ≫ A.map (homOfLE hjk)).hom x = _
    rw [← A.map_comp]
    rfl

private theorem directedSystem_addCommGrpCat {Λ : Type*} [Preorder Λ]
    (D : Λ ⥤ AddCommGrpCat.{u}) :
    DirectedSystem (fun i ↦ D.obj i) (fun _ _ h ↦ (D.map (homOfLE h)).hom) := by
  constructor
  · intro i x
    change (D.map (𝟙 i)).hom x = x
    simp
  · intro k j i hij hjk x
    change (D.map (homOfLE hij) ≫ D.map (homOfLE hjk)).hom x = _
    rw [← D.map_comp]
    rfl

private theorem isLocalHom_ulift_down_comp {A₀ : Type*} {R : Type u} [CommRing A₀] [CommRing R]
    (f : A₀ →+* ULift.{w} R) (hf : IsLocalHom f) :
    IsLocalHom ((ULift.ringEquiv : ULift.{w} R ≃+* R).toRingHom.comp f) := by
  have : IsLocalHom (ULift.ringEquiv : ULift.{w} R ≃+* R).toRingHom :=
    ⟨fun a ha ↦ ha.map (ULift.ringEquiv : ULift.{w} R ≃+* R).symm.toRingHom⟩
  exact RingHom.isLocalHom_comp _ _

private theorem ulift_colimit_exists_rep {Λ : Type (max u w)} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ] {R : Type u} [CommRing R]
    (A : Λ ⥤ CommRingCat.{max u w})
    (π : A ⟶ (Functor.const Λ).obj (CommRingCat.of (ULift.{w} R)))
    (hc : IsColimit (Cocone.mk (CommRingCat.of (ULift.{w} R)) π)) (r : R) :
    ∃ i, ∃ x : A.obj i, ((π.app i).hom x).down = r := by
  obtain ⟨i, x, hx⟩ := Concrete.isColimit_exists_rep A hc (ULift.up r)
  exact ⟨i, x, congrArg ULift.down hx⟩

private theorem ulift_colimit_exists_eq {Λ : Type (max u w)} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ] {R : Type u} [CommRing R]
    (A : Λ ⥤ CommRingCat.{max u w})
    (π : A ⟶ (Functor.const Λ).obj (CommRingCat.of (ULift.{w} R)))
    (hc : IsColimit (Cocone.mk (CommRingCat.of (ULift.{w} R)) π)) (i : Λ) (x y : A.obj i)
    (hxy : ((π.app i).hom x).down = ((π.app i).hom y).down) :
    ∃ j, ∃ h : i ≤ j, (A.map (homOfLE h)).hom x = (A.map (homOfLE h)).hom y := by
  have hxy' : (π.app i) x = (π.app i) y := ULift.ext hxy
  obtain ⟨j, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq A hc x y hxy'
  exact ⟨j, leOfHom f, hfg⟩

private theorem ulift_addColimit_exists_rep_and_eq {Λ : Type u} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ] {M : Type t} [AddCommGroup M]
    (D : Λ ⥤ AddCommGrpCat.{t}) (ν : D ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M))
    (hc : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν)) :
    (∀ m : M, ∃ i, ∃ x : D.obj i, (ν.app i).hom x = m) ∧
      ∀ i (x y : D.obj i), (ν.app i).hom x = (ν.app i).hom y →
        ∃ j, ∃ h : i ≤ j, (D.map (homOfLE h)).hom x = (D.map (homOfLE h)).hom y := by
  let liftD := AddCommGrpCat.uliftFunctor.{u, t}
  have colLiftD := isColimitOfPreserves liftD hc
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{max u t}) :=
    preservesFilteredColimitsOfSize_of_univLE.{max u t, max u t} _
  refine ⟨fun m ↦ ?_, fun i x y hxy ↦ ?_⟩
  · obtain ⟨i, x, hx⟩ := Concrete.isColimit_exists_rep (D ⋙ liftD) colLiftD (ULift.up m)
    exact ⟨i, x.down, congrArg ULift.down hx⟩
  · have hxy' : (liftD.map (ν.app i)) (ULift.up x) =
        (liftD.map (ν.app i)) (ULift.up y) := ULift.ext hxy
    obtain ⟨j, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq
      (D ⋙ liftD) colLiftD (ULift.up x) (ULift.up y) hxy'
    exact ⟨j, leOfHom f, congrArg ULift.down hfg⟩

private theorem baseLocalization_of_ulift {A₀ B₀ : Type*} {R : Type u} {S : Type v}
    [CommRing A₀] [CommRing B₀] [Algebra A₀ B₀] [CommRing R] [CommRing S] [Algebra R S]
    (π₀ : A₀ →+* ULift.{w} R) (κ₀ : B₀ →+* ULift.{w} S)
    (hlim : letI := π₀.toAlgebra
      ∃ φ : B₀ ⊗[A₀] ULift.{w} R →+* ULift.{w} S,
        (∀ (x : B₀) (y : ULift.{w} R), φ (x ⊗ₜ[A₀] y) = κ₀ x * (algebraMap R S).ulift y) ∧
        (letI := φ.toAlgebra
         ∃ U : Submonoid (B₀ ⊗[A₀] ULift.{w} R), IsLocalization U (ULift.{w} S))) :
    letI : Algebra A₀ R := (ULift.ringEquiv.toRingHom.comp π₀).toAlgebra
    ∃ U : Submonoid (R ⊗[A₀] B₀), Nonempty (LocalizedModule U (R ⊗[A₀] B₀) ≃ₗ[R] S) := by
  let : Algebra A₀ R := (ULift.ringEquiv.toRingHom.comp π₀).toAlgebra
  obtain ⟨φ, hφ, U, hU⟩ := hlim
  let e : B₀ ⊗[A₀] ULift.{w} R ≃+* R ⊗[A₀] B₀ :=
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : B₀ ≃ₐ[A₀] B₀)
      (ULift.algEquiv : ULift.{w} R ≃ₐ[A₀] R)).trans
      (Algebra.TensorProduct.comm A₀ B₀ R)).toRingEquiv
  let ψ : R ⊗[A₀] B₀ →+* S := ULift.ringEquiv.toRingHom.comp (φ.comp e.symm.toRingHom)
  let : Algebra (R ⊗[A₀] B₀) S := ψ.toAlgebra
  have hloc : IsLocalization (U.map e) S := by
    let : Algebra (B₀ ⊗[A₀] ULift.{w} R) (ULift.{w} S) := φ.toAlgebra
    have : IsLocalization U (ULift.{w} S) := hU
    let : Algebra (R ⊗[A₀] B₀) (ULift.{w} S) := (φ.comp e.symm.toRingHom).toAlgebra
    have hloc' := IsLocalization.isLocalization_of_base_ringEquiv U (ULift.{w} S) e
    exact (IsLocalization.isLocalization_iff_of_ringEquiv
      (U.map e) (ULift.ringEquiv : ULift.{w} S ≃+* S)).mp hloc'
  have : IsScalarTower R (R ⊗[A₀] B₀) S := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    change algebraMap R S r = ψ (r ⊗ₜ[A₀] 1)
    dsimp [ψ, e]
    rw [hφ, map_one, one_mul]
    simp only [RingHom.ulift_apply]
    rfl
  exact ⟨U.map e, ⟨(IsLocalizedModule.iso (U.map e)
    (Algebra.linearMap (R ⊗[A₀] B₀) S)).restrictScalars R⟩⟩

/-- Convert an already specified categorical limit system into a Noetherian local model tower.
There is no finite-presentation hypothesis and no assertion constructing a categorical system. -/
theorem noetherian_localModelTower_of_categoricalLimit
    (R : Type u) (S : Type v) (S' : Type w) (M : Type t)
    [CommRing R] [CommRing S] [CommRing S'] [AddCommGroup M]
    [Algebra R S] [Algebra S S'] [Module S' M] [Module S M]
    [IsScalarTower S S' M] (s t : ℕ)
    (h :
      let R₁ := ULift.{max u v w} R
      let S₁ := ULift.{max u v w} S
      let T₁ := ULift.{max u v w} S'
      let α : R₁ →+* S₁ := (algebraMap R S).ulift
      let β : S₁ →+* T₁ := (algebraMap S S').ulift
      ∃ (Λ : Type (max u v w)) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirected Λ (· ≤ ·))
        (A Bs C : Λ ⥤ CommRingCat.{max u v w}) (ρ : A ⟶ Bs) (σ : Bs ⟶ C)
        (π : A ⟶ (Functor.const Λ).obj (CommRingCat.of R₁))
        (κ : Bs ⟶ (Functor.const Λ).obj (CommRingCat.of S₁))
        (κ' : C ⟶ (Functor.const Λ).obj (CommRingCat.of T₁))
        (D : Λ ⥤ AddCommGrpCat.{t})
        (ν : D ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M))
        (_ : ∀ i : Λ, Module (C.obj i) (D.obj i)),
        -- local rings and local homomorphisms
        (∀ i, IsLocalRing (A.obj i)) ∧ (∀ i, IsLocalRing (Bs.obj i)) ∧
        (∀ i, IsLocalRing (C.obj i)) ∧
        (∀ i, IsLocalHom (ρ.app i).hom) ∧ (∀ i, IsLocalHom (σ.app i).hom) ∧
        (∀ (i j : Λ) (h : i ≤ j), IsLocalHom (A.map (homOfLE h)).hom) ∧
        (∀ (i j : Λ) (h : i ≤ j), IsLocalHom (Bs.map (homOfLE h)).hom) ∧
        (∀ (i j : Λ) (h : i ≤ j), IsLocalHom (C.map (homOfLE h)).hom) ∧
        (∀ i, IsLocalHom (@CommRingCat.Hom.hom _ (CommRingCat.of R₁) (π.app i))) ∧
        (∀ i, IsLocalHom (@CommRingCat.Hom.hom _ (CommRingCat.of S₁) (κ.app i))) ∧
        (∀ i, IsLocalHom (@CommRingCat.Hom.hom _ (CommRingCat.of T₁) (κ'.app i))) ∧
        -- the maps to `R₁, S₁, T₁` commute with `α, β`
        (∀ i, ρ.app i ≫ κ.app i = π.app i ≫ CommRingCat.ofHom α) ∧
        (∀ i, σ.app i ≫ κ'.app i = κ.app i ≫ CommRingCat.ofHom β) ∧
        -- semilinearity of the module maps
        (∀ (i j : Λ) (h : i ≤ j) (y : C.obj i) (x : D.obj i),
          (D.map (homOfLE h)).hom (y • x) =
            (C.map (homOfLE h)).hom y • (D.map (homOfLE h)).hom x) ∧
        (∀ i (y : C.obj i) (x : D.obj i),
          (@AddCommGrpCat.Hom.hom _ (AddCommGrpCat.of M) (ν.app i)) (y • x) =
            (@CommRingCat.Hom.hom _ (CommRingCat.of T₁) (κ'.app i)) y •
              (@AddCommGrpCat.Hom.hom _ (AddCommGrpCat.of M) (ν.app i)) x) ∧
        -- (1) the colimits
        Nonempty (IsColimit (Cocone.mk (CommRingCat.of R₁) π)) ∧
        Nonempty (IsColimit (Cocone.mk (CommRingCat.of S₁) κ)) ∧
        Nonempty (IsColimit (Cocone.mk (CommRingCat.of T₁) κ')) ∧
        Nonempty (IsColimit (Cocone.mk (AddCommGrpCat.of M) ν)) ∧
        -- (2) essential finite type
        (∀ i, (algebraMap ℤ (A.obj i)).EssFiniteType) ∧
        (∀ i, (ρ.app i).hom.EssFiniteType) ∧
        (∀ i, (σ.app i).hom.EssFiniteType) ∧
        -- (3) finite generation, indeed cokernels of `t × s` matrices
        (∀ i, Module.Finite (C.obj i) (D.obj i)) ∧
        (∀ i, ∃ H₀ : (Fin s → C.obj i) →ₗ[C.obj i] (Fin t → C.obj i),
          Nonempty (((Fin t → C.obj i) ⧸ LinearMap.range H₀) ≃ₗ[C.obj i] D.obj i)) ∧
        -- (4) transition base changes
        (∀ (i j : Λ) (h : i ≤ j),
          letI := (ρ.app i).hom.toAlgebra
          letI := (A.map (homOfLE h)).hom.toAlgebra
          ∃ φ : Bs.obj i ⊗[A.obj i] A.obj j →+* Bs.obj j,
            (∀ (x : Bs.obj i) (y : A.obj j),
              φ (x ⊗ₜ[A.obj i] y) = (Bs.map (homOfLE h)).hom x * (ρ.app j).hom y) ∧
            (letI := φ.toAlgebra
             ∃ U : Submonoid (Bs.obj i ⊗[A.obj i] A.obj j), IsLocalization U (Bs.obj j))) ∧
        (∀ (i j : Λ) (h : i ≤ j),
          letI := (σ.app i).hom.toAlgebra
          letI := (Bs.map (homOfLE h)).hom.toAlgebra
          ∃ φ : C.obj i ⊗[Bs.obj i] Bs.obj j →+* C.obj j,
            (∀ (x : C.obj i) (y : Bs.obj j),
              φ (x ⊗ₜ[Bs.obj i] y) = (C.map (homOfLE h)).hom x * (σ.app j).hom y) ∧
            (letI := φ.toAlgebra
             ∃ U : Submonoid (C.obj i ⊗[Bs.obj i] Bs.obj j), IsLocalization U (C.obj j))) ∧
        (∀ (i j : Λ) (h : i ≤ j),
          letI := (C.map (homOfLE h)).hom.toAlgebra
          ∃ e : C.obj j ⊗[C.obj i] D.obj i ≃ₗ[C.obj j] D.obj j,
            ∀ (y : C.obj j) (x : D.obj i),
              e (y ⊗ₜ[C.obj i] x) = y • (D.map (homOfLE h)).hom x) ∧
        -- (5) base changes to the limit
        (∀ i,
          letI := (ρ.app i).hom.toAlgebra
          letI := (@CommRingCat.Hom.hom _ (CommRingCat.of R₁) (π.app i)).toAlgebra
          ∃ φ : Bs.obj i ⊗[A.obj i] R₁ →+* S₁,
            (∀ (x : Bs.obj i) (y : R₁),
              φ (x ⊗ₜ[A.obj i] y) =
                (@CommRingCat.Hom.hom _ (CommRingCat.of S₁) (κ.app i)) x * α y) ∧
            (letI := φ.toAlgebra
             ∃ U : Submonoid (Bs.obj i ⊗[A.obj i] R₁), IsLocalization U S₁)) ∧
        (∀ i,
          letI := (σ.app i).hom.toAlgebra
          letI := (@CommRingCat.Hom.hom _ (CommRingCat.of S₁) (κ.app i)).toAlgebra
          ∃ φ : C.obj i ⊗[Bs.obj i] S₁ →+* T₁,
            (∀ (x : C.obj i) (y : S₁),
              φ (x ⊗ₜ[Bs.obj i] y) =
                (@CommRingCat.Hom.hom _ (CommRingCat.of T₁) (κ'.app i)) x * β y) ∧
            (letI := φ.toAlgebra
             ∃ U : Submonoid (C.obj i ⊗[Bs.obj i] S₁), IsLocalization U T₁)) ∧
        (∀ i,
          letI := (@CommRingCat.Hom.hom _ (CommRingCat.of T₁) (κ'.app i)).toAlgebra
          ∃ e : T₁ ⊗[C.obj i] D.obj i ≃ₗ[T₁] M,
            ∀ (y : T₁) (x : D.obj i),
              e (y ⊗ₜ[C.obj i] x) =
                y • (@AddCommGrpCat.Hom.hom _ (AddCommGrpCat.of M) (ν.app i)) x)) :
    Nonempty (NoetherianLocalModelTower R S S' M) := by
  classical
  obtain ⟨Λ, po, ne, di, A, B, C, ρ, σ, π, κ, κ', D, ν, modN,
    locA, locB, locC, locρ, locσ, locAm, locBm, locCm, locπ, locκ, locκ',
    sqρ, sqσ, smulD, smulν, colA, colB, colC, colD, eftA, eftρ, eftσ,
    finD, presD, transB, transC, transD, limB, limC, limD⟩ := h
  let : ∀ i, Algebra (A.obj i) (B.obj i) := fun i ↦ (ρ.app i).hom.toAlgebra
  let : ∀ i, Algebra (B.obj i) (C.obj i) := fun i ↦ (σ.app i).hom.toAlgebra
  let : ∀ i, Algebra (A.obj i) (C.obj i) := fun i ↦
    ((σ.app i).hom.comp (ρ.app i).hom).toAlgebra
  have : ∀ i, IsScalarTower (A.obj i) (B.obj i) (C.obj i) := fun i ↦
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let : ∀ i, Module (B.obj i) (D.obj i) := fun i ↦
    Module.restrictScalars (B.obj i) (C.obj i) (D.obj i)
  let : ∀ i, Module (A.obj i) (D.obj i) := fun i ↦
    Module.restrictScalars (A.obj i) (B.obj i) (D.obj i)
  have : ∀ i, IsScalarTower (B.obj i) (C.obj i) (D.obj i) := fun i ↦
    IsScalarTower.restrictScalars _ _ _
  have : ∀ i, IsScalarTower (A.obj i) (B.obj i) (D.obj i) := fun i ↦
    IsScalarTower.restrictScalars _ _ _
  let : ∀ i, Algebra (A.obj i) R := fun i ↦
    (ULift.ringEquiv.toRingHom.comp (π.app i).hom).toAlgebra
  let : ∀ i, Algebra (B.obj i) S := fun i ↦
    (ULift.ringEquiv.toRingHom.comp (κ.app i).hom).toAlgebra
  let : ∀ i, Algebra (C.obj i) S' := fun i ↦
    (ULift.ringEquiv.toRingHom.comp (κ'.app i).hom).toAlgebra
  have : ∀ i, IsNoetherianRing (A.obj i) := fun i ↦ by
    have : Algebra.EssFiniteType ℤ (A.obj i) :=
      (RingHom.essFiniteType_algebraMap).mp (eftA i)
    exact Algebra.EssFiniteType.isNoetherianRing ℤ (A.obj i)
  have : ∀ i, IsNoetherianRing (B.obj i) := fun i ↦ by
    have : Algebra.EssFiniteType (A.obj i) (B.obj i) := eftρ i
    exact Algebra.EssFiniteType.isNoetherianRing (A.obj i) (B.obj i)
  have : ∀ i, IsNoetherianRing (C.obj i) := fun i ↦ by
    have : Algebra.EssFiniteType (B.obj i) (C.obj i) := eftσ i
    exact Algebra.EssFiniteType.isNoetherianRing (B.obj i) (C.obj i)
  refine ⟨{
    ι := Λ
    R₀ := fun i ↦ A.obj i
    S₀ := fun i ↦ B.obj i
    T₀ := fun i ↦ C.obj i
    N₀ := fun i ↦ D.obj i
    rmap := fun _ _ h ↦ (A.map (homOfLE h)).hom
    smap := fun _ _ h ↦ (B.map (homOfLE h)).hom
    tmap := fun _ _ h ↦ (C.map (homOfLE h)).hom
    nmap := fun _ _ h ↦ (D.map (homOfLE h)).hom
    rmap_local := locAm
    smap_local := locBm
    tmap_local := locCm
    nmap_smul := smulD
    nlimit := fun i ↦ (ν.app i).hom
    finite := finD
    rSystem := directedSystem_commRingCat A
    sSystem := directedSystem_commRingCat B
    tSystem := directedSystem_commRingCat C
    nSystem := directedSystem_addCommGrpCat D
    rs_comm := fun i j hij ↦ congrArg CommRingCat.Hom.hom (ρ.naturality (homOfLE hij)).symm
    st_comm := fun i j hij ↦ congrArg CommRingCat.Hom.hom (σ.naturality (homOfLE hij)).symm
    rlimit_local := fun i ↦ isLocalHom_ulift_down_comp _ (locπ i)
    slimit_local := fun i ↦ isLocalHom_ulift_down_comp _ (locκ i)
    tlimit_local := fun i ↦ isLocalHom_ulift_down_comp _ (locκ' i)
    rlimit_comm := fun i j hij ↦ RingHom.ext fun x ↦
      congrArg ULift.down (ConcreteCategory.congr_hom (π.naturality (homOfLE hij)) x)
    slimit_comm := fun i j hij ↦ RingHom.ext fun x ↦
      congrArg ULift.down (ConcreteCategory.congr_hom (κ.naturality (homOfLE hij)) x)
    tlimit_comm := fun i j hij ↦ RingHom.ext fun x ↦
      congrArg ULift.down (ConcreteCategory.congr_hom (κ'.naturality (homOfLE hij)) x)
    rs_limit_comm := fun i ↦ RingHom.ext fun x ↦
      congrArg ULift.down (ConcreteCategory.congr_hom (sqρ i) x)
    st_limit_comm := fun i ↦ RingHom.ext fun x ↦
      congrArg ULift.down (ConcreteCategory.congr_hom (sqσ i) x)
    nlimit_comm := fun i j hij ↦ congrArg AddCommGrpCat.Hom.hom (ν.naturality (homOfLE hij))
    nlimit_smul := smulν
    rlimit_surj := ulift_colimit_exists_rep A π colA.some
    slimit_surj := ulift_colimit_exists_rep B κ colB.some
    tlimit_surj := ulift_colimit_exists_rep C κ' colC.some
    nlimit_surj := (ulift_addColimit_exists_rep_and_eq D ν colD.some).1
    rlimit_eq := ulift_colimit_exists_eq A π colA.some
    slimit_eq := ulift_colimit_exists_eq B κ colB.some
    tlimit_eq := ulift_colimit_exists_eq C κ' colC.some
    nlimit_eq := (ulift_addColimit_exists_rep_and_eq D ν colD.some).2
    baseTransition := by
      intro i j hij
      exact tensorLocalization_tower_transition (A.obj i) (B.obj i) (C.obj i)
        (A.obj j) (B.obj j) (C.obj j) (A.map (homOfLE hij)).hom
        (B.map (homOfLE hij)).hom (C.map (homOfLE hij)).hom
        (transB i j hij) (transC i j hij)
    fibreTransition := by
      intro i j hij
      obtain ⟨f, hf, U, hU⟩ := transC i j hij
      exact ⟨f, U, hf, hU⟩
    moduleTransition := transD
    baseLocalization := fun i ↦ baseLocalization_of_ulift (π.app i).hom (κ.app i).hom (limB i)
    moduleLocalization := by
      intro i
      obtain ⟨φ, hφ, hloc⟩ := limC i
      obtain ⟨e, he⟩ := limD i
      exact localizedModule_of_liftedTensorComparison S S' (B.obj i) (C.obj i)
        (D.obj i) M (κ'.app i).hom φ (by intro c; simpa using hφ c 1)
        (by intro s; simpa only [map_one, one_mul, RingHom.ulift_apply] using
          hφ 1 (ULift.up s)) hloc ⟨e⟩ }⟩

end Module
