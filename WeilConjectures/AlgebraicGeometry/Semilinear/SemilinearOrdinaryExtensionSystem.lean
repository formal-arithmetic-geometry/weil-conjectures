/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Semilinear.SemilinearOrdinaryDirectSystem
public import WeilConjectures.Algebra.Homology.System.SystemScalarCoherence
public import WeilConjectures.Algebra.Homology.System.SystemLevelLeftExtensionBasic
public import WeilConjectures.Algebra.Homology.System.SystemRingedSequenceSite
public import WeilConjectures.AlgebraicGeometry.OrdinarySource.SemilinearOrdinarySourceStrictSystem
import all WeilConjectures.AlgebraicGeometry.Semilinear.SemilinearOrdinaryInverseSystem
import all WeilConjectures.AlgebraicGeometry.Semilinear.SemilinearOrdinaryDirectSystem
import all WeilConjectures.AlgebraicGeometry.Semilinear.SemilinearCoinducedTransition

/-! # Left adjoints of inverse image on strict systems

Let `pull` be a functor between categories of strict semilinear systems whose evaluations are
the functors `P n`, compatibly with the horizontal transitions through comparisons
`θ h : res ⋙ P n ≅ P m ⋙ res`. If every `P n` has an exact left adjoint `L n`, then `pull` has
an exact left adjoint, computed levelwise by the `L n`
(`exists_exact_leftAdjoint_of_levelwise`). The comparisons `θ` are only required to be
the unique ones compatible with the transitions; their identity and composition laws follow.

## Implementation details

The transitions of the left adjoint are the adjunction transposes of the transitions of the
source system followed by the units and the inverse comparisons, as for extension by zero
along a slice (`SheafOfModules.exists_sliceSystemExtensionPresentation`).

## References

* Stacks Project, Tags 03DI and 0941
* Zheng, *Six operations and Lefschetz--Verdier formula for Deligne--Mumford stacks*,
  Construction 4.1
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option genInjectivity false
set_option genSizeOfSpec false
universe c v r
open CategoryTheory CategoryTheory.Limits Opposite
section
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
namespace WeilConjectures.SemilinearSections

variable {C : Type c} [Category.{v} C] (J : GrothendieckTopology C)
  [EssentiallySmall.{max c v r} C]
  (B : ℕ → Sheaf J CommRingCat.{max c v r}) (τ : ∀ n, B (n + 1) ⟶ B n)

/-- Restriction of scalars along the identity coefficient map is the identity. -/
def resReflIso (n : ℕ) :
    res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ (Nat.le_refl n)) ≅ 𝟭 _ :=
  SheafOfModules.systemScalarRestrictionUnit.{c, v, max c v r}
    (coefficientMap.{c, v, max c v r} J B τ (Nat.le_refl n))
    ((rings.{c, v, max c v r} J B τ).map_id _)

/-- Restriction of scalars along a composite coefficient map is the composite. -/
def resCompIso {l m n : ℕ} (h : l ≤ m) (k : m ≤ n) :
    res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h) ⋙
        res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ k) ≅
      res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ (h.trans k)) :=
  SheafOfModules.systemScalarRestrictionComposition.{c, v, max c v r}
    (coefficientMap.{c, v, max c v r} J B τ k) (coefficientMap.{c, v, max c v r} J B τ h)
    (coefficientMap.{c, v, max c v r} J B τ (h.trans k))
    ((rings.{c, v, max c v r} J B τ).map_comp (homOfLE k).op (homOfLE h).op)


/-- The identity restriction comparison is the identity on sections. -/
theorem resReflIso_inv_app_apply (n : ℕ) (A : Mod.{c, v, max c v r} J (B n)) (U : Cᵒᵖ)
    (x : A.val.obj U) : ((resReflIso.{c, v, r} J B τ n).inv.app A).val.app U x = x :=
  rfl

/-- The composite restriction comparison is the identity on sections. -/
theorem resCompIso_hom_app_apply {l m n : ℕ} (h : l ≤ m) (k : m ≤ n)
    (A : Mod.{c, v, max c v r} J (B l)) (U : Cᵒᵖ) (x : A.val.obj U) :
    ((resCompIso.{c, v, r} J B τ h k).hom.app A).val.app U x = x :=
  rfl

/-- The identity transition of a strict system is the identity of its level. -/
theorem strictRingSystem_transition_refl
    (M : SheafOfModules.StrictRingSystem.{c, v, max c v r} (rings.{c, v, max c v r} J B τ))
    (n : ℕ) :
    M.transition (Nat.le_refl n) = (resReflIso.{c, v, r} J B τ n).inv.app
      (M.level n : Mod.{c, v, max c v r} J (B n)) := by
  ext U x
  exact (M.identity n U x).trans (resReflIso_inv_app_apply.{c, v, r} J B τ n _ U x).symm

/-- The transitions of a strict system compose. -/
theorem strictRingSystem_transition_trans
    (M : SheafOfModules.StrictRingSystem.{c, v, max c v r} (rings.{c, v, max c v r} J B τ))
    {l m n : ℕ} (h : l ≤ m) (k : m ≤ n) :
    M.transition (h.trans k) = M.transition k ≫
      (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ k)).map (M.transition h) ≫
        (resCompIso.{c, v, r} J B τ h k).hom.app
          (M.level l : Mod.{c, v, max c v r} J (B l)) := by
  ext U x
  exact (M.compose h k U x).trans
    (resCompIso_hom_app_apply.{c, v, r} J B τ h k _ U _).symm

/-- The identity transition of a system is the identity of its level. -/
theorem transition_refl_app (M : Systems.{c, v, max c v r} J B τ) (n : ℕ) :
    (transition.{c, v, max c v r} J B τ (Nat.le_refl n)).app M =
      (resReflIso.{c, v, r} J B τ n).inv.app ((evaluation.{c, v, max c v r} J B τ n).obj M) :=
  strictRingSystem_transition_refl.{c, v, r} J B τ
    (OrdinarySource.sourceStrictObject.{c, v, r} J B τ M) n

/-- The transitions of a system compose. -/
theorem transition_trans_app (M : Systems.{c, v, max c v r} J B τ)
    {l m n : ℕ} (h : l ≤ m) (k : m ≤ n) :
    (transition.{c, v, max c v r} J B τ (h.trans k)).app M =
      (transition.{c, v, max c v r} J B τ k).app M ≫
        (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ k)).map
          ((transition.{c, v, max c v r} J B τ h).app M) ≫
        (resCompIso.{c, v, r} J B τ h k).hom.app
          ((evaluation.{c, v, max c v r} J B τ l).obj M) := by
  ext U x
  have he := OrdinarySource.sourceStrict_compose.{c, v, r} J B τ M h k U x
  unfold OrdinarySource.sourceSection at he
  exact he.trans (resCompIso_hom_app_apply.{c, v, r} J B τ h k _ U _).symm

attribute [local irreducible] transition coefficientMap systemRing ringPresheaf rings

variable {C' : Type c} [Category.{v} C'] (J' : GrothendieckTopology C')
  [EssentiallySmall.{max c v r} C']
  (F : ℕ → Sheaf J' CommRingCat.{max c v r}) (σ : ∀ n, F (n + 1) ⟶ F n)
  (pull : Systems.{c, v, max c v r} J B τ ⥤ Systems.{c, v, max c v r} J' F σ)
  (P : ∀ n, Mod.{c, v, max c v r} J (B n) ⥤ Mod.{c, v, max c v r} J' (F n))
  (ePull : ∀ n, pull ⋙ evaluation.{c, v, max c v r} J' F σ n ≅
    evaluation.{c, v, max c v r} J B τ n ⋙ P n)

/-- A comparison of restriction of scalars and the level functors `P` is compatible with the
transitions of `pull`. -/
def IsPullTransitionComparison {m n : ℕ} (h : m ≤ n)
    (θ : res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h) ⋙ P n ≅
      P m ⋙ res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)) : Prop :=
  ∀ M : Systems.{c, v, max c v r} J B τ,
    (transition.{c, v, max c v r} J' F σ h).app (pull.obj M) ≫
        (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).map
          ((ePull m).hom.app M) =
      (ePull n).hom.app M ≫ (P n).map ((transition.{c, v, max c v r} J B τ h).app M) ≫
        θ.hom.app ((evaluation.{c, v, max c v r} J B τ m).obj M)

variable (θ : ∀ {m n : ℕ} (h : m ≤ n),
    res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h) ⋙ P n ≅
      P m ⋙ res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h))
  (hθ : ∀ {m n : ℕ} (h : m ≤ n),
    IsPullTransitionComparison.{c, v, r} J B τ J' F σ pull P ePull h (θ h))
  (huniq : ∀ {m n : ℕ} (h : m ≤ n) (θ' : res.{c, v, max c v r}
      (coefficientMap.{c, v, max c v r} J B τ h) ⋙ P n ≅
        P m ⋙ res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)),
    IsPullTransitionComparison.{c, v, r} J B τ J' F σ pull P ePull h θ' → θ' = θ h)

include huniq in
/-- The comparison at the identity transition is the identity. -/
theorem pullTransitionComparison_refl (n : ℕ) (A : Mod.{c, v, max c v r} J (B n)) :
    (θ (Nat.le_refl n)).hom.app A =
      (P n).map ((resReflIso.{c, v, r} J B τ n).hom.app A) ≫
        (resReflIso.{c, v, r} J' F σ n).inv.app ((P n).obj A) := by
  let θ' : res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ (Nat.le_refl n)) ⋙
      P n ≅ P n ⋙ res.{c, v, max c v r}
        (coefficientMap.{c, v, max c v r} J' F σ (Nat.le_refl n)) :=
    NatIso.ofComponents (fun A ↦ (P n).mapIso ((resReflIso.{c, v, r} J B τ n).app A) ≪≫
      ((resReflIso.{c, v, r} J' F σ n).app ((P n).obj A)).symm) (fun {A A'} f ↦ by
      have n1 := (resReflIso.{c, v, r} J B τ n).hom.naturality f
      have n2 := (resReflIso.{c, v, r} J' F σ n).inv.naturality ((P n).map f)
      simp only [Functor.comp_map, Functor.id_map] at n1 n2 ⊢
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
      rw [← (P n).map_comp_assoc, n1, (P n).map_comp_assoc, n2, Category.assoc])
  have happ (A : Mod.{c, v, max c v r} J (B n)) : θ'.hom.app A =
      (P n).map ((resReflIso.{c, v, r} J B τ n).hom.app A) ≫
        (resReflIso.{c, v, r} J' F σ n).inv.app ((P n).obj A) :=
    rfl
  have hθ' : IsPullTransitionComparison.{c, v, r} J B τ J' F σ pull P ePull
      (Nat.le_refl n) θ' := by
    intro M
    have e : (P n).map ((resReflIso.{c, v, r} J B τ n).inv.app
        ((evaluation.{c, v, max c v r} J B τ n).obj M)) ≫
        (P n).map ((resReflIso.{c, v, r} J B τ n).hom.app
          ((evaluation.{c, v, max c v r} J B τ n).obj M)) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    have n2 := (resReflIso.{c, v, r} J' F σ n).inv.naturality ((ePull n).hom.app M)
    simp only [Functor.id_map] at n2
    rw [transition_refl_app.{c, v, r} J' F σ (pull.obj M) n,
      transition_refl_app.{c, v, r} J B τ M n, happ, reassoc_of% e]
    exact n2.symm
  rw [← huniq _ θ' hθ', happ]

include hθ huniq in
/-- The comparison at a composite transition is the composite of the comparisons. -/
theorem pullTransitionComparison_trans {l m n : ℕ} (h : l ≤ m) (k : m ≤ n)
    (A : Mod.{c, v, max c v r} J (B l)) :
    (θ (h.trans k)).hom.app A =
      (P n).map ((resCompIso.{c, v, r} J B τ h k).inv.app A) ≫
        (θ k).hom.app ((res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).obj A) ≫
        (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ k)).map
          ((θ h).hom.app A) ≫
        (resCompIso.{c, v, r} J' F σ h k).hom.app ((P l).obj A) := by
  let rY := res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)
  let rX := res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ k)
  let θ' : res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ (h.trans k)) ⋙
      P n ≅ P l ⋙ res.{c, v, max c v r}
        (coefficientMap.{c, v, max c v r} J' F σ (h.trans k)) :=
    NatIso.ofComponents (fun A ↦ (P n).mapIso ((resCompIso.{c, v, r} J B τ h k).app A).symm ≪≫
      (θ k).app (rY.obj A) ≪≫ rX.mapIso ((θ h).app A) ≪≫
        (resCompIso.{c, v, r} J' F σ h k).app ((P l).obj A)) (fun {A A'} f ↦ by
      have n1 := (resCompIso.{c, v, r} J B τ h k).inv.naturality f
      have n2 := (θ k).hom.naturality (rY.map f)
      have n3 := (θ h).hom.naturality f
      have n4 := (resCompIso.{c, v, r} J' F σ h k).hom.naturality ((P l).map f)
      simp only [Functor.comp_map] at n1 n2 n3 n4 ⊢
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
        Category.assoc]
      rw [← (P n).map_comp_assoc, n1, (P n).map_comp_assoc, reassoc_of% n2,
        ← rX.map_comp_assoc, n3, rX.map_comp_assoc, n4])
  have happ (A : Mod.{c, v, max c v r} J (B l)) : θ'.hom.app A =
      (P n).map ((resCompIso.{c, v, r} J B τ h k).inv.app A) ≫ (θ k).hom.app (rY.obj A) ≫
        rX.map ((θ h).hom.app A) ≫ (resCompIso.{c, v, r} J' F σ h k).hom.app ((P l).obj A) :=
    rfl
  have hθ' : IsPullTransitionComparison.{c, v, r} J B τ J' F σ pull P ePull
      (h.trans k) θ' := by
    intro M
    have e : (P n).map ((resCompIso.{c, v, r} J B τ h k).hom.app
        ((evaluation.{c, v, max c v r} J B τ l).obj M)) ≫
        (P n).map ((resCompIso.{c, v, r} J B τ h k).inv.app
          ((evaluation.{c, v, max c v r} J B τ l).obj M)) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    have n4 := (resCompIso.{c, v, r} J' F σ h k).hom.naturality ((ePull l).hom.app M)
    have n2 := (θ k).hom.naturality ((transition.{c, v, max c v r} J B τ h).app M)
    simp only [Functor.comp_map, Functor.comp_obj] at n4 n2
    rw [transition_trans_app.{c, v, r} J' F σ (pull.obj M) h k,
      transition_trans_app.{c, v, r} J B τ M h k, happ, Category.assoc, Category.assoc, ← n4,
      ← rX.map_comp_assoc, hθ h M]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [reassoc_of% (hθ k M), reassoc_of% e, ← reassoc_of% n2]
  rw [← huniq _ θ' hθ', happ]

include huniq in
/-- The inverse comparison at the identity transition. -/
theorem pullTransitionComparison_refl_inv (n : ℕ) (A : Mod.{c, v, max c v r} J (B n)) :
    (θ (Nat.le_refl n)).inv.app A =
      (resReflIso.{c, v, r} J' F σ n).hom.app ((P n).obj A) ≫
        (P n).map ((resReflIso.{c, v, r} J B τ n).inv.app A) := by
  rw [← cancel_epi ((θ (Nat.le_refl n)).hom.app A), Iso.hom_inv_id_app,
    pullTransitionComparison_refl.{c, v, r} J B τ J' F σ pull P ePull θ huniq, Category.assoc,
    Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id]
  rfl

include hθ huniq in
/-- The inverse comparison at a composite transition. -/
theorem pullTransitionComparison_trans_inv {l m n : ℕ} (h : l ≤ m) (k : m ≤ n)
    (A : Mod.{c, v, max c v r} J (B l)) :
    (θ (h.trans k)).inv.app A =
      (resCompIso.{c, v, r} J' F σ h k).inv.app ((P l).obj A) ≫
        (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ k)).map
          ((θ h).inv.app A) ≫
        (θ k).inv.app ((res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).obj A) ≫
        (P n).map ((resCompIso.{c, v, r} J B τ h k).hom.app A) := by
  rw [← cancel_epi ((θ (h.trans k)).hom.app A), Iso.hom_inv_id_app,
    pullTransitionComparison_trans.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq h k]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ k)).map_comp_assoc,
    Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc,
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rfl

attribute [local semireducible] coefficientMap systemRing ringPresheaf rings

variable (L : ∀ n, Mod.{c, v, max c v r} J' (F n) ⥤ Mod.{c, v, max c v r} J (B n))
  (adj : ∀ n, L n ⊣ P n)

/-- The transition of the levelwise left adjoint induced by a transition `t`: the transpose
of `t` followed by the unit and the inverse comparison. -/
def extensionTransition {m n : ℕ} (h : m ≤ n) {X : Mod.{c, v, max c v r} J' (F n)}
    {X' : Mod.{c, v, max c v r} J' (F m)}
    (t : X ⟶ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).obj X') :
    (L n).obj X ⟶ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).obj
      ((L m).obj X') :=
  ((adj n).homEquiv _ _).symm (t ≫
    (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).map
      ((adj m).unit.app X') ≫ (θ h).inv.app ((L m).obj X'))

theorem homEquiv_extensionTransition {m n : ℕ} (h : m ≤ n) {X : Mod.{c, v, max c v r} J' (F n)}
    {X' : Mod.{c, v, max c v r} J' (F m)}
    (t : X ⟶ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).obj X') :
    (adj n).homEquiv _ _ (extensionTransition.{c, v, r} J B τ J' F σ P θ L adj h t) =
      t ≫ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).map
          ((adj m).unit.app X') ≫ (θ h).inv.app ((L m).obj X') :=
  Equiv.apply_symm_apply _ _

/-- Transposing a transition of the levelwise left adjoint followed by a map. -/
theorem homEquiv_extensionTransition_comp {m n : ℕ} (h : m ≤ n)
    {X : Mod.{c, v, max c v r} J' (F n)} {X' : Mod.{c, v, max c v r} J' (F m)}
    (t : X ⟶ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).obj X')
    {N : Mod.{c, v, max c v r} J (B m)} (a : (L m).obj X' ⟶ N) :
    (adj n).homEquiv _ _ (extensionTransition.{c, v, r} J B τ J' F σ P θ L adj h t ≫
        (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).map a) =
      t ≫ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).map
          ((adj m).homEquiv _ _ a) ≫ (θ h).inv.app N := by
  have hn := (θ h).inv.naturality a
  simp only [Functor.comp_map] at hn
  rw [Adjunction.homEquiv_naturality_right, homEquiv_extensionTransition, Category.assoc,
    Category.assoc, ← hn, ← CategoryTheory.Functor.map_comp_assoc, ← Adjunction.homEquiv_unit]

/-- The transitions of the levelwise left adjoint are natural. -/
theorem extensionTransition_naturality {m n : ℕ} (h : m ≤ n)
    {X Y : Mod.{c, v, max c v r} J' (F n)} {X' Y' : Mod.{c, v, max c v r} J' (F m)}
    (t : X ⟶ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).obj X')
    (s : Y ⟶ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).obj Y')
    (f : X ⟶ Y) (f' : X' ⟶ Y')
    (hf : f ≫ s = t ≫ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).map f') :
    (L n).map f ≫ extensionTransition.{c, v, r} J B τ J' F σ P θ L adj h s =
      extensionTransition.{c, v, r} J B τ J' F σ P θ L adj h t ≫
        (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).map ((L m).map f') := by
  apply ((adj n).homEquiv _ _).injective
  rw [homEquiv_extensionTransition_comp, Adjunction.homEquiv_naturality_left,
    homEquiv_extensionTransition, reassoc_of% hf, Adjunction.homEquiv_unit]
  have hu := (adj m).unit.naturality f'
  simp only [Functor.id_map, Functor.comp_map] at hu
  rw [← hu, CategoryTheory.Functor.map_comp_assoc]

include huniq in
/-- The identity transition of the levelwise left adjoint is the identity. -/
theorem extensionTransition_refl (n : ℕ) (X : Mod.{c, v, max c v r} J' (F n)) :
    extensionTransition.{c, v, r} J B τ J' F σ P θ L adj (Nat.le_refl n)
        ((resReflIso.{c, v, r} J' F σ n).inv.app X) =
      (resReflIso.{c, v, r} J B τ n).inv.app ((L n).obj X) := by
  apply ((adj n).homEquiv _ _).injective
  have hu := (resReflIso.{c, v, r} J' F σ n).inv.naturality ((adj n).unit.app X)
  simp only [Functor.id_map, Functor.id_obj] at hu
  rw [homEquiv_extensionTransition,
    pullTransitionComparison_refl_inv.{c, v, r} J B τ J' F σ pull P ePull θ huniq,
    reassoc_of% hu.symm, Iso.inv_hom_id_app_assoc, Adjunction.homEquiv_unit]
  rfl

include hθ huniq in
/-- The transitions of the levelwise left adjoint compose. -/
theorem extensionTransition_trans {l m n : ℕ} (h : l ≤ m) (k : m ≤ n)
    {X : Mod.{c, v, max c v r} J' (F n)} {X' : Mod.{c, v, max c v r} J' (F m)}
    {X'' : Mod.{c, v, max c v r} J' (F l)}
    (t : X ⟶ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ k)).obj X')
    (t' : X' ⟶ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).obj X'') :
    extensionTransition.{c, v, r} J B τ J' F σ P θ L adj (h.trans k)
        (t ≫ (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ k)).map t' ≫
          (resCompIso.{c, v, r} J' F σ h k).hom.app X'') =
      extensionTransition.{c, v, r} J B τ J' F σ P θ L adj k t ≫
        (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ k)).map
          (extensionTransition.{c, v, r} J B τ J' F σ P θ L adj h t') ≫
        (resCompIso.{c, v, r} J B τ h k).hom.app ((L l).obj X'') := by
  apply ((adj n).homEquiv _ _).injective
  have hc := (resCompIso.{c, v, r} J' F σ h k).hom.naturality ((adj l).unit.app X'')
  simp only [Functor.comp_map] at hc
  conv_lhs => rw [homEquiv_extensionTransition,
    pullTransitionComparison_trans_inv.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq h k]
  conv_rhs => rw [← Category.assoc, Adjunction.homEquiv_naturality_right,
    homEquiv_extensionTransition_comp, homEquiv_extensionTransition]
  simp only [Category.assoc, CategoryTheory.Functor.map_comp]
  simp only [Functor.comp_obj, Functor.id_obj] at hc
  rw [← reassoc_of% hc, Iso.hom_inv_id_app_assoc]

/-- The levelwise left adjoint of a strict system. -/
def extensionStrictObject
    (M : SheafOfModules.StrictRingSystem.{c, v, max c v r} (rings.{c, v, max c v r} J' F σ)) :
    SheafOfModules.StrictRingSystem.{c, v, max c v r} (rings.{c, v, max c v r} J B τ) where
  level n := (L n).obj (M.level n)
  transition h := extensionTransition.{c, v, r} J B τ J' F σ P θ L adj h (M.transition h)
  identity n U x := by
    have he : extensionTransition.{c, v, r} J B τ J' F σ P θ L adj (Nat.le_refl n)
        (M.transition (Nat.le_refl n)) =
          (resReflIso.{c, v, r} J B τ n).inv.app ((L n).obj (M.level n)) :=
      (congrArg (extensionTransition.{c, v, r} J B τ J' F σ P θ L adj (Nat.le_refl n))
        (strictRingSystem_transition_refl.{c, v, r} J' F σ M n)).trans
        (extensionTransition_refl.{c, v, r} J B τ J' F σ pull P ePull θ huniq L adj n _)
    exact (congrArg (fun f ↦ f.val.app U x) he).trans
      (resReflIso_inv_app_apply.{c, v, r} J B τ n _ U x)
  compose h k U x := by
    have he := (congrArg (extensionTransition.{c, v, r} J B τ J' F σ P θ L adj (h.trans k))
        (strictRingSystem_transition_trans.{c, v, r} J' F σ M h k)).trans
      (extensionTransition_trans.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj h k
        (M.transition k) (M.transition h))
    exact congrArg (fun f ↦ f.val.app U x) he

/-- The levelwise left adjoint on strict systems. -/
def extensionStrictFunctor :
    SheafOfModules.StrictRingSystem.{c, v, max c v r} (rings.{c, v, max c v r} J' F σ) ⥤
      SheafOfModules.StrictRingSystem.{c, v, max c v r} (rings.{c, v, max c v r} J B τ) where
  obj := extensionStrictObject.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj
  map {M N} f :=
    { app := fun n ↦ (L n).map (f.app n)
      comm := fun h ↦ extensionTransition_naturality.{c, v, r} J B τ J' F σ P θ L adj h
        (M.transition h) (N.transition h) (f.app _) (f.app _) (f.comm h) }
  map_id _ := SheafOfModules.strictRingSystem_hom_ext (rings.{c, v, max c v r} J B τ) _ _
    (fun n ↦ (L n).map_id _)
  map_comp f g := SheafOfModules.strictRingSystem_hom_ext (rings.{c, v, max c v r} J B τ) _ _
    (fun n ↦ (L n).map_comp (f.app n) (g.app n))

/-- The levelwise left adjoint on systems. -/
def extension : Systems.{c, v, max c v r} J' F σ ⥤ Systems.{c, v, max c v r} J B τ :=
  OrdinarySource.sourceStrictFunctor.{c, v, r} J' F σ ⋙
    extensionStrictFunctor.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj ⋙
      (SheafOfModules.strictSystemSequenceEquivalence (rings.{c, v, max c v r} J B τ)).functor

/-- The levels of the left adjoint are the levelwise left adjoints. -/
private def extensionEvaluationIso (n : ℕ) :
    extension.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj ⋙
        evaluation.{c, v, max c v r} J B τ n ≅
      evaluation.{c, v, max c v r} J' F σ n ⋙ L n :=
  NatIso.ofComponents (fun M ↦ sequenceLevelIso.{c, v, r} J B τ
    ((extensionStrictFunctor.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj).obj
      ((OrdinarySource.sourceStrictFunctor.{c, v, r} J' F σ).obj M)) n)
    (by intros; ext U x; rfl)

/-- The transitions of the left adjoint are the transitions of the levelwise left adjoints. -/
private theorem extensionEvaluationIso_transition (M : Systems.{c, v, max c v r} J' F σ)
    {m n : ℕ} (h : m ≤ n) :
    (extensionEvaluationIso.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj n).inv.app M ≫
        (transition.{c, v, max c v r} J B τ h).app
          ((extension.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj).obj M) =
      extensionTransition.{c, v, r} J B τ J' F σ P θ L adj h
          ((transition.{c, v, max c v r} J' F σ h).app M) ≫
        (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).map
          ((extensionEvaluationIso.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj m).inv.app
            M) := by
  rw [← Iso.app_inv, Iso.inv_comp_eq]
  exact sequenceTransition_eq.{c, v, r} J B τ _ h

include hθ in
/-- A pair of level maps out of the levelwise left adjoint commutes with the transitions if and
only if their transposes commute with the transitions of `pull`. -/
private theorem transpose_transition_iff (M : Systems.{c, v, max c v r} J' F σ)
    (N : Systems.{c, v, max c v r} J B τ) {m n : ℕ} (h : m ≤ n)
    (a : (L n).obj ((evaluation.{c, v, max c v r} J' F σ n).obj M) ⟶
      (evaluation.{c, v, max c v r} J B τ n).obj N)
    (a' : (L m).obj ((evaluation.{c, v, max c v r} J' F σ m).obj M) ⟶
      (evaluation.{c, v, max c v r} J B τ m).obj N) :
    (a ≫ (transition.{c, v, max c v r} J B τ h).app N =
        extensionTransition.{c, v, r} J B τ J' F σ P θ L adj h
            ((transition.{c, v, max c v r} J' F σ h).app M) ≫
          (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).map a') ↔
      (((adj n).homEquiv _ _ a ≫ (ePull n).inv.app N) ≫
          (transition.{c, v, max c v r} J' F σ h).app (pull.obj N) =
        (transition.{c, v, max c v r} J' F σ h).app M ≫
          (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).map
            ((adj m).homEquiv _ _ a' ≫ (ePull m).inv.app N)) := by
  let φ := (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).map
      ((ePull m).hom.app N) ≫ (θ h).inv.app ((evaluation.{c, v, max c v r} J B τ m).obj N)
  have hφ : Mono φ := inferInstance
  have hN := hθ h N
  have e2 : (((adj n).homEquiv _ _ a ≫ (ePull n).inv.app N) ≫
      (transition.{c, v, max c v r} J' F σ h).app (pull.obj N)) ≫ φ =
        (adj n).homEquiv _ _ (a ≫ (transition.{c, v, max c v r} J B τ h).app N) := by
    simp only [φ, Category.assoc]
    rw [reassoc_of% hN, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
    rw [Adjunction.homEquiv_naturality_right]
  have e3 : ((transition.{c, v, max c v r} J' F σ h).app M ≫
      (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).map
        ((adj m).homEquiv _ _ a' ≫ (ePull m).inv.app N)) ≫ φ =
        (adj n).homEquiv _ _ (extensionTransition.{c, v, r} J B τ J' F σ P θ L adj h
            ((transition.{c, v, max c v r} J' F σ h).app M) ≫
          (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).map a') := by
    rw [homEquiv_extensionTransition_comp]
    simp only [φ, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
  rw [← cancel_mono φ, e2, e3]
  exact ((adj n).homEquiv _ _).injective.eq_iff.symm

include hθ in
private theorem extensionHomEquiv_comm (M : Systems.{c, v, max c v r} J' F σ)
    (N : Systems.{c, v, max c v r} J B τ)
    (f : (extension.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj).obj M ⟶ N)
    {m n : ℕ} (h : n ≤ m) :
    ((adj m).homEquiv _ _
        ((extensionEvaluationIso.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj m).inv.app
          M ≫ (evaluation.{c, v, max c v r} J B τ m).map f) ≫ (ePull m).inv.app N) ≫
        (transition.{c, v, max c v r} J' F σ h).app (pull.obj N) =
      (transition.{c, v, max c v r} J' F σ h).app M ≫
        (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J' F σ h)).map
          ((adj n).homEquiv _ _
            ((extensionEvaluationIso.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj n).inv.app
              M ≫ (evaluation.{c, v, max c v r} J B τ n).map f) ≫ (ePull n).inv.app N) := by
  refine (transpose_transition_iff.{c, v, r} J B τ J' F σ pull P ePull θ hθ L adj
    M N h _ _).1 ?_
  rw [Category.assoc, (transition.{c, v, max c v r} J B τ h).naturality f, ← Category.assoc,
    extensionEvaluationIso_transition, Category.assoc, Functor.comp_map,
    CategoryTheory.Functor.map_comp]

include hθ in
private theorem extensionHomEquiv_symm_comm (M : Systems.{c, v, max c v r} J' F σ)
    (N : Systems.{c, v, max c v r} J B τ) (g : M ⟶ pull.obj N) {m n : ℕ} (h : n ≤ m) :
    ((extensionEvaluationIso.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj m).hom.app M ≫
        ((adj m).homEquiv _ _).symm
          ((evaluation.{c, v, max c v r} J' F σ m).map g ≫ (ePull m).hom.app N)) ≫
        (transition.{c, v, max c v r} J B τ h).app N =
      (transition.{c, v, max c v r} J B τ h).app
          ((extension.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj).obj M) ≫
        (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).map
          ((extensionEvaluationIso.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj n).hom.app
            M ≫ ((adj n).homEquiv _ _).symm
              ((evaluation.{c, v, max c v r} J' F σ n).map g ≫ (ePull n).hom.app N)) := by
  have hg := (transpose_transition_iff.{c, v, r} J B τ J' F σ pull P ePull θ hθ L adj
    M N h (((adj _).homEquiv _ _).symm
      ((evaluation.{c, v, max c v r} J' F σ _).map g ≫ (ePull _).hom.app N))
    (((adj _).homEquiv _ _).symm
      ((evaluation.{c, v, max c v r} J' F σ _).map g ≫ (ePull _).hom.app N))).2 (by
    simp only [Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id_app]
    erw [Category.id_comp]
    exact (transition.{c, v, max c v r} J' F σ h).naturality g)
  have ht := extensionEvaluationIso_transition.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq
    L adj M h
  rw [← Iso.app_inv, Iso.inv_comp_eq] at ht
  rw [Category.assoc, hg, ht, Category.assoc, Category.assoc,
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app_assoc]
  rfl

/-- The Hom bijection of the levelwise left adjoint. -/
private def extensionHomEquiv (M : Systems.{c, v, max c v r} J' F σ)
    (N : Systems.{c, v, max c v r} J B τ) :
    ((extension.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj).obj M ⟶ N) ≃
      (M ⟶ pull.obj N) where
  toFun f := systemHomMk.{c, v, r} J' F σ
    (fun k ↦ (adj k).homEquiv _ _
      ((extensionEvaluationIso.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj k).inv.app M ≫
        (evaluation.{c, v, max c v r} J B τ k).map f) ≫ (ePull k).inv.app N)
    (extensionHomEquiv_comm.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj M N f)
  invFun g := systemHomMk.{c, v, r} J B τ
    (fun k ↦ (extensionEvaluationIso.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj k).hom.app
        M ≫ ((adj k).homEquiv _ _).symm
          ((evaluation.{c, v, max c v r} J' F σ k).map g ≫ (ePull k).hom.app N))
    (extensionHomEquiv_symm_comm.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj M N g)
  left_inv f := by
    apply system_hom_ext.{c, v, r} J B τ
    intro n
    rw [systemHomMk_evaluation.{c, v, r}, systemHomMk_evaluation.{c, v, r}, Category.assoc,
      Iso.inv_hom_id_app]
    erw [Category.comp_id]
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_app_assoc]
  right_inv g := by
    apply system_hom_ext.{c, v, r} J' F σ
    intro n
    rw [systemHomMk_evaluation.{c, v, r}, systemHomMk_evaluation.{c, v, r},
      Iso.inv_hom_id_app_assoc, Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]

private theorem extensionHomEquiv_evaluation (M : Systems.{c, v, max c v r} J' F σ)
    (N : Systems.{c, v, max c v r} J B τ)
    (f : (extension.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj).obj M ⟶ N) (n : ℕ) :
    (evaluation.{c, v, max c v r} J' F σ n).map
        (extensionHomEquiv.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj M N f) =
      (adj n).homEquiv _ _
        ((extensionEvaluationIso.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj n).inv.app M ≫
          (evaluation.{c, v, max c v r} J B τ n).map f) ≫ (ePull n).inv.app N :=
  systemHomMk_evaluation.{c, v, r} J' F σ _
    (extensionHomEquiv_comm.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj M N f) n

private theorem extensionHomEquiv_symm_evaluation (M : Systems.{c, v, max c v r} J' F σ)
    (N : Systems.{c, v, max c v r} J B τ) (g : M ⟶ pull.obj N) (n : ℕ) :
    (evaluation.{c, v, max c v r} J B τ n).map
        ((extensionHomEquiv.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj M N).symm g) =
      (extensionEvaluationIso.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj n).hom.app M ≫
        ((adj n).homEquiv _ _).symm
          ((evaluation.{c, v, max c v r} J' F σ n).map g ≫ (ePull n).hom.app N) :=
  systemHomMk_evaluation.{c, v, r} J B τ _
    (extensionHomEquiv_symm_comm.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj M N g) n

variable [∀ n, PreservesFiniteLimits (L n)]

include adj in
/-- The left adjoint on systems is exact. -/
theorem extension_exact :
    PreservesFiniteLimits (extension.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj) ∧
      PreservesFiniteColimits (extension.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj) := by
  let G := OrdinarySource.sourceStrictFunctor.{c, v, r} J' F σ ⋙
    extensionStrictFunctor.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj
  have : ∀ n, PreservesFiniteColimits (L n) := fun n ↦ by
    have := (adj n).leftAdjoint_preservesColimits
    infer_instance
  have hGl (n : ℕ) : PreservesFiniteLimits
      (G ⋙ SheafOfModules.systemEvaluation (rings.{c, v, max c v r} J B τ) n) := by
    change PreservesFiniteLimits (evaluation.{c, v, max c v r} J' F σ n ⋙ L n)
    infer_instance
  have hGc (n : ℕ) : PreservesFiniteColimits
      (G ⋙ SheafOfModules.systemEvaluation (rings.{c, v, max c v r} J B τ) n) := by
    change PreservesFiniteColimits (evaluation.{c, v, max c v r} J' F σ n ⋙ L n)
    infer_instance
  obtain ⟨hl, hc⟩ := strictFunctor_exact.{c, v, r} J B τ G
  exact ⟨comp_preservesFiniteLimits G
    (SheafOfModules.strictSystemSequenceEquivalence (rings.{c, v, max c v r} J B τ)).functor,
    comp_preservesFiniteColimits G
      (SheafOfModules.strictSystemSequenceEquivalence (rings.{c, v, max c v r} J B τ)).functor⟩

include ePull hθ huniq adj in
/-- **Left adjoints of inverse image on strict systems.** If the level functors `P n` of a
functor `pull` of strict systems have exact left adjoints, then `pull` has an exact left
adjoint. -/
theorem exists_exact_leftAdjoint_of_levelwise :
    ∃ G : Systems.{c, v, max c v r} J' F σ ⥤ Systems.{c, v, max c v r} J B τ,
      PreservesFiniteLimits G ∧ PreservesFiniteColimits G ∧ Nonempty (G ⊣ pull) := by
  refine ⟨extension.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj,
    (extension_exact.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj).1,
    (extension_exact.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj).2,
    ⟨Adjunction.mkOfHomEquiv
      { homEquiv := extensionHomEquiv.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj
        homEquiv_naturality_left_symm := fun {X' X Y} f g ↦ ?_
        homEquiv_naturality_right := fun {X Y Y'} f g ↦ ?_ }⟩⟩
  · apply system_hom_ext.{c, v, r} J B τ
    intro n
    have hn := (extensionEvaluationIso.{c, v, r} J B τ J' F σ pull P ePull θ hθ huniq L adj
      n).hom.naturality f
    simp only [Functor.comp_map] at hn
    rw [CategoryTheory.Functor.map_comp, extensionHomEquiv_symm_evaluation,
      extensionHomEquiv_symm_evaluation, CategoryTheory.Functor.map_comp, Category.assoc,
      Adjunction.homEquiv_naturality_left_symm, reassoc_of% hn]
  · apply system_hom_ext.{c, v, r} J' F σ
    intro n
    rw [CategoryTheory.Functor.map_comp, extensionHomEquiv_evaluation,
      extensionHomEquiv_evaluation, CategoryTheory.Functor.map_comp, ← Category.assoc,
      Adjunction.homEquiv_naturality_right, Category.assoc, Category.assoc]
    congr 1
    exact (ePull n).inv.naturality g

end WeilConjectures.SemilinearSections

end
