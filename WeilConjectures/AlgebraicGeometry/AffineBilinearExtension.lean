/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme

/-! # Extending bilinear operations from the affine basis

## References

* Stacks Project, Tags 087Z and 0072
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

/-- Sections of a module sheaf agree if they agree on every affine subopen (Stacks, Tag 0072). -/
theorem sections_eq_of_affine {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (a b : Γ(M, U))
    (h : ∀ (V : X.affineOpens) (hVU : V.val ≤ U),
      M.presheaf.map (homOfLE hVU).op a = M.presheaf.map (homOfLE hVU).op b) :
    a = b := by
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩
    (fun i : {V : X.affineOpens // V.val ≤ U} ↦ i.val.val) U
    (fun i ↦ homOfLE i.property) ?_ _ _ (fun i ↦ h i.val i.property)
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.is_open'
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVU⟩, hxV⟩

/-- Natural bilinear operations on the affine basis extend to all opens
(Stacks, Tags 087Z and 0072). -/
theorem affineBilinear_extension {X : Scheme.{u}} (M N P : X.Modules)
    (beta : ∀ V : X.affineOpens,
      M.val.obj (op V.val) →ₗ[Γ(X, V.val)] N.val.obj (op V.val) →ₗ[Γ(X, V.val)]
        P.val.obj (op V.val))
    (hbeta : ∀ (V W : X.affineOpens) (h : W.val ≤ V.val)
      (a : M.val.obj (op V.val)) (b : N.val.obj (op V.val)),
      P.val.map (homOfLE h).op (beta V a b) =
        beta W (M.val.map (homOfLE h).op a) (N.val.map (homOfLE h).op b)) :
    ∃ mu : ∀ U : X.Opens,
      M.val.obj (op U) →ₗ[Γ(X, U)] N.val.obj (op U) →ₗ[Γ(X, U)] P.val.obj (op U),
      (∀ (U V : X.Opens) (h : V ≤ U)
        (a : M.val.obj (op U)) (b : N.val.obj (op U)),
        P.val.map (homOfLE h).op (mu U a b) =
          mu V (M.val.map (homOfLE h).op a) (N.val.map (homOfLE h).op b)) ∧
      (∀ (V : X.affineOpens) (a : M.val.obj (op V.val)) (b : N.val.obj (op V.val)),
        mu V.val a b = beta V a b) := by
  classical
  have hglue (U : X.Opens) (a : Γ(M, U)) (b : Γ(N, U)) :
      ∃ c : Γ(P, U), ∀ (V : X.affineOpens) (hVU : V.val ≤ U),
        P.presheaf.map (homOfLE hVU).op c =
          beta V (M.presheaf.map (homOfLE hVU).op a)
            (N.presheaf.map (homOfLE hVU).op b) := by
    let A := {V : X.affineOpens // V.val ≤ U}
    let t (i : A) := beta i.val (M.presheaf.map (homOfLE i.property).op a)
      (N.presheaf.map (homOfLE i.property).op b)
    have hcover : U ≤ ⨆ i : A, i.val.val := by
      intro x hx
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hx U.is_open'
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVU⟩, hxV⟩
    have hcompat : TopCat.Presheaf.IsCompatible P.presheaf (fun i : A ↦ i.val.val) t := by
      intro i j
      apply sections_eq_of_affine P (i.val.val ⊓ j.val.val)
      intro W hW
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      change P.val.map (homOfLE (hW.trans inf_le_left)).op (t i) =
        P.val.map (homOfLE (hW.trans inf_le_right)).op (t j)
      dsimp [t]
      refine (hbeta i.val W _ _ _).trans (Eq.trans ?_ (hbeta j.val W _ _ _).symm)
      change beta W
          (M.presheaf.map (homOfLE (hW.trans inf_le_left)).op
            (M.presheaf.map (homOfLE i.property).op a))
          (N.presheaf.map (homOfLE (hW.trans inf_le_left)).op
            (N.presheaf.map (homOfLE i.property).op b)) =
        beta W
          (M.presheaf.map (homOfLE (hW.trans inf_le_right)).op
            (M.presheaf.map (homOfLE j.property).op a))
          (N.presheaf.map (homOfLE (hW.trans inf_le_right)).op
            (N.presheaf.map (homOfLE j.property).op b))
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    obtain ⟨c, hc, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨P.presheaf, P.isSheaf⟩
      (fun i : A ↦ i.val.val) U (fun i ↦ homOfLE i.property) hcover t hcompat
    exact ⟨c, fun V hVU ↦ hc ⟨V, hVU⟩⟩
  choose g hg using hglue
  have hadd_right (U : X.Opens) (a : Γ(M, U)) (b c : Γ(N, U)) :
      g U a (b + c) = g U a b + g U a c := by
    apply sections_eq_of_affine P U
    intro V hVU
    simp only [map_add, hg]
  have hsmul_right (U : X.Opens) (a : Γ(M, U)) (r : Γ(X, U)) (b : Γ(N, U)) :
      g U a (r • b) = r • g U a b := by
    apply sections_eq_of_affine P U
    intro V hVU
    simp only [Scheme.Modules.map_smul, hg, LinearMap.map_smul]
  have hadd_left (U : X.Opens) (a b : Γ(M, U)) (c : Γ(N, U)) :
      g U (a + b) c = g U a c + g U b c := by
    apply sections_eq_of_affine P U
    intro V hVU
    simp only [map_add, hg, LinearMap.add_apply]
  have hsmul_left (U : X.Opens) (r : Γ(X, U)) (a : Γ(M, U)) (b : Γ(N, U)) :
      g U (r • a) b = r • g U a b := by
    apply sections_eq_of_affine P U
    intro V hVU
    simp only [Scheme.Modules.map_smul, hg, LinearMap.map_smul,
      LinearMap.smul_apply]
  let mu (U : X.Opens) : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) →ₗ[Γ(X, U)] Γ(P, U) :=
    { toFun := fun a ↦
        { toFun := g U a
          map_add' := hadd_right U a
          map_smul' := hsmul_right U a }
      map_add' := fun a b ↦ LinearMap.ext (hadd_left U a b)
      map_smul' := fun r a ↦ LinearMap.ext (hsmul_left U r a) }
  refine ⟨mu, ?_, ?_⟩
  · intro U V hVU a b
    change P.presheaf.map (homOfLE hVU).op (g U a b) =
      g V (M.presheaf.map (homOfLE hVU).op a) (N.presheaf.map (homOfLE hVU).op b)
    apply sections_eq_of_affine P V
    intro W hWV
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    change P.presheaf.map (homOfLE (hWV.trans hVU)).op (g U a b) =
      P.presheaf.map (homOfLE hWV).op
        (g V (M.presheaf.map (homOfLE hVU).op a) (N.presheaf.map (homOfLE hVU).op b))
    rw [hg, hg]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  · intro V a b
    have h := hg V.val a b V le_rfl
    change g V.val a b = beta V a b
    simpa using h


end AlgebraicGeometry
