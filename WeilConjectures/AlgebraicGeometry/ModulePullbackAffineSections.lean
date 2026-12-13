/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.TensorPullbackAdjunction
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicGeometry.AffineScheme
import WeilConjectures.AlgebraicGeometry.ModulePullbackAffineSectionsBijective
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Sections of module pullback on affine opens

## References

* [Stacks, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks, Tag 01IA](https://stacks.math.columbia.edu/tag/01IA)
* [Stacks, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
* [Stacks, Tag 00A0](https://stacks.math.columbia.edu/tag/00A0)
* [Stacks, Tag 0097](https://stacks.math.columbia.edu/tag/0097)
-/

@[expose] public section

universe u

open CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The affine sections comparison is a bijective linear map, linear also for the action
of `B` on the second tensor factor, with its canonical pure-tensor formula and naturality.
The `B`-action on `G(V) ⊗[A] B` is written by swapping to `B ⊗[A] G(V)`, applying the usual
left-factor action, and swapping back. -/
theorem exists_tensorPullback_affine_sections
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.affineOpens) (U : X.affineOpens)
    (hUV : U.val ≤ f ⁻¹ᵁ V.val) :
    letI : Algebra Γ(Y, V.val) Γ(X, U.val) := (f.appLE V.val U.val hUV).hom.toAlgebra
    letI : ∀ G : Y.Modules, Module Γ(Y, V.val) Γ((tensorPullback f).obj G, U.val) :=
      fun _G ↦ Module.compHom _ (f.appLE V.val U.val hUV).hom
    ∃ c : ∀ (G : Y.Modules) (_ : G.IsQuasicoherent),
      (Γ(G, V.val) ⊗[Γ(Y, V.val)] Γ(X, U.val)) →ₗ[Γ(Y, V.val)]
        Γ((tensorPullback f).obj G, U.val),
      (∀ (G : Y.Modules) (hG : G.IsQuasicoherent), Function.Bijective (c G hG)) ∧
      (∀ (G : Y.Modules) (hG : G.IsQuasicoherent) (b : Γ(X, U.val))
          (t : Γ(G, V.val) ⊗[Γ(Y, V.val)] Γ(X, U.val)),
        c G hG ((TensorProduct.comm Γ(Y, V.val) Γ(G, V.val) Γ(X, U.val)).symm
          (b • TensorProduct.comm Γ(Y, V.val) Γ(G, V.val) Γ(X, U.val) t)) = b • c G hG t) ∧
      (∀ (G : Y.Modules) (hG : G.IsQuasicoherent) (s : Γ(G, V.val)) (b : Γ(X, U.val)),
        c G hG (s ⊗ₜ[Γ(Y, V.val)] b) =
          b • ((tensorPullback f).obj G).presheaf.map (homOfLE hUV).op
            (((Classical.choose (exists_tensorPullbackAdjunction f)).unit.app G).val.app
              (op V.val) s)) ∧
      (∀ (G G' : Y.Modules) (hG : G.IsQuasicoherent) (hG' : G'.IsQuasicoherent)
          (a : G ⟶ G') (t : Γ(G, V.val) ⊗[Γ(Y, V.val)] Γ(X, U.val)),
        ((tensorPullback f).map a).app U.val (c G hG t) =
          c G' hG' (TensorProduct.map (a.val.app (op V.val)).hom LinearMap.id t)) := by
  classical
  dsimp only
  let : Algebra Γ(Y, V.val) Γ(X, U.val) := (f.appLE V.val U.val hUV).hom.toAlgebra
  let : ∀ G : Y.Modules, Module Γ(Y, V.val) Γ((tensorPullback f).obj G, U.val) :=
    fun G ↦ Module.compHom _ (f.appLE V.val U.val hUV).hom
  let e (G : Y.Modules) : Γ(G, V.val) →ₗ[Γ(Y, V.val)]
      Γ((tensorPullback f).obj G, U.val) :=
    { toFun := fun s ↦ ((tensorPullback f).obj G).presheaf.map (homOfLE hUV).op
        (((Classical.choose (exists_tensorPullbackAdjunction f)).unit.app G).val.app
          (op V.val) s)
      map_add' := by
        intro s t
        rw [((Classical.choose (exists_tensorPullbackAdjunction f)).unit.app G).val.app
          (op V.val) |>.hom.map_add]
        exact (((tensorPullback f).obj G).presheaf.map (homOfLE hUV).op).hom.map_add _ _
      map_smul' := by
        intro a s
        rw [((Classical.choose (exists_tensorPullbackAdjunction f)).unit.app G).val.app
          (op V.val) |>.hom.map_smul]
        change ((tensorPullback f).obj G).presheaf.map (homOfLE hUV).op
          ((f.app V.val).hom a • _) = _
        rw [Scheme.Modules.map_smul]
        rfl }
  let c (G : Y.Modules) : (Γ(G, V.val) ⊗[Γ(Y, V.val)] Γ(X, U.val)) →ₗ[Γ(Y, V.val)]
      Γ((tensorPullback f).obj G, U.val) :=
    TensorProduct.lift (LinearMap.mk₂ Γ(Y, V.val) (fun s b ↦ b • e G s)
      (by intros; simp [smul_add])
      (by
        intro a s b
        rw [LinearMap.map_smul]
        change b • ((f.appLE V.val U.val hUV).hom a • e G s) =
          (f.appLE V.val U.val hUV).hom a • (b • e G s)
        exact smul_comm _ _ _)
      (by intros; simp [add_smul])
      (by
        intro a s b
        change ((f.appLE V.val U.val hUV).hom a * b) • e G s =
          (f.appLE V.val U.val hUV).hom a • (b • e G s)
        exact mul_smul _ _ _))
  have hp (G : Y.Modules) (s : Γ(G, V.val)) (b : Γ(X, U.val)) :
      c G (s ⊗ₜ[Γ(Y, V.val)] b) = b • e G s := by
    exact TensorProduct.lift.tmul _ _
  refine ⟨fun G _ ↦ c G, ?_, ?_, ?_, ?_⟩
  · intro G hG
    apply tensorPullback_affine_sections_bijective f V U hUV G hG (c G)
    exact hp G
  · intro G hG b t
    induction t using TensorProduct.inductionOn with
    | tmul s d => simp [hp, TensorProduct.smul_tmul', mul_smul]
    | add t t' ht ht' => simp_all only [map_add, smul_add]
  · intro G hG s b
    exact hp G s b
  · intro G G' hG hG' a t
    induction t using TensorProduct.inductionOn with
    | tmul s b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, hp]
      rw [Hom.app_smul]
      congr 1
      have hn := (Classical.choose (exists_tensorPullbackAdjunction f)).unit_naturality a
      have hv := congrArg (fun q ↦ q.val.app (op V.val) s) hn
      have hr := ((tensorPullback f).map a).val.naturality (homOfLE hUV).op
      have hr' := congrArg (fun q ↦ q
        (((Classical.choose (exists_tensorPullbackAdjunction f)).unit.app G).val.app
          (op V.val) s)) hr
      change ((tensorPullback f).map a).app U.val
          (((tensorPullback f).obj G).presheaf.map (homOfLE hUV).op _) = _
      exact hr'.trans (congrArg (fun z ↦
        ((tensorPullback f).obj G').presheaf.map (homOfLE hUV).op z) hv)
    | add t t' ht ht' => simp_all only [map_add]

end AlgebraicGeometry.Scheme.Modules
