/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.InternalHom
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.InternalHomFree

/-! # Extending the affine Hom comparison from rank one to finite free modules

## References

* Stacks Project, Tags 01HV and 0BQZ
-/

@[expose] public section

set_option autoImplicit false
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry

/-- A natural forward Hom comparison invertible in rank one is invertible
on every finite free source, with arbitrary coefficients (Stacks, Tags 01HV, 0BQZ). -/
theorem affine_hom_comparison_isIso_of_finite_free
    {Y : Scheme.{u}} (U : Y.affineOpens)
    (T : ModuleCat.{u} Γ(Y, U.val) ⥤ U.val.toScheme.Modules)
    (hT : T.Additive)
    (c : ∀ (M N : ModuleCat.{u} Γ(Y, U.val)),
      T.obj (ModuleCat.of Γ(Y, U.val) (M ⟶ N)) ⟶
        SheafOfModules.homObj (R := U.val.toScheme.toRingedSpace.sheaf)
          (T.obj M) (T.obj N))
    (hpre : ∀ (M M' N : ModuleCat.{u} Γ(Y, U.val)) (f : M' ⟶ M),
      c M N ≫ SheafOfModules.homObjMap (R := U.val.toScheme.toRingedSpace.sheaf)
        (T.map f) (𝟙 (T.obj N)) =
      T.map (ModuleCat.ofHom (Linear.leftComp Γ(Y, U.val) N f)) ≫ c M' N)
    (hunit : ∀ N : ModuleCat.{u} Γ(Y, U.val),
      IsIso (c (ModuleCat.of Γ(Y, U.val) Γ(Y, U.val)) N))
    (M N : ModuleCat.{u} Γ(Y, U.val))
    [Module.Free Γ(Y, U.val) M] [Module.Finite Γ(Y, U.val) M] : IsIso (c M N) := by
  classical
  have := hT
  have := hunit N
  let A := Γ(Y, U.val)
  let B := ModuleCat.of A A
  let b := Module.Free.chooseBasis A M
  have := Fintype.ofFinite (Module.Free.ChooseBasisIndex A M)
  let inc (i : Module.Free.ChooseBasisIndex A M) : B ⟶ M :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton A M (b i))
  let proj (i : Module.Free.ChooseBasisIndex A M) : M ⟶ B := ModuleCat.ofHom (b.coord i)
  have hsplit : ∑ i, proj i ≫ inc i = 𝟙 M := by
    ext m
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    change ∑ i, b.repr m i • b i = m
    exact b.sum_repr m
  let L {P Q : ModuleCat.{u} A} (f : P ⟶ Q) :=
    T.map (ModuleCat.ofHom (Linear.leftComp A N f))
  let H {P Q : ModuleCat.{u} A} (f : P ⟶ Q) :=
    SheafOfModules.homObjMap (R := U.val.toScheme.toRingedSpace.sheaf)
      (T.map f) (𝟙 (T.obj N))
  have hLcomp {P Q S : ModuleCat.{u} A} (f : P ⟶ Q) (g : Q ⟶ S) :
      L g ≫ L f = L (f ≫ g) := by
    dsimp [L]
    rw [← T.map_comp]
    congr 1
  have hHcomp {P Q S : ModuleCat.{u} A} (f : P ⟶ Q) (g : Q ⟶ S) :
      H g ≫ H f = H (f ≫ g) := by
    simp [H, T.map_comp]
  have hLsplit : ∑ i, L (proj i ≫ inc i) = 𝟙 _ := by
    dsimp [L]
    rw [← T.map_sum]
    have heq : (∑ i, ModuleCat.ofHom (Linear.leftComp A N (proj i ≫ inc i))) =
        𝟙 (ModuleCat.of A (M ⟶ N)) := by
      ext h m
      have hm := ConcreteCategory.congr_hom hsplit m
      simpa [ModuleCat.comp_apply, map_sum] using congrArg h hm
    rw [heq, T.map_id]
  have hHsplit : ∑ i, H (proj i ≫ inc i) = 𝟙 _ := by
    let G := (SheafOfModules.homFunctor U.val.toScheme.toRingedSpace.sheaf).flip.obj (T.obj N)
    change ∑ i, G.map (T.map (proj i ≫ inc i)).op = 𝟙 _
    rw [← G.map_sum, ← op_sum, ← T.map_sum, hsplit, T.map_id, op_id, G.map_id]
  have hnat {P Q : ModuleCat.{u} A} (f : P ⟶ Q) :
      c Q N ≫ H f = L f ≫ c P N := hpre Q P N f
  let d := ∑ i, H (inc i) ≫ inv (c B N) ≫ L (proj i)
  refine ⟨⟨d, ?_, ?_⟩⟩
  · dsimp [d]
    rw [Preadditive.comp_sum]
    calc
      _ = ∑ i, L (inc i) ≫ L (proj i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Category.assoc, hnat (inc i)]
        simp
      _ = 𝟙 _ := by simpa only [hLcomp] using hLsplit
  · dsimp [d]
    rw [Preadditive.sum_comp]
    calc
      _ = ∑ i, H (inc i) ≫ H (proj i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Category.assoc, Category.assoc, ← hnat (proj i)]
        simp
      _ = 𝟙 _ := by simpa only [hHcomp] using hHsplit

end AlgebraicGeometry
