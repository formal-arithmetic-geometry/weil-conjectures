/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import WeilConjectures.AlgebraicGeometry.CoherentFormalModule
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

import WeilConjectures.AlgebraicGeometry.CoherentFormalModuleAffineSpecTransport
import WeilConjectures.AlgebraicGeometry.CoherentFormalModulesAffine
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Affine section comparisons for coherent formal modules

## References

* Stacks Project, Tags 087W and 087X
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- The finite completed-module equivalence with natural local section cones
(Stacks, Tags 087W and 087X). -/
theorem coherentFormalModule_affine_limit_equivalence
    (X : Scheme.{u}) [IsNoetherian X] (I : X.IdealSheafData) (V : X.affineOpens)
    [IsNoetherian V.val.toScheme] :
    ∃ E : CoherentFormalModule V.val.toScheme (I.comap V.val.ι) ≌
      ObjectProperty.FullSubcategory
        (fun N : ModuleCat.{u} (AdicCompletion (I.ideal V) Γ(X, V.val)) ↦
          Module.Finite (AdicCompletion (I.ideal V) Γ(X, V.val)) N),
    ∃ p : ∀ F : CoherentFormalModule V.val.toScheme (I.comap V.val.ι),
      (Functor.const ℕᵒᵖ).obj
        ((ModuleCat.restrictScalars
          (algebraMap Γ(X, V.val) (AdicCompletion (I.ideal V) Γ(X, V.val)))).obj
            (E.functor.obj F).obj) ⟶
      F.obj ⋙ (SheafOfModules.evaluation V.val.toScheme.ringCatSheaf (op ⊤) ⋙
        ModuleCat.restrictScalars V.val.topIso.inv.hom),
    (∀ F, Nonempty (IsLimit (Cone.mk _ (p F)))) ∧
    (∀ (F G : CoherentFormalModule V.val.toScheme (I.comap V.val.ι))
      (f : F ⟶ G) (n : ℕ),
      (ModuleCat.restrictScalars
        (algebraMap Γ(X, V.val) (AdicCompletion (I.ideal V) Γ(X, V.val)))).map
          (E.functor.map f).hom ≫ (p G).app (op n) =
      (p F).app (op n) ≫
        (SheafOfModules.evaluation V.val.toScheme.ringCatSheaf (op ⊤) ⋙
        ModuleCat.restrictScalars V.val.topIso.inv.hom).map (f.hom.app (op n))) := by
  classical
  let : IsNoetherianRing Γ(X, V.val) :=
    IsLocallyNoetherian.component_noetherian V
  obtain ⟨T, ⟨d⟩⟩ := coherentFormalModule_affine_spec_transport X I V
  obtain ⟨E, p, hl, hn, _⟩ := coherentFormalModules_affine Γ(X, V.val) (I.ideal V)
    (Scheme.IdealSheafData.ofIdealTop
      ((I.ideal V).map (Scheme.ΓSpecIso (CommRingCat.of Γ(X, V.val))).inv.hom)) rfl
  refine ⟨T.trans E, (fun F ↦ p (T.functor.obj F) ≫ (d.app F).inv), ?_, ?_⟩
  · intro F
    exact ⟨(IsLimit.postcomposeInvEquiv (d.app F)
      (Cone.mk _ (p (T.functor.obj F)))).symm (hl (T.functor.obj F)).some⟩
  · intro F G f n
    change (ModuleCat.restrictScalars
      (algebraMap Γ(X, V.val) (AdicCompletion (I.ideal V) Γ(X, V.val)))).map
        (E.functor.map (T.functor.map f)).hom ≫
          ((p (T.functor.obj G)).app (op n) ≫ (d.inv.app G).app (op n)) =
      ((p (T.functor.obj F)).app (op n) ≫ (d.inv.app F).app (op n)) ≫ _
    have h := congrArg (fun a ↦ a.app (op n)) (d.inv.naturality f)
    change moduleSpecΓFunctor.map ((T.functor.map f).hom.app (op n)) ≫
        (d.inv.app G).app (op n) = (d.inv.app F).app (op n) ≫
          (SheafOfModules.evaluation V.val.toScheme.ringCatSheaf (op ⊤) ⋙
            ModuleCat.restrictScalars V.val.topIso.inv.hom).map (f.hom.app (op n)) at h
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (d.inv.app G).app (op n))
        (hn (T.functor.obj F) (T.functor.obj G) (T.functor.map f) n)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg ((p (T.functor.obj F)).app (op n) ≫ ·) h).trans
            (Category.assoc _ _ _).symm)))

end AlgebraicGeometry
