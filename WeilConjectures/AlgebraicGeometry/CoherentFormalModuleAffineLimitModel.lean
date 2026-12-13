/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import WeilConjectures.AlgebraicGeometry.CoherentFormalModulesRestrictionObjects
public import WeilConjectures.AlgebraicGeometry.CoherentFormalModule

import WeilConjectures.AlgebraicGeometry.CoherentFormalModuleAffineLimitEquivalence
import WeilConjectures.AlgebraicGeometry.CoherentFormalModuleAffineLimitComparison

/-! # The finite completed-module model of the affine section-limit functor

## References

* Stacks Project, Tags 087W and 087X
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, the section-limit functor is naturally the restriction functor
followed by the finite completed-module equivalence, inclusion and restriction of scalars.
(Stacks, Tags 087W and 087X). -/
theorem coherentFormalModule_affine_limit_model
    (X : Scheme.{u}) [IsNoetherian X] (I : X.IdealSheafData) (V : X.affineOpens)
    [IsNoetherian V.val.toScheme] :
    ∃ E : CoherentFormalModule V.val.toScheme (I.comap V.val.ι) ≌
      ObjectProperty.FullSubcategory
        (fun N : ModuleCat.{u} (AdicCompletion (I.ideal V) Γ(X, V.val)) ↦
          Module.Finite (AdicCompletion (I.ideal V) Γ(X, V.val)) N),
    Nonempty
      (((IsCoherentFormalModule I).ι ⋙
          (Functor.whiskeringRight ℕᵒᵖ X.Modules (ModuleCat Γ(X, V.val))).obj
            (SheafOfModules.evaluation X.ringCatSheaf (op V.val)) ⋙ lim) ≅
        coherentFormalModulesRestriction I V.val ⋙ E.functor ⋙
          ObjectProperty.ι
            (fun N : ModuleCat.{u} (AdicCompletion (I.ideal V) Γ(X, V.val)) ↦
              Module.Finite (AdicCompletion (I.ideal V) Γ(X, V.val)) N) ⋙
          ModuleCat.restrictScalars
            (algebraMap Γ(X, V.val) (AdicCompletion (I.ideal V) Γ(X, V.val)))) := by
  classical
  obtain ⟨E, p, hlimit, hnatural⟩ := coherentFormalModule_affine_limit_equivalence X I V
  obtain ⟨d⟩ := coherentFormalModule_affine_limit_comparison X I V
  let A := Γ(X, V.val)
  let T := SheafOfModules.evaluation V.val.toScheme.ringCatSheaf (op ⊤) ⋙
    ModuleCat.restrictScalars V.val.topIso.inv.hom
  let D := (IsCoherentFormalModule (I.comap V.val.ι)).ι ⋙
    (Functor.whiskeringRight ℕᵒᵖ V.val.toScheme.Modules (ModuleCat A)).obj T
  let L := E.functor ⋙ ObjectProperty.ι
    (fun N : ModuleCat.{u} (AdicCompletion (I.ideal V) A) ↦
      Module.Finite (AdicCompletion (I.ideal V) A) N) ⋙
    ModuleCat.restrictScalars (algebraMap A (AdicCompletion (I.ideal V) A))
  let e (F : CoherentFormalModule V.val.toScheme (I.comap V.val.ι)) :
      L.obj F ≅ limit (D.obj F) :=
    (hlimit F).some.conePointUniqueUpToIso (limit.isLimit _)
  have he (F : CoherentFormalModule V.val.toScheme (I.comap V.val.ι)) (n : ℕ) :
      (e F).hom ≫ limit.π (D.obj F) (op n) = (p F).app (op n) := by
    exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
  let c : L ≅ D ⋙ lim := NatIso.ofComponents e (by
    intro F G f
    apply limit.hom_ext
    intro n
    have hn := hnatural F G f n.unop
    change L.map f ≫ (e G).hom ≫ limit.π (D.obj G) n =
      ((e F).hom ≫ lim.map (D.map f)) ≫ limit.π (D.obj G) n
    rw [← Category.assoc, Category.assoc, he G n.unop]
    rw [Category.assoc, lim_map, limMap_π, ← Category.assoc, he F n.unop]
    exact hn)
  refine ⟨E, ⟨?_⟩⟩
  exact Functor.isoWhiskerRight d lim ≪≫
    (Functor.associator _ _ _) ≪≫
    (Functor.isoWhiskerLeft (coherentFormalModulesRestriction I V.val) c.symm)

end AlgebraicGeometry
