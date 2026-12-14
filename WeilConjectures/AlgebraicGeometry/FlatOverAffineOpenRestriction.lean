/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.Basic
public import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.IsFlatOver
public import WeilConjectures.AlgebraicGeometry.DerivedOpenRestrictionMaps

/-! # Relative flatness after restriction to an affine base chart

## References

* [Stacks Project, Tag 01U4](https://stacks.math.columbia.edu/tag/01U4)
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory Opposite TopologicalSpace
namespace AlgebraicGeometry

private theorem flatOver_morphismRestrict
    {X S : Scheme.{u}} (f : X ⟶ S) (G : X.Modules)
    (hflat : Scheme.Modules.IsFlatOver G f) (V : S.Opens) :
    Scheme.Modules.IsFlatOver ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj G)
      (f ∣_ V) := by
  intro V0 U0 e
  let V1 : S.affineOpens := ⟨V.ι ''ᵁ V0.val, V0.property.image_of_isOpenImmersion V.ι⟩
  let U1 : X.affineOpens :=
    ⟨(f ⁻¹ᵁ V).ι ''ᵁ U0.val, U0.property.image_of_isOpenImmersion (f ⁻¹ᵁ V).ι⟩
  have e1 : U1.val ≤ f ⁻¹ᵁ V1.val :=
    ((f ⁻¹ᵁ V).ι.image_mono e).trans (image_morphismRestrict_preimage f V V0.val).le
  have hh := hflat V1 U1 e1
  rw [morphismRestrict_appLE]
  convert hh using 1 <;> try rfl
  ext r m
  change (G.smul (((f ⁻¹ᵁ V).ι.appIso U0.val).inv.hom
    ((f.appLE V1.val U1.val e1).hom r))).asHom.hom m =
      (G.smul ((f.appLE V1.val U1.val e1).hom r)).asHom.hom m
  rw [Scheme.Opens.ι_appIso]
  rfl

private theorem flatOver_postcomp_iso
    {X S T : Scheme.{u}} (f : X ⟶ S) (k : S ⟶ T) [IsIso k] (G : X.Modules)
    (hflat : Scheme.Modules.IsFlatOver G f) : Scheme.Modules.IsFlatOver G (f ≫ k) := by
  intro V U e
  let V1 : S.affineOpens := ⟨k ⁻¹ᵁ V.val, V.property.preimage_of_isIso k⟩
  have e1 : U.val ≤ f ⁻¹ᵁ V1.val := by simpa only [Scheme.Hom.comp_preimage] using e
  let φ := k.app V.val
  let ψ := f.appLE V1.val U.val e1
  let : Module Γ(S, V1.val) Γ(G, U.val) := Module.compHom _ ψ.hom
  have : Module.Flat Γ(S, V1.val) Γ(G, U.val) := hflat V1 U e1
  let : Algebra Γ(T, V.val) Γ(S, V1.val) := φ.hom.toAlgebra
  have : Module.Flat Γ(T, V.val) Γ(S, V1.val) :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso φ)
  let : Module Γ(T, V.val) Γ(G, U.val) := Module.compHom _ φ.hom
  have : IsScalarTower Γ(T, V.val) Γ(S, V1.val) Γ(G, U.val) :=
    ⟨fun a b m ↦ mul_smul _ _ _⟩
  have hh := Module.Flat.trans Γ(T, V.val) Γ(S, V1.val) Γ(G, U.val)
  simpa only [Scheme.Hom.comp_appLE] using hh

/-- The explicitly restricted module remains flat over the spectrum chart of the base
(Stacks, Tag 01U4). -/
theorem isFlatOver_affineOpenRestriction
    {X S : Scheme.{u}} (f : X ⟶ S) (G : X.Modules)
    [SheafOfModules.IsQuasicoherent.{u} G]
    (hflat : Scheme.Modules.IsFlatOver G f) (V : S.affineOpens) :
    Scheme.Modules.IsFlatOver ((schemeOpenRestriction X (f ⁻¹ᵁ V.val)).obj G)
      ((f ∣_ V.val) ≫ V.property.isoSpec.hom) := by
  refine Scheme.Modules.IsFlatOver.of_iso
    ((Scheme.Modules.overFunctorEquiv (f ⁻¹ᵁ V.val)).app G).symm ?_
  exact flatOver_postcomp_iso (f ∣_ V.val) V.property.isoSpec.hom _
    (flatOver_morphismRestrict f G hflat V.val)

end AlgebraicGeometry
