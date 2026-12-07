/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import WeilConjectures.AlgebraicGeometry.Curve.CartesianUnitCohomologyTransport
import WeilConjectures.AlgebraicGeometry.FlatBaseChangeResolutionIso

/-!
# Flat base change for the cohomology of the structure sheaf

For a cartesian square
```
C' --t'--> C
|          |
g'         g
v          v
V  --t-->  W
```
of schemes with `W` and `V` affine, `t` flat and `g` quasi-compact and quasi-separated, the map
`Γ(V, 𝒪) ⊗_{Γ(W, 𝒪)} Hᵠ(C, 𝒪) ⟶ Hᵠ(C', 𝒪)`, `b ⊗ x ↦ b • t'^* x`, is bijective.

## Main statements

- `AlgebraicGeometry.Scheme.Modules.exists_unitCohomology_flatBaseChange`

## References

* Stacks Project, Tag 02KH
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

/-- The scalar action on `HOver f M q` is the action of `Γ(X, ⊤)` through `f`. -/
lemma HOver_smul_eq {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (M : X.Modules) (q : ℕ) (a : R) (x : HOver f M q) :
    a • x = (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) a • (show M.H q from x) : M.H q) :=
  rfl

/-- The action of `Γ(W, ⊤)` on `HOver (g ≫ W.toSpecΓ) M q` is the action through `g`. -/
lemma HOver_toSpecΓ_smul_eq {X W : Scheme.{u}} (g : X ⟶ W) (M : X.Modules) (q : ℕ)
    (a : Γ(W, ⊤)) (x : HOver (R := Γ(W, ⊤)) (g ≫ W.toSpecΓ) M q) :
    a • x = (g.appTop a • (show M.H q from x) : M.H q) := by
  rw [HOver_smul_eq, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]

/-- **Flat base change for the cohomology of the structure sheaf.** In a cartesian square
`C' ⟶ C` over a flat morphism `t : V ⟶ W` of affine schemes, with `g : C ⟶ W`
quasi-compact and quasi-separated, `b ⊗ x ↦ b • t'^* x` identifies
`Γ(V, 𝒪) ⊗_{Γ(W, 𝒪)} Hᵠ(C, 𝒪)` with `Hᵠ(C', 𝒪)` (Stacks, Tag 02KH). -/
theorem exists_unitCohomology_flatBaseChange {W V C C' : Scheme.{u}} [IsAffine W]
    [IsAffine V] (t : V ⟶ W) [Flat t] (g : C ⟶ W) [QuasiCompact g] [QuasiSeparated g]
    {g' : C' ⟶ V} {t' : C' ⟶ C} (hsq : IsPullback t' g' g t) (n : ℕ) :
    letI := t.appTop.hom.toAlgebra
    ∃ e : TensorProduct Γ(W, ⊤) Γ(V, ⊤)
        (HOver (R := Γ(W, ⊤)) (g ≫ W.toSpecΓ) (SheafOfModules.unit C.ringCatSheaf) n) ≃+
        H (SheafOfModules.unit C'.ringCatSheaf) n,
      ∀ (b : Γ(V, ⊤)) (x : H (SheafOfModules.unit C.ringCatSheaf) n),
        e (b ⊗ₜ x) = g'.appTop b • unitCohomologyPullback t' n x := by
  let := t.appTop.hom.toAlgebra
  have : Module.Flat Γ(W, ⊤) Γ(V, ⊤) := t.flat_appTop
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace g
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated g
  have : (SheafOfModules.unit C.ringCatSheaf).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_unit (R := C.ringCatSheaf)
  have hbot : IsPullback t V.toSpecΓ W.toSpecΓ
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(W, ⊤) Γ(V, ⊤)))) :=
    IsPullback.of_vert_isIso ⟨Scheme.toSpecΓ_naturality t⟩
  obtain ⟨T, hT⟩ := exists_cartesian_unit_cohomology_transport (g ≫ W.toSpecΓ)
    (hsq.paste_vert hbot) n
  let B := LinearEquiv.ofBijective _
    (H.baseChange_bijective_of_flat (B := Γ(V, ⊤)) (g ≫ W.toSpecΓ)
      (SheafOfModules.unit C.ringCatSheaf) n)
  refine ⟨(B.trans T.symm).toAddEquiv, fun b x ↦ ?_⟩
  have hx : T.symm (H.baseChangeLinear (S := Γ(V, ⊤)) (g ≫ W.toSpecΓ)
      (SheafOfModules.unit C.ringCatSheaf) n x) = unitCohomologyPullback t' n x :=
    T.symm_apply_eq.mpr (hT x).symm
  have hb : B (b ⊗ₜ x) = b • H.baseChangeLinear (S := Γ(V, ⊤)) (g ≫ W.toSpecΓ)
      (SheafOfModules.unit C.ringCatSheaf) n x :=
    TensorProduct.AlgebraTensorModule.lift_tmul _ _ _
  calc (B.trans T.symm).toAddEquiv (b ⊗ₜ x)
      = T.symm (b • H.baseChangeLinear (S := Γ(V, ⊤)) (g ≫ W.toSpecΓ)
          (SheafOfModules.unit C.ringCatSheaf) n x) := congrArg T.symm hb
    _ = b • (show HOver (R := Γ(V, ⊤)) (g' ≫ V.toSpecΓ) (SheafOfModules.unit C'.ringCatSheaf) n
          from unitCohomologyPullback t' n x) :=
      (T.symm.map_smul b _).trans (congrArg (b • ·) hx)
    _ = g'.appTop b • unitCohomologyPullback t' n x := HOver_toSpecΓ_smul_eq g' _ n b _

end

end AlgebraicGeometry.Scheme.Modules
