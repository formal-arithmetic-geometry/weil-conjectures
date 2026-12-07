/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyLeray

/-!
# The Leray map on base changes to opens

For `h : Y ⟶ T`, an open `O` of `T` and a cartesian square
```
Z --p--> Y
|        |
r        h
v        v
O --ι--> T
```
the Leray map `Hᵠ(Z, 𝒪) ⟶ Γ(O, Rᵠh_* 𝒪_Y)` is the Leray map of `h⁻¹ O` transported along the
canonical isomorphism `h⁻¹ O ≅ Z`. We also record that pullback on the cohomology of the
structure sheaf is semilinear.

## Main definitions

- `AlgebraicGeometry.Scheme.Modules.unitLerayMapOfIsPullback`

## Main statements

- `AlgebraicGeometry.Scheme.Modules.unitCohomologyPullback_smul`
- `AlgebraicGeometry.Scheme.Modules.unitLerayMapOfIsPullback_bijective`
- `AlgebraicGeometry.Scheme.Modules.unitLerayMapOfIsPullback_restrict`
- `AlgebraicGeometry.Scheme.Modules.unitLerayMapOfIsPullback_smul`

## References

* Stacks Project, Tags 01E4, 01F7 and 01XJ
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] cohomologyHasSheafify cohomologyHasExt

/-- Pullback on the cohomology of the structure sheaf is semilinear: `t^*(a • x) = t^♯a • t^*x`.
-/
theorem unitCohomologyPullback_smul {X Y : Scheme.{u}} (t : Y ⟶ X) (q : ℕ) (a : Γ(X, ⊤))
    (x : H (SheafOfModules.unit X.ringCatSheaf) q) :
    unitCohomologyPullback t q (a • x) = t.appTop a • unitCohomologyPullback t q x := by
  have hc : smulHom (X := X) (SheafOfModules.unit X.ringCatSheaf) a ≫
      SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom =
    SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom ≫
      (pushforward t).map (smulHom (X := Y) (SheafOfModules.unit Y.ringCatSheaf) (t.appTop a)) := by
    rw [pushforward_map_smulHom]
    exact smulHom_naturality _ a
  exact sheafComparison_naturality (invImage t) (constIso t).symm _ _ _ _
    (coeff_naturality t _ _ _ _ hc) q x


variable {Y T Z : Scheme.{u}} {h : Y ⟶ T} {O : T.Opens} {p : Z ⟶ Y} {r : Z ⟶ O.toScheme}

/-- The canonical isomorphism `h⁻¹ O ≅ Z` for a cartesian square `Z ⟶ Y` over `O ⟶ T`. -/
def lerayPullbackIso (hsq : IsPullback p r h O.ι) : (h ⁻¹ᵁ O).toScheme ≅ Z :=
  (isPullback_morphismRestrict h O).flip.isoIsPullback _ _ hsq

@[reassoc (attr := simp)]
lemma lerayPullbackIso_hom_fst (hsq : IsPullback p r h O.ι) :
    (lerayPullbackIso hsq).hom ≫ p = (h ⁻¹ᵁ O).ι :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

@[reassoc (attr := simp)]
lemma lerayPullbackIso_hom_snd (hsq : IsPullback p r h O.ι) :
    (lerayPullbackIso hsq).hom ≫ r = h ∣_ O :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- The **Leray map** `Hᵠ(Z, 𝒪) ⟶ Γ(O, Rᵠh_* 𝒪_Y)` of a cartesian square `Z ⟶ Y` over the
inclusion of an open `O` of `T`. -/
def unitLerayMapOfIsPullback (hsq : IsPullback p r h O.ι) (q : ℕ) :
    H (SheafOfModules.unit Z.ringCatSheaf) q →+
      Γ((higherDirectImage h q).obj (SheafOfModules.unit Y.ringCatSheaf), O) :=
  (unitLerayMap h q O).comp (unitCohomologyPullback (lerayPullbackIso hsq).hom q)

lemma unitLerayMapOfIsPullback_apply (hsq : IsPullback p r h O.ι) (q : ℕ)
    (z : H (SheafOfModules.unit Z.ringCatSheaf) q) :
    unitLerayMapOfIsPullback hsq q z =
      unitLerayMap h q O (unitCohomologyPullback (lerayPullbackIso hsq).hom q z) :=
  rfl

/-- Pullback along an isomorphism is bijective on the cohomology of the structure sheaf. -/
theorem unitCohomologyPullback_bijective_of_isIso {X X' : Scheme.{u}} (e : X' ⟶ X) [IsIso e]
    (q : ℕ) : Function.Bijective (unitCohomologyPullback e q) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨unitCohomologyPullback (inv e) q, fun x ↦ ?_,
    fun x ↦ ?_⟩
  · rw [← unitCohomologyPullback_comp, IsIso.inv_hom_id, unitCohomologyPullback_id]
  · rw [← unitCohomologyPullback_comp, IsIso.hom_inv_id, unitCohomologyPullback_id]

/-- The Leray map of a cartesian square is bijective over an affine open. -/
theorem unitLerayMapOfIsPullback_bijective [QuasiCompact h] [QuasiSeparated h]
    (hsq : IsPullback p r h O.ι) (q : ℕ) (hO : IsAffineOpen O) :
    Function.Bijective (unitLerayMapOfIsPullback hsq q) :=
  (unitLerayMap_bijective h q O hO).comp (unitCohomologyPullback_bijective_of_isIso _ q)

/-- The Leray maps of cartesian squares over nested opens commute with restriction. -/
theorem unitLerayMapOfIsPullback_restrict (hsq : IsPullback p r h O.ι) {O' : T.Opens}
    {Z' : Scheme.{u}} {p' : Z' ⟶ Y} {r' : Z' ⟶ O'.toScheme} (hsq' : IsPullback p' r' h O'.ι)
    (e : O' ≤ O) (m : Z' ⟶ Z) (hm : m ≫ p = p') (q : ℕ)
    (z : H (SheafOfModules.unit Z.ringCatSheaf) q) :
    unitLerayMapOfIsPullback hsq' q (unitCohomologyPullback m q z) =
      ((higherDirectImage h q).obj (SheafOfModules.unit Y.ringCatSheaf)).presheaf.map
        (homOfLE e).op (unitLerayMapOfIsPullback hsq q z) := by
  have hsq'' : (lerayPullbackIso hsq').hom ≫ m =
      Y.homOfLE (h.preimage_mono e) ≫ (lerayPullbackIso hsq).hom := by
    have hfst : ((lerayPullbackIso hsq').hom ≫ m) ≫ p =
        (Y.homOfLE (h.preimage_mono e) ≫ (lerayPullbackIso hsq).hom) ≫ p := by
      rw [Category.assoc, hm, lerayPullbackIso_hom_fst, Category.assoc,
        lerayPullbackIso_hom_fst, Scheme.homOfLE_ι]
    refine hsq.hom_ext hfst ?_
    rw [← cancel_mono O.ι]
    simp only [Category.assoc, ← hsq.w]
    simp only [← Category.assoc, hfst]
  rw [unitLerayMapOfIsPullback_apply, unitLerayMapOfIsPullback_apply,
    ← unitCohomologyPullback_comp, hsq'', unitCohomologyPullback_comp]
  exact unitLerayMap_restrict h q e _

/-- The Leray map of a cartesian square is linear over `Γ(O, 𝒪)`. -/
theorem unitLerayMapOfIsPullback_smul (hsq : IsPullback p r h O.ι) (q : ℕ) (a : Γ(T, O))
    (z : H (SheafOfModules.unit Z.ringCatSheaf) q) :
    unitLerayMapOfIsPullback hsq q (r.appTop (O.topIso.inv a) • z) =
      a • unitLerayMapOfIsPullback hsq q z := by
  have hb : (lerayPullbackIso hsq).hom.appTop (r.appTop (O.topIso.inv a)) =
      (h.resLE O (h ⁻¹ᵁ O) le_rfl ≫ O.toSpecΓ).appTop ((Scheme.ΓSpecIso Γ(T, O)).inv a) := by
    rw [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, Scheme.Hom.resLE_eq_morphismRestrict,
      ← lerayPullbackIso_hom_snd hsq, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  rw [unitLerayMapOfIsPullback_apply, unitLerayMapOfIsPullback_apply, unitCohomologyPullback_smul,
    hb, unitLerayMap_smul]
end

end AlgebraicGeometry.Scheme.Modules
