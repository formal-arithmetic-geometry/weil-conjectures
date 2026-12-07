/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RawRestrictedCohomologyComparisonCoefficient
public import WeilConjectures.AlgebraicGeometry.Sites.GaFrobenius
public import WeilConjectures.AlgebraicGeometry.CyclicDerivedHomComparisonBijective
public import WeilConjectures.AlgebraicGeometry.AbelianRepresentableCohomologyMapCoefficient

/-!
# Functions on the base act on the raw cohomology presheaf of `𝔾ₐ`

For a morphism `f : X ⟶ S` and an étale `S`-scheme `U`, a function `a ∈ Γ(U, 𝒪)` acts on the raw
cohomology `Hᵠ(X ×_S U, 𝔾ₐ)` (the value at `U` of the raw presheaf whose sheafification is
`Rᵠf_* 𝔾ₐ`) through multiplication by its pullback to `X ×_S U`. The map induced by the
Frobenius of `𝔾ₐ` is `p`-semilinear for this action.

## Main definitions

- `AlgebraicGeometry.Etale.gaRestrictedMul`: multiplication by `a` on the restriction of `𝔾ₐ`
  to `X ×_S U`.
- `AlgebraicGeometry.Etale.higherDirectImageGaEquiv`: the identification of the raw derived
  `Hom` presentation with the cohomology of the restriction of `𝔾ₐ` to `X ×_S U`.
- `AlgebraicGeometry.Etale.higherDirectImageGaSMul`: the action of `a` on the raw cohomology of
  `𝔾ₐ`.

## Main statements

- `AlgebraicGeometry.Etale.higherDirectImageGaSMul_comp_frobenius`: `F (a x) = aᵖ F x`.

## Implementation details

The action is transported along the free-representable comparison
`abelianRepresentableCohomologyMap`, which identifies the raw derived `Hom` presentation with
the cohomology of the restriction of `𝔾ₐ` to `X ×_S U`, from the map induced on cohomology by
`gaRestrictedMul`. Semilinearity follows from the naturality of the comparison in the
coefficient sheaf and from `F (a x) = aᵖ F x` on `𝔾ₐ` itself.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace AlgebraicGeometry.Etale

open Scheme

variable {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Etale)

instance : Etale (pullback.fst f U.hom) := by
  have := U.prop
  infer_instance

/-- Multiplication by a function `a ∈ Γ(U, 𝒪)` on the restriction of `𝔾ₐ` to the étale
`X`-scheme `X ×_S U`: under `fst^* 𝔾ₐ ≅ 𝔾ₐ` it is multiplication by `snd^* a`. -/
noncomputable def gaRestrictedMul (a : Γ(U.left, ⊤)) :
    (upperStar AddCommGrpCat.{u + 1} (pullback.fst f U.hom)).obj X.gaSheaf ⟶
      (upperStar AddCommGrpCat.{u + 1} (pullback.fst f U.hom)).obj X.gaSheaf :=
  upperStarGaSheafToGaSheaf (pullback.fst f U.hom) ≫ gaMul ((pullback.snd f U.hom).appTop a) ≫
    inv (upperStarGaSheafToGaSheaf (pullback.fst f U.hom))

/-- The Frobenius of `𝔾ₐ`, restricted to `X ×_S U`, is semilinear for `gaRestrictedMul`. -/
lemma gaRestrictedMul_comp_upperStar_map_gaFrobenius (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) (a : Γ(U.left, ⊤)) :
    gaRestrictedMul f U a ≫
        (upperStar AddCommGrpCat.{u + 1} (pullback.fst f U.hom)).map (X.gaFrobenius p hp) =
      (upperStar AddCommGrpCat.{u + 1} (pullback.fst f U.hom)).map (X.gaFrobenius p hp) ≫
        gaRestrictedMul f U (a ^ p) := by
  have hF : (upperStar AddCommGrpCat.{u + 1} (pullback.fst f U.hom)).map (X.gaFrobenius p hp) =
      upperStarGaSheafToGaSheaf (pullback.fst f U.hom) ≫
        (pullback f U.hom).gaFrobenius p ((pullback.fst f U.hom).natCast_eq_zero_of_base hp) ≫
        inv (upperStarGaSheafToGaSheaf (pullback.fst f U.hom)) := by
    rw [← upperStar_map_gaFrobenius_comp_upperStarGaSheafToGaSheaf_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  simp only [hF, gaRestrictedMul, Category.assoc, IsIso.inv_hom_id_assoc,
    reassoc_of% gaMul_comp_gaFrobenius, map_pow]

variable (q : ℕ)

/-- The raw cohomology `Hᵠ(X ×_S U, 𝔾ₐ)`, presented as raw derived `Hom`, is the cohomology of
the restriction of `𝔾ₐ` to `X ×_S U`, through the free-representable comparison
`abelianRepresentableCohomologyMap` (Stacks, Tag 03Q8). -/
noncomputable def higherDirectImageGaEquiv :
    (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U) ≃+
      Sheaf.H ((upperStar AddCommGrpCat.{u + 1} (pullback.fst f U.hom)).obj X.gaSheaf) q :=
  AddEquiv.ofBijective (abelianRepresentableCohomologyMap f X.gaSheaf q U)
    (abelianRepresentableCohomologyMap_bijective f X.gaSheaf q U)

lemma higherDirectImageGaEquiv_apply
    (x : (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U)) :
    higherDirectImageGaEquiv f U q x = abelianRepresentableCohomologyMap f X.gaSheaf q U x :=
  rfl

/-- The comparison `higherDirectImageGaEquiv` intertwines the maps induced by a map of
coefficient sheaves. -/
lemma higherDirectImageGaEquiv_abelianHigherDirectImageRawPresheafMap
    (φ : X.gaSheaf ⟶ X.gaSheaf)
    (x : (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U)) :
    higherDirectImageGaEquiv f U q ((abelianHigherDirectImageRawPresheafMap f q φ).app (op U) x) =
      Sheaf.H.map ((upperStar AddCommGrpCat.{u + 1} (pullback.fst f U.hom)).map φ) q
        (higherDirectImageGaEquiv f U q x) :=
  abelianRepresentableCohomologyMap_comp_shift_map f φ q U x

/-- **Functions on the base act on the raw cohomology of `𝔾ₐ`.** For an étale `S`-scheme `U`, a
function `a ∈ Γ(U, 𝒪)` acts on `Hᵠ(X ×_S U, 𝔾ₐ)`, presented as raw derived `Hom`, by the map
induced on cohomology by multiplication by `a` on `𝔾ₐ` over `X ×_S U`. -/
noncomputable def higherDirectImageGaSMul (a : Γ(U.left, ⊤)) :
    (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U) ⟶
      (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U) :=
  AddCommGrpCat.ofHom (((higherDirectImageGaEquiv f U q).symm.toAddMonoidHom.comp
    (Sheaf.H.map (gaRestrictedMul f U a) q)).comp (higherDirectImageGaEquiv f U q).toAddMonoidHom)

/-- Under `higherDirectImageGaEquiv`, the action `higherDirectImageGaSMul` is the map induced
on cohomology by `gaRestrictedMul`. -/
lemma higherDirectImageGaEquiv_higherDirectImageGaSMul (a : Γ(U.left, ⊤))
    (x : (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U)) :
    higherDirectImageGaEquiv f U q (higherDirectImageGaSMul f U q a x) =
      Sheaf.H.map (gaRestrictedMul f U a) q (higherDirectImageGaEquiv f U q x) :=
  AddEquiv.apply_symm_apply _ _

/-- The map induced by the Frobenius of `𝔾ₐ` on the raw cohomology presheaf is semilinear for
the action `higherDirectImageGaSMul` of functions on the base: `F (a x) = aᵖ F x`. -/
lemma higherDirectImageGaSMul_comp_frobenius (p : ℕ) [Fact p.Prime] (hp : (p : Γ(X, ⊤)) = 0)
    (a : Γ(U.left, ⊤)) :
    higherDirectImageGaSMul f U q a ≫
        (abelianHigherDirectImageRawPresheafMap f q (X.gaFrobenius p hp)).app (op U) =
      (abelianHigherDirectImageRawPresheafMap f q (X.gaFrobenius p hp)).app (op U) ≫
        higherDirectImageGaSMul f U q (a ^ p) := by
  ext x
  apply (higherDirectImageGaEquiv f U q).injective
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    higherDirectImageGaEquiv_abelianHigherDirectImageRawPresheafMap,
    higherDirectImageGaEquiv_higherDirectImageGaSMul,
    higherDirectImageGaEquiv_higherDirectImageGaSMul,
    higherDirectImageGaEquiv_abelianHigherDirectImageRawPresheafMap,
    ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply,
    gaRestrictedMul_comp_upperStar_map_gaFrobenius]

end AlgebraicGeometry.Etale
