/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.ArtinSchreier
public import WeilConjectures.AlgebraicGeometry.Sites.GaGmLowerStar

/-!
# Frobenius and multiplication by functions on `𝔾ₐ`

On the small étale site of a scheme `X` with `p = 0` in `Γ(X, 𝒪)`, the Frobenius `x ↦ xᵖ` of
`𝔾ₐ` is semilinear with respect to multiplication by global functions of `X`:
`F (a x) = aᵖ F x`. Both maps are compatible with the comparison `g^* 𝔾ₐ ⟶ 𝔾ₐ` along a morphism
`g : X ⟶ Y`.

## Main definitions

- `AlgebraicGeometry.Scheme.gaFrobenius`: the Frobenius `x ↦ xᵖ` of `𝔾ₐ`.
- `AlgebraicGeometry.Scheme.gaMul`: multiplication by a global function on `𝔾ₐ`.

## Main statements

- `AlgebraicGeometry.Scheme.gaMul_comp_gaFrobenius`: `F ∘ a = aᵖ ∘ F`.
- `AlgebraicGeometry.Scheme.upperStar_map_gaFrobenius_comp_upperStarGaSheafToGaSheaf`: the
  comparison `g^* 𝔾ₐ ⟶ 𝔾ₐ` intertwines the Frobenius maps.
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

/-- The **Frobenius** `x ↦ xᵖ` of `𝔾ₐ` on the small étale site of a scheme `X` with `p = 0` in
`Γ(X, 𝒪)`. -/
noncomputable def gaFrobenius (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hp : (p : Γ(X, ⊤)) = 0) :
    X.gaSheaf ⟶ X.gaSheaf :=
  ⟨{ app U := AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
        ((powAddHomOfNatCastEqZero p (natCast_eq_zero_of_etale X p hp U.unop)).comp
          AddEquiv.ulift.toAddMonoidHom))
     naturality U V g := by
       ext x
       apply ULift.ext
       change (g.unop.left.appTop (ULift.down (α := Γ(U.unop.left, ⊤)) x)) ^ p =
         g.unop.left.appTop ((ULift.down (α := Γ(U.unop.left, ⊤)) x) ^ p)
       rw [map_pow] }⟩

section Frobenius

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hp : (p : Γ(X, ⊤)) = 0)

lemma gaFrobenius_app_apply (U : X.Etaleᵒᵖ) (x : X.gaSheaf.obj.obj U) :
    ULift.down (α := Γ(U.unop.left, ⊤)) ((X.gaFrobenius p hp).hom.app U x) =
      (ULift.down (α := Γ(U.unop.left, ⊤)) x) ^ p :=
  rfl

/-- The Artin--Schreier map `℘` is `F - 1` for the Frobenius `F` of `𝔾ₐ`. -/
lemma gaArtinSchreier_eq_gaFrobenius_sub_id :
    X.gaArtinSchreier p hp = X.gaFrobenius p hp - 𝟙 X.gaSheaf := by
  ext U x
  apply ULift.ext
  rfl

end Frobenius

/-- If a natural number vanishes in the global functions of the target of a morphism of schemes,
it vanishes in the global functions of its source. -/
lemma Hom.natCast_eq_zero_of_base {X S : Scheme.{u}} (f : X ⟶ S) {p : ℕ}
    (hp : (p : Γ(S, ⊤)) = 0) : (p : Γ(X, ⊤)) = 0 := by
  rw [← map_natCast f.appTop.hom, hp, map_zero]

/-- The pullback `u^* a ∈ Γ(U, 𝒪)` of a global function `a` of `X` to an étale `X`-scheme
`u : U ⟶ X`. -/
noncomputable abbrev etaleFunction {X : Scheme.{u}} (U : X.Etale) (a : Γ(X, ⊤)) : Γ(U.left, ⊤) :=
  U.hom.appTop a

/-- Multiplication by a global function `a` of `X` on `𝔾ₐ`: on an étale `X`-scheme `u : U ⟶ X`
it is multiplication by `u^* a`. -/
noncomputable def gaMul {X : Scheme.{u}} (a : Γ(X, ⊤)) : X.gaSheaf ⟶ X.gaSheaf :=
  ⟨{ app U := AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
        ((AddMonoidHom.mulLeft (etaleFunction U.unop a)).comp AddEquiv.ulift.toAddMonoidHom))
     naturality U V g := by
       ext x
       apply ULift.ext
       change etaleFunction V.unop a * g.unop.left.appTop (ULift.down (α := Γ(U.unop.left, ⊤)) x) =
         g.unop.left.appTop (etaleFunction U.unop a * ULift.down (α := Γ(U.unop.left, ⊤)) x)
       have hw : g.unop.left ≫ U.unop.hom = V.unop.hom := by simp
       rw [map_mul, etaleFunction, etaleFunction, ← hw, Scheme.Hom.comp_appTop]
       rfl }⟩

lemma gaMul_app_apply {X : Scheme.{u}} (a : Γ(X, ⊤)) (U : X.Etaleᵒᵖ) (x : X.gaSheaf.obj.obj U) :
    ULift.down (α := Γ(U.unop.left, ⊤)) ((gaMul a).hom.app U x) =
      etaleFunction U.unop a * ULift.down (α := Γ(U.unop.left, ⊤)) x :=
  rfl

/-- The Frobenius of `𝔾ₐ` is semilinear for multiplication by global functions:
`F (a x) = aᵖ F x`. -/
lemma gaMul_comp_gaFrobenius {X : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hp : (p : Γ(X, ⊤)) = 0)
    (a : Γ(X, ⊤)) : gaMul a ≫ X.gaFrobenius p hp = X.gaFrobenius p hp ≫ gaMul (a ^ p) := by
  ext U x
  apply ULift.ext
  change (etaleFunction U.unop a * ULift.down (α := Γ(U.unop.left, ⊤)) x) ^ p =
    etaleFunction U.unop (a ^ p) * (ULift.down (α := Γ(U.unop.left, ⊤)) x) ^ p
  rw [mul_pow, etaleFunction, etaleFunction, map_pow]

variable {X Y : Scheme.{u}}

/-- The map `𝔾ₐ ⟶ g_* 𝔾ₐ` intertwines the Frobenius maps. -/
lemma gaFrobenius_comp_gaSheafToLowerStarGaSheaf (g : X ⟶ Y) (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(Y, ⊤)) = 0) :
    Y.gaFrobenius p hp ≫ gaSheafToLowerStarGaSheaf g =
      gaSheafToLowerStarGaSheaf g ≫
        (Etale.lowerStar AddCommGrpCat.{u + 1} g).map
          (X.gaFrobenius p (g.natCast_eq_zero_of_base hp)) := by
  ext V x
  apply ULift.ext
  change (Limits.pullback.fst V.unop.hom g).appTop
      ((ULift.down (α := Γ(V.unop.left, ⊤)) x) ^ p) =
    ((Limits.pullback.fst V.unop.hom g).appTop (ULift.down (α := Γ(V.unop.left, ⊤)) x)) ^ p
  rw [map_pow]

instance (g : X ⟶ Y) [Etale g] : IsIso (upperStarGaSheafToGaSheaf g) :=
  isIso_upperStarGaSheafToGaSheaf g

/-- The comparison `g^* 𝔾ₐ ⟶ 𝔾ₐ` intertwines the Frobenius maps. -/
@[reassoc]
lemma upperStar_map_gaFrobenius_comp_upperStarGaSheafToGaSheaf (g : X ⟶ Y) (p : ℕ)
    [Fact p.Prime] (hp : (p : Γ(Y, ⊤)) = 0) :
    (Etale.upperStar AddCommGrpCat.{u + 1} g).map (Y.gaFrobenius p hp) ≫
        upperStarGaSheafToGaSheaf g =
      upperStarGaSheafToGaSheaf g ≫ X.gaFrobenius p (g.natCast_eq_zero_of_base hp) := by
  apply ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    upperStarGaSheafToGaSheaf, Equiv.apply_symm_apply,
    gaFrobenius_comp_gaSheafToLowerStarGaSheaf]

end AlgebraicGeometry.Scheme
