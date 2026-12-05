/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs
public import WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStarCoherence
public import WeilConjectures.AlgebraicGeometry.DerivedCategories
public import WeilConjectures.AlgebraicGeometry.EtaleTensorSectionsSheaf
public import WeilConjectures.AlgebraicGeometry.Sites.ArtinSchreier
public import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.Basic

/-!
# Étale higher direct images of `𝔾ₐ` and coherent higher direct images of `𝒪`

For a quasi-compact quasi-separated morphism `f : X ⟶ S`, the étale higher direct image
`Rᵠf_* 𝔾ₐ` is the étale sheaf associated to the quasi-coherent `𝒪_S`-module `Rᵠf_* 𝒪_X`, and on
a base where the prime `p` vanishes, the map induced by the Frobenius `x ↦ xᵖ` of `𝔾ₐ`
corresponds to a Frobenius-linear endomorphism of this étale sheaf
(`AlgebraicGeometry.Etale.exists_higherDirectImage_gaSheaf_iso_etaleTensorSectionsSheaf`).

## Main definitions

- `AlgebraicGeometry.Scheme.gaFrobenius`: the Frobenius `x ↦ xᵖ` of `𝔾ₐ`.

## References

* Stacks Project, Tags 03DW and 071N
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

namespace Scheme

/-- The Frobenius `x ↦ xᵖ`, additive in a commutative ring in which the prime `p` vanishes. -/
noncomputable def _root_.powAddHomOfNatCastEqZero {R : Type*} [CommRing R] (p : ℕ)
    [hp : Fact p.Prime] (h : (p : R) = 0) : R →+ R where
  toFun x := x ^ p
  map_zero' := zero_pow hp.out.ne_zero
  map_add' := add_pow_prime_of_natCast_eq_zero p h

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

/-- If a natural number vanishes in the global functions of the target of a morphism of schemes,
it vanishes in the global functions of its source. -/
lemma Hom.natCast_eq_zero_of_base {X S : Scheme.{u}} (f : X ⟶ S) {p : ℕ}
    (hp : (p : Γ(S, ⊤)) = 0) : (p : Γ(X, ⊤)) = 0 := by
  rw [← map_natCast f.appTop.hom, hp, map_zero]

end Scheme

namespace Etale

open Scheme

/-- **Étale higher direct images of `𝔾ₐ` are the étale sheaves of the coherent higher direct
images of `𝒪`.** For a quasi-compact quasi-separated morphism `f : X ⟶ S` and `q : ℕ`, the
degree-`q` étale higher direct image of `𝔾ₐ` is the universe lift of the étale sheaf of the
quasi-coherent `𝒪_S`-module `Rᵠf_* 𝒪_X`. If the prime `p` vanishes on `S`, the map induced by
the Frobenius of `𝔾ₐ` corresponds under this isomorphism to a Frobenius-linear endomorphism `F`
of the étale sheaf of `Rᵠf_* 𝒪_X` (`F (a e) = aᵖ F e`). -/
theorem exists_higherDirectImage_gaSheaf_iso_etaleTensorSectionsSheaf {X S : Scheme.{u}}
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [HasInjectiveResolutions X.Modules]
    (q : ℕ) [((Modules.higherDirectImage f q).obj
      (SheafOfModules.unit X.ringCatSheaf)).IsQuasicoherent]
    (p : ℕ) [Fact p.Prime] (hpS : (p : Γ(S, ⊤)) = 0) :
    ∃ (F : Modules.etaleTensorSectionsSheaf
          ((Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf)) ⟶
        Modules.etaleTensorSectionsSheaf
          ((Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf))),
      (∀ (U : S.Etale) (a : Γ(U.left, ⊤))
        (e : Γ((Modules.tensorPullback U.hom).obj
          ((Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf)), ⊤)),
        F.hom.app (op U)
            ((((Modules.tensorPullback U.hom).obj ((Modules.higherDirectImage f q).obj
              (SheafOfModules.unit X.ringCatSheaf))).smul a).asHom.hom e) =
          (((Modules.tensorPullback U.hom).obj ((Modules.higherDirectImage f q).obj
              (SheafOfModules.unit X.ringCatSheaf))).smul (a ^ p)).asHom.hom
            (F.hom.app (op U) e)) ∧
      ∃ e : (DerivedCategory.homologyFunctor _ q).obj
            ((lowerStar AddCommGrpCat.{u + 1} f).rightDerivedFunctor.obj
              ((DerivedCategory.singleFunctor _ 0).obj X.gaSheaf)) ≅
          (sheafCompose S.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
            (Modules.etaleTensorSectionsSheaf
              ((Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf))),
        (DerivedCategory.homologyFunctor _ q).map
            ((lowerStar AddCommGrpCat.{u + 1} f).rightDerivedFunctor.map
              ((DerivedCategory.singleFunctor _ 0).map
                (X.gaFrobenius p (f.natCast_eq_zero_of_base hpS)))) ≫ e.hom =
          e.hom ≫ (sheafCompose S.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).map
            F := by
  sorry

end Etale

end AlgebraicGeometry
