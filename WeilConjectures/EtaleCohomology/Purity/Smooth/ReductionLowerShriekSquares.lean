/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationReductionSupports
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.RelativeMap

/-!
# The reduction of coefficients and `Rf_!` along open immersions and composites

Let `ρ : Λ →+* Λ'` be a surjective morphism of finite coefficient rings with principal kernel and
`Ψ = - ⊗ᴸ_Λ Λ'` the derived extension of scalars (`AlgebraicGeometry.Etale.derivedExtendScalars`).
For a closed immersion, `Ψ` commutes with `Ri_!`
(`AlgebraicGeometry.Etale.derivedExtendScalarsLowerShriekIso`). This file provides the
comparisons `Ψ ⋙ Rf_! ⟶ Rf_! ⋙ Ψ` used to compare reductions of `Rf_!` along a
compactification `f = p ∘ j`:

* for an open immersion `j`, the transpose under `Rj_! ⊣ Rj^!` of the commutation of `Ψ` with
  `Rj^! ≅ Lj^*` (`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackIso`);
* for a composite `f ≫ g = h`, the paste of the comparisons for `f` and `g` along the composition
  isomorphisms `Rh_! ≅ Rf_! ⋙ Rg_!`.

## Main definitions

- `AlgebraicGeometry.Etale.derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion`:
  `Rj^! ⋙ Ψ ≅ Ψ ⋙ Rj^!` for an open immersion `j`.
- `AlgebraicGeometry.Etale.derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion`:
  `Ψ ⋙ Rj_! ⟶ Rj_! ⋙ Ψ`, its transpose.
- `AlgebraicGeometry.Etale.derivedExtendScalarsLowerShriekSquareOfComp`: the paste for a
  composite.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'} {a : Λ}
  (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a}) [Finite Λ] [Finite Λ']

section OpenImmersion

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [HasCompactification j]
  [QuasiCompact j]

variable (Λ) in
/-- The exceptional inverse image along an open immersion is the derived pullback,
`Lj^* ≅ D(j^*) ≅ Rj^!`. -/
noncomputable def leftDerivedUpperStarIsoRightDerivedUpperShriek :
    L((j)^*[ModuleCat.{u + 1} Λ]) ≅ R(j)^![Λ] :=
  leftDerivedUpperStarIsoMapDerivedCategory _ j ≪≫
    (rightDerivedUpperShriekIsoOfIsOpenImmersion Λ j).symm

/-- **The derived extension of scalars commutes with `Rj^!`** for an open immersion `j`:
`Ψ_U(Rj^! K) ≅ Rj^!(Ψ_X K)`, the commutation of `Ψ` with the derived pullback
(`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackIso`) through `Rj^! ≅ Lj^*`. -/
noncomputable def derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion :
    R(j)^![Λ] ⋙ derivedExtendScalars hρ ha U ≅ derivedExtendScalars hρ ha X ⋙ R(j)^![Λ'] :=
  Functor.isoWhiskerRight (leftDerivedUpperStarIsoRightDerivedUpperShriek Λ j).symm _ ≪≫
    derivedExtendScalarsPullbackIso hρ ha j ≪≫
    Functor.isoWhiskerLeft _ (leftDerivedUpperStarIsoRightDerivedUpperShriek Λ' j)

/-- The comparison `Ψ_X(Rj_! N) ⟶ Rj_!(Ψ_U N)`, written `Ψ ⋙ Rj_! ⟶ Rj_! ⋙ Ψ`, for an open
immersion `j`: the transpose under the adjunctions `Rj_! ⊣ Rj^!` of
`derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion`. -/
noncomputable def derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion :
    TwoSquare (derivedExtendScalars hρ ha U) R(j)_![ModuleCat.{u + 1} Λ]
      R(j)_![ModuleCat.{u + 1} Λ'] (derivedExtendScalars hρ ha X) :=
  (mateEquiv (rightDerivedUpperShriekAdjunction Λ j)
    (rightDerivedUpperShriekAdjunction Λ' j)).symm
    (derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion hρ ha j).hom

/-- The transpose of `derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion` under
`Rj_! ⊣ Rj^!` is `derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion`. -/
lemma mateEquiv_derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion :
    mateEquiv (rightDerivedUpperShriekAdjunction Λ j) (rightDerivedUpperShriekAdjunction Λ' j)
        (derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j) =
      (derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion hρ ha j).hom :=
  Equiv.apply_symm_apply _ _

end OpenImmersion

section Comp

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) (h : X ⟶ S) (w : f ≫ g = h)
  [HasCompactification f] [HasCompactification g] [HasCompactification h] [QuasiCompact h]

/-- The comparison `Ψ ⋙ Rh_! ⟶ Rh_! ⋙ Ψ` for a composite `f ≫ g = h`: the vertical paste of
comparisons `d` for `f` and `e` for `g`, transported along the composition isomorphisms
`Rh_! ≅ Rf_! ⋙ Rg_!` (`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIsoOfEq`). -/
noncomputable def derivedExtendScalarsLowerShriekSquareOfComp
    (d : TwoSquare (derivedExtendScalars hρ ha X) R(f)_![ModuleCat.{u + 1} Λ]
      R(f)_![ModuleCat.{u + 1} Λ'] (derivedExtendScalars hρ ha Y))
    (e : TwoSquare (derivedExtendScalars hρ ha Y) R(g)_![ModuleCat.{u + 1} Λ]
      R(g)_![ModuleCat.{u + 1} Λ'] (derivedExtendScalars hρ ha S)) :
    TwoSquare (derivedExtendScalars hρ ha X) R(h)_![ModuleCat.{u + 1} Λ]
      R(h)_![ModuleCat.{u + 1} Λ'] (derivedExtendScalars hρ ha S) :=
  ((d.vComp e).whiskerLeft (rightDerivedLowerShriekCompIsoOfEq Λ f g h w).inv).whiskerRight
    (rightDerivedLowerShriekCompIsoOfEq Λ' f g h w).hom

end Comp

end AlgebraicGeometry.Etale
