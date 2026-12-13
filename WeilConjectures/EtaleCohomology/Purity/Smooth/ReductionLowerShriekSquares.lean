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
comparisons `Rf_! ⋙ Ψ ⟶ Ψ ⋙ Rf_!` used to compare reductions of `Rf_!` along a
compactification `f = p ∘ j`:

* for an open immersion `j`, the inverse of the transpose under `Rj_! ⊣ Rj^!` of the commutation
  of `Ψ` with `Rj^! ≅ Lj^*` (`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackIso`); the
  transpose is invertible, as `Ψ` commutes with extension by zero;
* for a composite `f ≫ g = h`, the paste of the comparisons for `f` and `g` along the composition
  isomorphisms `Rh_! ≅ Rf_! ⋙ Rg_!`.

## Main definitions

- `AlgebraicGeometry.Etale.derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion`:
  `Rj^! ⋙ Ψ ≅ Ψ ⋙ Rj^!` for an open immersion `j`.
- `AlgebraicGeometry.Etale.derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion`:
  `Ψ ⋙ Rj_! ⟶ Rj_! ⋙ Ψ`, its transpose.
- `AlgebraicGeometry.Etale.derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion`:
  `Rj_! ⋙ Ψ ≅ Ψ ⋙ Rj_!`, its inverse.
- `AlgebraicGeometry.Etale.derivedExtendScalarsLowerShriekMapOfComp`: the paste for a
  composite.
-/

@[expose] public section

universe u

open CategoryTheory Limits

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

/-- The comparison `Ψ ⋙ Rj_! ⟶ Rj_! ⋙ Ψ` of an open immersion `j` is an isomorphism: the
derived extension of scalars commutes with extension by zero. This is checked after `j^*`, where
it is identified, through the invertible units of the adjunctions `Rj_! ⊣ Rj^!`, with
`derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion`, and after the pullback to the closed
complement of `j`, where its source and target vanish. -/
instance isIso_derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion :
    IsIso (derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j) := by
  have hu (Γ : Type (u + 1)) [CommRing Γ] [Finite Γ] :
      IsIso (rightDerivedUpperShriekAdjunction Γ j).unit := by
    have ff := (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Γ)
      j).fullyFaithfulLOfIsIsoUnit.ofIso (rightDerivedLowerShriekIsoOfIsOpenImmersion Γ j).symm
    have := ff.full
    have := ff.faithful
    infer_instance
  have (N : _root_.DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
      IsIso ((derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j).app N) := by
    have hd : Disjoint (Set.range j.closedComplement.base) (Set.range j.base) := by
      rw [j.range_closedComplement]
      exact disjoint_compl_left
    refine (jointlyReflectIsomorphisms_mapDerivedCategoryUpperStar' (ModuleCat.{u + 1} Λ') j
      j.closedComplement j.range_closedComplement).isIso_of_pairFunctor _ ?_ ?_
    · -- after `j^*`, the comparison is the transpose `Rj^! ⋙ Ψ ≅ Ψ ⋙ Rj^!`
      rw [← NatIso.isIso_map_iff (rightDerivedUpperShriekIsoOfIsOpenImmersion Λ' j)]
      have := hu Λ
      have := hu Λ'
      have h := unit_mateEquiv (rightDerivedUpperShriekAdjunction Λ j)
        (rightDerivedUpperShriekAdjunction Λ' j)
        (derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j) N
      rw [mateEquiv_derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion] at h
      dsimp only [Functor.id_obj, Functor.comp_obj] at h
      have hc : IsIso ((derivedExtendScalars hρ ha U).map
          ((rightDerivedUpperShriekAdjunction Λ j).unit.app N) ≫
          (derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion hρ ha j).hom.app
            ((R(j)_![ModuleCat.{u + 1} Λ]).obj N)) :=
        inferInstance
      rw [h] at hc
      exact IsIso.of_isIso_comp_left ((rightDerivedUpperShriekAdjunction Λ' j).unit.app _) _
    · -- after the pullback to the closed complement, both sides vanish
      have h₁ : IsZero (D((j.closedComplement)^*[ModuleCat.{u + 1} Λ']).obj
          ((R(j)_![ModuleCat.{u + 1} Λ']).obj ((derivedExtendScalars hρ ha U).obj N))) :=
        (isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _ j
          j.closedComplement hd _).of_iso (D((j.closedComplement)^*[ModuleCat.{u + 1} Λ']).mapIso
            ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ' j).app _))
      have h₂ : IsZero (D((j.closedComplement)^*[ModuleCat.{u + 1} Λ']).obj
          ((derivedExtendScalars hρ ha X).obj ((R(j)_![ModuleCat.{u + 1} Λ]).obj N))) := by
        have (S : Scheme.{u}) : (derivedExtendScalars hρ ha S).PreservesZeroMorphisms :=
          have := (derivedExtendScalarsAdjunction hρ ha S).isLeftAdjoint
          inferInstance
        have h₃ : IsZero (D((j.closedComplement)^*[ModuleCat.{u + 1} Λ]).obj
            ((R(j)_![ModuleCat.{u + 1} Λ]).obj N)) :=
          (isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _ j
            j.closedComplement hd N).of_iso (D((j.closedComplement)^*[ModuleCat.{u + 1} Λ]).mapIso
              ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).app N))
        exact (Functor.map_isZero (derivedExtendScalars hρ ha _) h₃).of_iso
          (((leftDerivedUpperStarIsoMapDerivedCategory _ _).app _).symm ≪≫
            ((derivedExtendScalarsPullbackIso hρ ha j.closedComplement).app _).symm ≪≫
            (derivedExtendScalars hρ ha _).mapIso
              ((leftDerivedUpperStarIsoMapDerivedCategory _ _).app _))
      exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
  exact NatIso.isIso_of_isIso_app _


/-- **The derived extension of scalars commutes with `Rj_!`** for an open immersion `j`:
`Ψ_X(Rj_! N) ≅ Rj_!(Ψ_U N)`, the inverse of
`derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion`. -/
noncomputable def derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion :
    R(j)_![ModuleCat.{u + 1} Λ] ⋙ derivedExtendScalars hρ ha X ≅
      derivedExtendScalars hρ ha U ⋙ R(j)_![ModuleCat.{u + 1} Λ'] :=
  (asIso (derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j)).symm

@[reassoc (attr := simp)]
lemma derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion_hom_app_comp
    (N : _root_.DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion hρ ha j).hom.app N ≫
        (derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j).app N = 𝟙 _ :=
  (derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion hρ ha j).hom_inv_id_app N

end OpenImmersion

section Comp

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) (h : X ⟶ S) (w : f ≫ g = h)
  [HasCompactification f] [HasCompactification g] [HasCompactification h] [QuasiCompact h]

/-- The comparison `Rh_! ⋙ Ψ ⟶ Ψ ⋙ Rh_!` for a composite `f ≫ g = h`: the horizontal paste of
comparisons `θ` for `f` and `ε` for `g`, transported along the composition isomorphisms
`Rh_! ≅ Rf_! ⋙ Rg_!` (`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIsoOfEq`). -/
noncomputable def derivedExtendScalarsLowerShriekMapOfComp
    (θ : TwoSquare R(f)_![ModuleCat.{u + 1} Λ] (derivedExtendScalars hρ ha X)
      (derivedExtendScalars hρ ha Y) R(f)_![ModuleCat.{u + 1} Λ'])
    (ε : TwoSquare R(g)_![ModuleCat.{u + 1} Λ] (derivedExtendScalars hρ ha Y)
      (derivedExtendScalars hρ ha S) R(g)_![ModuleCat.{u + 1} Λ']) :
    TwoSquare R(h)_![ModuleCat.{u + 1} Λ] (derivedExtendScalars hρ ha X)
      (derivedExtendScalars hρ ha S) R(h)_![ModuleCat.{u + 1} Λ'] :=
  ((θ.hComp ε).whiskerTop (rightDerivedLowerShriekCompIsoOfEq Λ f g h w).hom).whiskerBottom
    (rightDerivedLowerShriekCompIsoOfEq Λ' f g h w).inv

end Comp

end AlgebraicGeometry.Etale
