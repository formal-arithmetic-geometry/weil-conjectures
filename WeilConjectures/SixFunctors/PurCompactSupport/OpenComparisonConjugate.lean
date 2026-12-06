/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.PurCompactSupport.IntegralCompactSupportCoefficientComparison
import WeilConjectures.CategoryTheory.Exact.ExactLocalizationInverseMate

/-! # Derived extension of scalars commutes with pullback

For a coefficient change `a : R → S` and a morphism of schemes `g`, the base change map
`g^* ⋙ Ext ⟶ Ext ⋙ g^*` of derived extension of scalars, i.e. the mate of the inverse of the
restriction/pullback square `proEtaleRingRestrictionDerivedPullback` under the scalar
adjunctions, is invertible (`isIso_mateEquiv_symm_restrictionDerivedPullback_inv`). For an open
immersion `j`, the open coefficient comparison is the conjugate of the restriction/pullback
square under the composite adjunctions `Ext ⋙ j_! ⊣ j^* ⋙ Res` and `j_! ⋙ Ext ⊣ Res ⋙ j^*`
(`openComparison_eq_conjugateEquiv_symm`).

## Implementation details

The mate of the inverse restriction/pullback square under the pullback/direct image
adjunctions is the restriction/direct image square (`proEtaleRingSheafChangeAdjunction`).
The base change map is a square of left adjoints, so its iterated mate is its conjugate,
which is therefore invertible.

## References

* [Stacks, Tag 0GL1], [Stacks, Tag 07A7]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.PurCompactSupport

variable {R S : Coefficients.{u}} (a : Change R S) {U V : Scheme.{u}}

/-- The mate of the inverse restriction/pullback square under the derived pullback/direct
image adjunctions is the restriction/direct image square. -/
theorem mateEquiv_restrictionDerivedPullback_inv (g : U ⟶ V) :
    mateEquiv (proEtaleRingDerivedAdjunction g (S.ring V) (S.ring U) (S.pull g))
      (proEtaleRingDerivedAdjunction g (R.ring V) (R.ring U) (R.pull g))
      (TwoSquare.mk _ _ _ _ (proEtaleRingRestrictionDerivedPullback g
        (R.ring V) (S.ring V) (R.ring U) (S.ring U)
        (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)).inv) =
    TwoSquare.mk _ _ _ _ (proEtaleRingRestrictionDerivedDirectImage g
      (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)).hom := by
  ext N
  have h := (proEtaleRingSheafChangeAdjunction g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
    (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)).2.2 _ N
    ((proEtaleRingDerivedAdjunction g (S.ring V) (S.ring U) (S.pull g)).counit.app N)
  have e : (proEtaleRingDerivedAdjunction g (S.ring V) (S.ring U) (S.pull g)).homEquiv _ N
      ((proEtaleRingDerivedAdjunction g (S.ring V) (S.ring U) (S.pull g)).counit.app N) = 𝟙 _ := by
    simp [Adjunction.homEquiv_unit]
  rw [e, CategoryTheory.Functor.map_id, Category.id_comp, Adjunction.homEquiv_unit] at h
  simpa [mateEquiv_apply] using h

/-- Derived extension of scalars commutes with derived pullback: the mate of the inverse
restriction/pullback square under the scalar adjunctions is invertible. -/
theorem isIso_mateEquiv_symm_restrictionDerivedPullback_inv (g : U ⟶ V) :
    IsIso ((mateEquiv (pbcDerivedScalarAdjunction (a.map V))
      (pbcDerivedScalarAdjunction (a.map U))).symm
      (TwoSquare.mk _ _ _ _ (proEtaleRingRestrictionDerivedPullback g
        (R.ring V) (S.ring V) (R.ring U) (S.ring U)
        (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)).inv)) := by
  have h := iterated_mateEquiv_conjugateEquiv (pbcDerivedScalarAdjunction (a.map V))
    (pbcDerivedScalarAdjunction (a.map U))
    (proEtaleRingDerivedAdjunction g (R.ring V) (R.ring U) (R.pull g))
    (proEtaleRingDerivedAdjunction g (S.ring V) (S.ring U) (S.pull g))
    ((mateEquiv (pbcDerivedScalarAdjunction (a.map V))
      (pbcDerivedScalarAdjunction (a.map U))).symm
      (TwoSquare.mk _ _ _ _ (proEtaleRingRestrictionDerivedPullback g
        (R.ring V) (S.ring V) (R.ring U) (S.ring U)
        (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)).inv))
  rw [Equiv.apply_symm_apply] at h
  have h' := h.symm.trans (mateEquiv_restrictionDerivedPullback_inv a g)
  have hI : IsIso (TwoSquare.mk _ _ _ _ (proEtaleRingRestrictionDerivedDirectImage g
      (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)).hom) := inferInstance
  rw [← h'] at hI
  exact conjugateEquiv_of_iso ((pbcDerivedScalarAdjunction (a.map V)).comp
    (proEtaleRingDerivedAdjunction g (S.ring V) (S.ring U) (S.pull g)))
    ((proEtaleRingDerivedAdjunction g (R.ring V) (R.ring U) (R.pull g)).comp
      (pbcDerivedScalarAdjunction (a.map U))) _

/-- For an open immersion, the open coefficient comparison is the conjugate of the
restriction/pullback square under the composite adjunctions. -/
theorem openComparison_eq_conjugateEquiv_symm (j : U ⟶ V) [IsOpenImmersion j] :
    openComparison a j = (conjugateEquiv
      ((pbcDerivedScalarAdjunction (a.map U)).comp (openDerivedAdjunction S j))
      ((openDerivedAdjunction R j).comp (pbcDerivedScalarAdjunction (a.map V)))).symm
      (proEtaleRingRestrictionDerivedPullback j (R.ring V) (S.ring V) (R.ring U) (S.ring U)
        (a.map V) (a.map U) (R.pull j) (S.pull j) (a.square j)).hom := by
  have := proEtaleRingRestrictionPullbackInv_isIso
    j (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull j) (S.pull j) (a.square j)
  let d := asIso (proEtaleRingRestrictionPullbackInv
    j (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull j) (S.pull j) (a.square j))
  have : IsIso ((mateEquiv (openAdjunction S j) (openAdjunction R j)).symm
      (TwoSquare.mk _ _ _ _ d.symm.hom)) := by
    change IsIso (openRestrictionMap a j)
    infer_instance
  have hm := (exact_localization_inverse_mate (openAdjunction S j) (openAdjunction R j)
    d.symm).2.1
  change ((mateEquiv (openDerivedAdjunction S j) (openDerivedAdjunction R j)).symm
    (TwoSquare.mk _ _ _ _ (proEtaleRingRestrictionDerivedPullback
      j (R.ring V) (S.ring V) (R.ring U) (S.ring U)
        (a.map V) (a.map U) (R.pull j) (S.pull j) (a.square j)).hom)) =
    (openRestriction a j).hom at hm
  have hm' : ((mateEquiv (openDerivedAdjunction S j) (openDerivedAdjunction R j)).symm
      (TwoSquare.mk _ _ _ _ (proEtaleRingRestrictionDerivedPullback
        j (R.ring V) (S.ring V) (R.ring U) (S.ring U)
          (a.map V) (a.map U) (R.pull j) (S.pull j) (a.square j)).hom)) =
      TwoSquare.mk _ _ _ _ (openRestriction a j).hom := by
    ext M
    exact congr_app hm M
  have h := iterated_mateEquiv_conjugateEquiv_symm
    (pbcDerivedScalarAdjunction (a.map U)) (pbcDerivedScalarAdjunction (a.map V))
    (openDerivedAdjunction R j) (openDerivedAdjunction S j)
    (TwoSquare.mk _ _ _ _ (proEtaleRingRestrictionDerivedPullback
      j (R.ring V) (S.ring V) (R.ring U) (S.ring U)
        (a.map V) (a.map U) (R.pull j) (S.pull j) (a.square j)).hom)
  calc openComparison a j = (mateEquiv (pbcDerivedScalarAdjunction (a.map U))
        (pbcDerivedScalarAdjunction (a.map V))).symm
        (TwoSquare.mk _ _ _ _ (openRestriction a j).hom) := rfl
    _ = (mateEquiv (pbcDerivedScalarAdjunction (a.map U))
        (pbcDerivedScalarAdjunction (a.map V))).symm
        ((mateEquiv (openDerivedAdjunction S j) (openDerivedAdjunction R j)).symm
          (TwoSquare.mk _ _ _ _ (proEtaleRingRestrictionDerivedPullback
            j (R.ring V) (S.ring V) (R.ring U) (S.ring U)
              (a.map V) (a.map U) (R.pull j) (S.pull j) (a.square j)).hom)) :=
          congrArg _ hm'.symm
    _ = _ := h

end WeilConjectures.PurCompactSupport
