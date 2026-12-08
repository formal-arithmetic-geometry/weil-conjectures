/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalizationTriangle
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.RelativeFrobenius
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalTerm
public import WeilConjectures.SixFunctors.Etale.Derived.ClopenTransfer
public import WeilConjectures.EtaleCohomology.Purity.Smooth.IdentitySquareBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionExchange
import all WeilConjectures.AlgebraicGeometry.Affine.Trace.AffineTraceLineOpenCounitBaseChange

/-!
# The open counit and pushforwards of Frobenius correspondences

Let `j : U ⟶ X` be a quasi-compact open immersion of separated schemes of finite type over a
field, compatible with finite universal homeomorphisms `Φ_U`, `Φ_X`. For a correspondence
`ψ : LΦ_X^* K ⟶ K` with finite coefficients, the counit `Rj_! Lj^* K ⟶ K`
(`AlgebraicGeometry.Etale.lowerShriekOpenCounit`) intertwines the pushforward
`ψ'_U = Rj_! ψ_{|U} ∘ θ_{j,1}` (`AlgebraicGeometry.Etale.lowerShriekFrobeniusCorrespondence`)
of the restriction of `ψ` to `U` with `ψ`.

## Main statements

- `AlgebraicGeometry.Etale.lowerShriekOpenCounit_comp_eq`
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

section OpenImmersion

variable {U U' X X' : Scheme.{u}}

/-- The component of `Rj_! ≅ D(j_!)` for a quasi-compact open immersion `j`: the comparison of
`Rj_!` with the lower shriek of the compactification `U ⟶[j] X ⟶[𝟙] X`, followed by the
identification `R(𝟙)_* ≅ 𝟭`. -/
lemma rightDerivedLowerShriekIsoOfIsOpenImmersion_hom_app (j : U ⟶ X) [IsOpenImmersion j]
    [QuasiCompact j] [HasCompactification j]
    (M : _root_.DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).hom.app M =
      (rightDerivedLowerShriekIso Λ (Compactification.ofIsOpenImmersion j)).inv.app M ≫
        (rightDerivedLowerStarIdNatIso Λ X).hom.app
          (D((j)_!open[ModuleCat.{u + 1} Λ]).obj M) := by
  rw [rightDerivedLowerStarIdNatIso_eq]
  simp [rightDerivedLowerShriekIsoOfIsOpenImmersion]

/-- **Compact-support base change along open immersions is the base change of the extension by
zero**: for a cartesian square `g' ≫ j = j' ≫ g` of quasi-compact open immersions `j`, `j'`, the
identifications `Rj_! ≅ D(j_!)` and `Rj'_! ≅ D(j'_!)` carry `Ex_! : Lg^* Rj_! ⟶ Rj'_! Lg'^*` to
the inverse of the base change isomorphism `Lg'^* ⋙ D(j'_!) ≅ D(j_!) ⋙ Lg^*`. -/
theorem rightDerivedLowerShriekBaseChangeMap_app_comp_isoOfIsOpenImmersion {g' : U' ⟶ U}
    {j' : U' ⟶ X'} {j : U ⟶ X} {g : X' ⟶ X} [IsOpenImmersion j] [QuasiCompact j]
    [HasCompactification j] [IsOpenImmersion j'] [QuasiCompact j'] [HasCompactification j']
    (sq : IsPullback g' j' j g)
    (M : _root_.DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekBaseChangeMap Λ sq).app M ≫
        (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j').hom.app
          (L((g')^*[ModuleCat.{u + 1} Λ]).obj M) =
      L((g)^*[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).hom.app M) ≫
        (derivedOpenImmersionLowerShriekBaseChangeIso (ModuleCat.{u + 1} Λ) sq).inv.app M := by
  letI := line_has_properExchange Λ
  let F := lineFormalism Λ
  let c := Compactification.ofIsOpenImmersion j
  let c' := Compactification.ofIsOpenImmersion j'
  have hp : IsPullback g c'.g c.g g := IsPullback.of_vert_isIso ⟨by simp [c, c']⟩
  -- the canonical exchange map of the formalism is `Ex_!`
  have hE : F.lowerShriekBaseChange sq = rightDerivedLowerShriekBaseChangeMap Λ sq := by
    sorry
  -- independence of the compactifications
  have hI : F.lowerShriekBaseChange sq =
      ((F.shriekBaseChange c c' g sq hp).whiskerTop
        (F.shriekIso (HasCompactification.compactification j) c).hom).whiskerBottom
        (F.shriekIso c' (HasCompactification.compactification j')).hom := by
    rw [F.lowerShriekBaseChange_eq sq c]
    simp only [TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
      shriekBaseChange_arbitrary F sq c c' g sq hp]
    rw [← F.shriekIso_trans (c.ofIsPullback sq) c' (HasCompactification.compactification j')]
    ext K
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Category.assoc]
  have h := congr_app (hE.symm.trans hI) M
  sorry

end OpenImmersion

variable {Ω : Type u} [Field Ω] {U X : Over (Spec (.of Ω))}
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (ΦU : U ⟶ U) (ΦX : X ⟶ X) [IsFinite ΦU.left] [IsUniversalHomeomorphism ΦU.left]
  [IsFinite ΦX.left] [IsUniversalHomeomorphism ΦX.left]

attribute [local instance] HasCompactification.of_over

/-- **The open counit intertwines a correspondence with the pushforward of its restriction**: for
a quasi-compact open immersion `j : U ⟶ X` with `Φ_U ≫ j = j ≫ Φ_X` and a correspondence
`ψ : LΦ_X^* K ⟶ K`, the counit `Rj_! Lj^* K ⟶ K` is compatible with the pushforward
`ψ'_U = Rj_! ψ_{|U} ∘ θ_{j,1}` of the restriction `ψ_{|U}` of `ψ` and with `ψ`. -/
theorem lowerShriekOpenCounit_comp_eq {j : U ⟶ X} (hj : ΦU ≫ j = j ≫ ΦX)
    [IsOpenImmersion j.left] [QuasiCompact j.left]
    {K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).map (lowerShriekOpenCounit Λ j.left K) ≫ ψ =
      lowerShriekFrobeniusCorrespondence Λ ΦU ΦX hj
          (upperStarRestrict _ (congrArg CommaMorphism.left hj).symm ψ) ≫
        lowerShriekOpenCounit Λ j.left K := by
  sorry

end AlgebraicGeometry.Etale
