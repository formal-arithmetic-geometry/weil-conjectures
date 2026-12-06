/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientSourcePullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Quotient.DiagonalQuotientSourcePullback
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Scalar.DiagonalScalarClosedSourceExchange
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullback
import WeilConjectures.AlgebraicGeometry.CartierComplementQuasiCompact

/-! # Ordinary source pullback data of the diagonal

For `g : Y' ⟶ Y`, the canonical supported-source map of the diagonal of `ℙ¹_Y ×_Y ℙ¹_Y` along
`baseW g` is invertible without any finiteness hypothesis on `Y` or `Y'`: the open complement of
the diagonal is quasi-compact since the diagonal is an effective Cartier divisor. Hence the
ordinary source pullback data exist.

## Main statements

* `sourcePullbackMap_isIso`: the canonical supported-source map is invertible.
* `nonempty_sourcePullback_zl`: the ordinary source pullback data with `ℤ_ℓ` coefficients exist.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

/-- The closed-immersion unit on a pulled-back pushforward is invertible when the open
complement of the pulled-back closed immersion is quasi-compact. -/
theorem upperStarLowerStar_unit_isIso_of_isPullback
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R] {X S X' S' : Scheme.{u}}
    (f : X ⟶ S) (f' : X' ⟶ S') (hX : X' ⟶ X) (hS : S' ⟶ S)
    [IsClosedImmersion f] [IsClosedImmersion f'] [QuasiCompact f'.openComplement.ι]
    (sq : IsPullback hX f' f hS) (M : Modules R X) :
    IsIso ((CondensedRing.upperStarLowerStarAdjunction R f').unit.app
      ((CondensedRing.upperStar R hS).obj ((CondensedRing.lowerStar R f).obj M))) := by
  let N := (CondensedRing.upperStar R hS).obj ((CondensedRing.lowerStar R f).obj M)
  have hz₀ := abelian_pullback_supported f f' hX hS sq ((Mod.forget _).obj M)
  have hz : IsZero ((upperStar Ab.{u + 1} f'.openComplement.ι).obj
      ((Mod.forget _).obj N)) := by
    refine hz₀.of_iso ((upperStar Ab.{u + 1} f'.openComplement.ι).mapIso ?_)
    exact ((upperStar Ab.{u + 1} hS).mapIso
      ((CondensedRing.lowerStarForgetIso R f).app M) ≪≫
      (CondensedRing.upperStarForgetIso R hS).app
        ((CondensedRing.lowerStar R f).obj M)).symm
  have hu := (abelian_closed_support_counit_and_unit f' f'.openComplement.ι
    (by simp only [Scheme.Opens.range_ι, Scheme.Hom.coe_openComplement])).2 _ hz
  have hm : IsIso ((Mod.forget _).map
      ((CondensedRing.upperStarLowerStarAdjunction R f').unit.app N)) := by
    rw [CondensedRing.forget_map_upperStarLowerStarAdjunction_unit_app' R f' N]
    infer_instance
  exact isIso_of_reflects_iso _ (Mod.forget _)

/-- The ordinary closed exchange of a pullback square of closed immersions is invertible when
the open complement of the pulled-back closed immersion is quasi-compact. -/
theorem ordinaryExchange_isIso_of_isPullback
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R] {X S X' S' : Scheme.{u}}
    (f : X ⟶ S) (f' : X' ⟶ S') (hX : X' ⟶ X) (hS : S' ⟶ S)
    [IsClosedImmersion f] [IsClosedImmersion f'] [QuasiCompact f'.openComplement.ι]
    (sq : IsPullback hX f' f hS) :
    IsIso (ordinaryExchange R f f' hX hS sq.w.symm) := by
  have hc : IsIso (CondensedRing.upperStarLowerStarAdjunction R f).counit := by
    infer_instance
  exact exchangeRight_isIso
    (A := Modules R X) (B := Modules R S) (A' := Modules R X') (B' := Modules R S')
    (L := CondensedRing.upperStar R f) (Q := CondensedRing.lowerStar R f)
    (L' := CondensedRing.upperStar R f') (Q' := CondensedRing.lowerStar R f')
    (G := CondensedRing.upperStar R hS) (G' := CondensedRing.upperStar R hX)
    (CondensedRing.upperStarLowerStarAdjunction R f)
    (CondensedRing.upperStarLowerStarAdjunction R f')
    ((CondensedRing.upperStarComp R f' hS).symm ≪≫
      CondensedRing.upperStarCongr R sq.w.symm ≪≫ CondensedRing.upperStarComp R hX f)
    hc (upperStarLowerStar_unit_isIso_of_isPullback R f f' hX hS sq)

/-- The canonical supported-source map of the diagonal along `baseW g` is invertible. -/
theorem sourcePullbackMap_isIso
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R] {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (b : BaseSquares g) (c : UnitPullEndpoint R (baseP g)) :
    IsIso (sourcePullbackMap R g b.diagonal_square c) := by
  have : QuasiCompact (diagonalImmersion Y').openComplement.ι :=
    cartierComplement_quasiCompact (diagonalImmersion Y') (diagonalImmersion_cartier Y')
  have hs := ordinaryExchange_isIso_of_isPullback R (diagonalImmersion Y)
    (diagonalImmersion Y') (baseP g) (baseW g) (diagonal_isPullback g b)
  unfold sourcePullbackMap
  infer_instance

/-- The base squares and the four endpoints determine ordinary source pullback data: the
canonical supported-source map is invertible. -/
theorem SourcePullback.nonempty_of_endpoints
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
    {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) {L : ∀ X : Scheme.{u}, Modules R X}
    {mP : (upperStar Ab.{u + 1} (baseP g)).obj (L (ProjectiveLine Y)).X ⟶
      (L (ProjectiveLine Y')).X}
    {mW : (upperStar Ab.{u + 1} (baseW g)).obj (L (diagonalSurface Y)).X ⟶
      (L (diagonalSurface Y')).X}
    (b : BaseSquares g) (e : PullbackEndpoints R g L mP mW) :
    Nonempty (SourcePullback R g L mP mW) :=
  have := sourcePullbackMap_isIso R g b e.cP
  ⟨{ geometry := b
     endpoints := e
     supported := asIso (sourcePullbackMap R g b.diagonal_square e.cP)
     supported_normalization := rfl }⟩

/-- The ordinary source pullback data with `ℤ_ℓ` coefficients along `g` exist: the canonical
unit endpoints, the positive-line endpoints and the invertible supported-source map. -/
theorem nonempty_sourcePullback_zl (l : ℕ) [Fact l.Prime] {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (geometry : BaseSquares g)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤))) :
    Nonempty (SourcePullback (Profinite.continuousMapRingObj.{u} ℤ_[l]) g (zlLine l)
      (spIntegralComparison (baseP g) l (bottomField l))
      (spIntegralComparison (baseW g) l (bottomField l))) := by
  have hP : IsUnit (l : Γ(ProjectiveLine Y, ⊤)) := by
    simpa only [map_natCast] using hY.map (ProjectiveLine Y ↘ Y).appTop.hom
  have hP' : IsUnit (l : Γ(ProjectiveLine Y', ⊤)) := by
    simpa only [map_natCast] using hY'.map (ProjectiveLine Y' ↘ Y').appTop.hom
  have hW : IsUnit (l : Γ(diagonalSurface Y, ⊤)) := by
    simpa only [map_natCast] using hP.map
      (pullback.fst (ProjectiveLine Y ↘ Y) (ProjectiveLine Y ↘ Y)).appTop.hom
  have hW' : IsUnit (l : Γ(diagonalSurface Y', ⊤)) := by
    simpa only [map_natCast] using hP'.map
      (pullback.fst (ProjectiveLine Y' ↘ Y') (ProjectiveLine Y' ↘ Y')).appTop.hom
  have hmap {X S : Scheme.{u}} (f : X ⟶ S) :
      diagonalRealizationLinePullMap l f = spIntegralComparison f l (bottomField l) :=
    ((upperStarLowerStarAdjunction Ab.{u + 1} f).homEquiv _ _).symm_apply_apply _
  obtain ⟨lineP⟩ := realization_line_endpoint l (baseP g) hP' hP
  obtain ⟨lineW⟩ := realization_line_endpoint l (baseW g) hW' hW
  rw [hmap] at lineP lineW
  exact SourcePullback.nonempty_of_endpoints _ g geometry
    ⟨unitPullEndpoint _ g, unitPullEndpoint _ (baseP g), lineP, lineW⟩

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
