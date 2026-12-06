/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackSteps
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.ClassLimitPresentation.DiagonalClassLimitPresentationMaps

/-! # The limit characterization of a completed diagonal class

A limit presentation `d` of `Y` characterizes a completed arrow `δ` by the equation of the
derived limit with the source and target comparisons of `d`. This file names this equation
(`ClassLimitPresentation.Characterizes`), rewrites it through the cones of the limit
characterization and the tower class, and records existence and uniqueness of characterized
arrows.

## Implementation details

The characterizing equation is checked by the kernel only in the declarations of this file:
the downstream files only mention the named predicate and the cone form, which keeps their
memory low.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalTrace.ClassLimitPresentation

variable {l : ℕ} [Fact l.Prime] {Y : Scheme.{u}} [DiagonalTraceLocalizations l (diagonalSurface Y)]
  {hY : IsUnit (l : Γ(Y, ⊤))}
  {D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y))}

/-- The limit presentation `d` characterizes the completed arrow `δ`: the derived limit of the
Kummer boundary, read through the source and target comparisons of `d`, is the image of `δ`. -/
def Characterizes (d : ClassLimitPresentation l Y hY D)
    (δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y) : Prop :=
  (diagonalCompletedUnderlying l (diagonalSurface Y)).map δ ≫
      diagonalShiftedSingleLimitComparison
        (diagonalCompletedRestriction l (diagonalSurface Y)) d.L
        (Scheme.purTwistZlModule (diagonalSurface Y) l) _ _ d.t₀ d.b =
    diagonalSingleLimitComparison
        (diagonalCompletedRestriction l (diagonalSurface Y)) d.L
        (diagonalCompletedSource l Y) _ _ d.s₀ d.a ≫
      d.L.R.map (D.T.map (diagonalIntegralBoundary Y).hom)

/-- A completed arrow satisfying the limit characterization is characterized by some limit
presentation. -/
theorem exists_characterizes
    (δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y)
    (hδ : IsDiagonalLimit l Y hY D δ) :
    ∃ d : ClassLimitPresentation l Y hY D, d.Characterizes δ :=
  classLimitPresentation_exists l Y hY D δ hδ

/-- A limit presentation characterizes at most one completed arrow. -/
theorem eq_of_characterizes (d : ClassLimitPresentation l Y hY D)
    {δ δ' : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y}
    (h : d.Characterizes δ) (h' : d.Characterizes δ') : δ = δ' :=
  d.unique.unique h h'

/-- The characterizing equation through the cones of the limit characterization and the tower
class of the presentation. -/
theorem characterizes_iff (d : ClassLimitPresentation l Y hY D)
    (δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y) :
    d.Characterizes δ ↔
      (diagonalCompletedUnderlying l (diagonalSurface Y)).map δ ≫
          diagonalShiftedSingleLimitCone (diagonalCompletedRestriction l (diagonalSurface Y))
            d.L (Scheme.purTwistZlModule (diagonalSurface Y) l) d.H d.t₀ =
        diagonalSingleLimitCone (diagonalCompletedRestriction l (diagonalSurface Y)) d.L
            (diagonalCompletedSource l Y) _ d.s₀ ≫ d.L.R.map d.towerClass :=
  DiagonalCoefficients.comp_map_eq_iff_of_conj
    (diagonalCompletedUnderlying l (diagonalSurface Y)) d.L.R δ
    (D.T.map (diagonalIntegralBoundary Y).hom) d.a d.b d.towerClass _ _ _ _
    (diagonalSingleLimitComparison_eq_cone _ _ _ _ _ _ _)
    (diagonalShiftedSingleLimitComparison_eq_cone _ _ _ _ _ _ _) rfl

end AlgebraicGeometry.ProEtale.DiagonalTrace.ClassLimitPresentation
