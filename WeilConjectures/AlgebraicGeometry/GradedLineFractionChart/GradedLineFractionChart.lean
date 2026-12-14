/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RelativeGradedLineMap.RelativeGradedLineMap
public import WeilConjectures.AlgebraicGeometry.Modules.FreeGenerator

/-! # Spectrum charts of a graded line map

## References

* Stacks Project, Constructions, Tags 01NK, 01O9
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory Opposite MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

/-- An affine base chart, an affine framed source chart, and a positive-degree denominator. -/
structure GradedLineFractionChart {S T : Scheme.{u}} (h : T ⟶ S)
    (A : S.GradedAlgebraData) (L : T.Modules) where
  U : S.affineOpens
  W : T.affineOpens
  hWU : W.val ≤ h ⁻¹ᵁ U.val
  l : Γ(L, W.val)
  hl : IsFreeGenerator l
  d : ℕ
  hd : 0 < d
  e : A.grading U d

/-- A family of frame coefficients; its defining equations are imposed separately. -/
abbrev GradedLineFractionCoefficients {S T : Scheme.{u}} (h : T ⟶ S)
    (A : S.GradedAlgebraData) (L : T.Modules) :=
  ∀ (U : S.affineOpens) (W : T.affineOpens),
    W.val ≤ h ⁻¹ᵁ U.val → Γ(L, W.val) → (n : ℕ) → A.grading U n → Γ(T, W.val)

namespace GradedLineFractionChart

variable {S T : Scheme.{u}} {h : T ⟶ S} {A : S.GradedAlgebraData} {L : T.Modules}
  (c : GradedLineFractionCoefficients h A L)

/-- The coefficient at the chosen denominator. -/
abbrev coefficient (i : GradedLineFractionChart h A L) : Γ(T, i.W.val) :=
  c i.U i.W i.hWU i.l i.d i.e

/-- The affine spectrum of the ordinary localization at the denominator coefficient. -/
noncomputable abbrev domain (i : GradedLineFractionChart h A L) : Scheme.{u} :=
  Spec (.of (Localization.Away (coefficient c i)))

/-- Its canonical open immersion into the source scheme. -/
noncomputable def source (i : GradedLineFractionChart h A L) : domain c i ⟶ T :=
  Spec.map (CommRingCat.ofHom
    (algebraMap Γ(T, i.W.val) (Localization.Away (coefficient c i)))) ≫
      i.W.property.isoSpec.inv ≫ i.W.val.ι

instance (i : GradedLineFractionChart h A L) : IsOpenImmersion (source c i) := by
  dsimp only [source]
  infer_instance

/-- The candidate map from a fraction chart to relative Proj. -/
noncomputable def target
    (ρ : ∀ i : GradedLineFractionChart h A L,
      HomogeneousLocalization.Away (A.grading i.U) i.e.val →+*
        Localization.Away (coefficient c i))
    (i : GradedLineFractionChart h A L) : domain c i ⟶ A.relProj :=
  Spec.map (CommRingCat.ofHom (ρ i)) ≫
    Proj.awayι (A.grading i.U) i.e.val i.e.property i.hd ≫ A.relProjι i.U

/-- The fraction equation, including exponent zero and nilpotent denominators. -/
def FractionFormula
    (ρ : ∀ i : GradedLineFractionChart h A L,
      HomogeneousLocalization.Away (A.grading i.U) i.e.val →+*
        Localization.Away (coefficient c i)) : Prop :=
  ∀ (i : GradedLineFractionChart h A L) (n : ℕ) (a : A.grading i.U (n • i.d)),
    ρ i (HomogeneousLocalization.Away.mk (A.grading i.U) i.e.property n a.val a.property) =
      Localization.mk (c i.U i.W i.hWU i.l (n • i.d) a)
        (⟨coefficient c i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (coefficient c i))

end GradedLineFractionChart

end AlgebraicGeometry.Scheme.Modules
