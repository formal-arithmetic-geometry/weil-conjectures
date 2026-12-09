/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.GraphKernelTestSquares
import WeilConjectures.Tactic.TransportExact

/-!
# The test map of the pushforward of a graph coefficient

Let `f : T ⟶ X` be proper over `s = Spec Ω`, `h' ≫ f = f ≫ h` and `ψ' : Lh'^* M ⟶ M` for
`M ∈ D(T, Λ)`. The coefficient `f_* ψ'` of the graph correspondence `(𝟙, h)` on `Rf_* M`, read as a
test map `Rp₁_!(Rs_! Λ_X ⊗ Lp₂^* Rf_* M) ⟶ Rf_* M`, is the unit of `f` and the composition law of
the square of the supports, followed by the transport along `f` of the test map of the coefficient
`ψ'` of `(𝟙, h')`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTestIso_graphPushforwardCoeff`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} {f : T ⟶ X}
  {h : X ⟶ X} {h' : T ⟶ T} [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a]
  [IsSeparated aT] [LocallyOfFiniteType aT] [QuasiCompact aT] [IsProper f]
  [HasInvertibleExponent Λ (Spec (.of Ω))]
  [HasCompactification (pullback.fst aT aT ≫ f)] [QuasiCompact (pullback.fst aT aT ≫ f)]
  {M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (hf : f ≫ a = aT) (hh : h ≫ a = a) (hh' : h' ≫ aT = aT) (w : h' ≫ f = f ≫ h)
  (ψ' : (L((h')^*[ModuleCat.{u + 1} Λ])).obj M ⟶ M)

/-- The graph correspondence `(𝟙, h)` with the pushforward coefficient `f_* ψ'`. -/
local notation "𝔠" => graphOfLeftDerived h hh (graphPushforwardCoeff w ψ')

/-- The graph correspondence `(𝟙, h')` with the coefficient `ψ'`. -/
local notation "𝔠'" => graphOfLeftDerived h' hh' ψ'

/-- The scheme `X` of the correspondence `(𝟙, h)`. -/
local notation "𝒳" => CohomologicalCorrespondence.C
  (graphOfLeftDerived h hh (graphPushforwardCoeff w ψ'))

/-- The scheme `T` of the correspondence `(𝟙, h')`. -/
local notation "𝒯" => CohomologicalCorrespondence.C (graphOfLeftDerived h' hh' ψ')

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- **The test map of the pushforward of a graph coefficient**: the test-map form of the
coefficient `f_* ψ'` of `(𝟙, h)` is the unit of `f` and the composition law of the square of the
supports, followed by the transport along `f` of the test-map form of the coefficient `ψ'` of
`(𝟙, h')`. -/
theorem kernelTestIso_graphPushforwardCoeff :
    (𝔠).kernelTestIso.hom ≫ (R((𝔠).c₁)_![ModuleCat.{u + 1} Λ]).map (𝔠).coeff ≫
        (rightDerivedUpperShriekAdjunction Λ (𝔠).c₁).counit.app
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map
            ((R((𝔠).support)_![ModuleCat.{u + 1} Λ]).map
                ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (Z := 𝒯) (Y := 𝒳)
                    f).unit.app (𝟙_ _) ≫
                  (R(lowerStar (ModuleCat.{u + 1} Λ) (Z := 𝒯) (Y := 𝒳) f)).map
                    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (Z := 𝒯) (Y := 𝒳)
                      f).hom) ≫
              (rightDerivedLowerStarLowerShriekSquare Λ (s := (𝔠).support) (s' := (𝔠').support)
                (g := (f : 𝒯 ⟶ 𝒳)) (q := prodMap a aT hf)
                (support_graph_comp_prodMap hf hh hh' w _ _)).app (𝟙_ _))).app _) ≫
        kernelTransport hf M ((𝔠').kernelTestIso.hom ≫
          (R((𝔠').c₁)_![ModuleCat.{u + 1} Λ]).map (𝔠').coeff ≫
          (rightDerivedUpperShriekAdjunction Λ (𝔠').c₁).counit.app M) := by
  have hA := kernelTestIso_graphOfLeftDerived h hh (graphPushforwardCoeff w ψ')
  have hA' := kernelTestIso_graphOfLeftDerived h' hh' ψ'
  have hB := kernelTest_graphPushforwardCoeff_of_squares (Λ := Λ) f (𝔠).support (𝔠').support
    (prodMap a aT hf) (pullback.fst a a) (pullback.snd a a) (pullback.fst aT aT)
    (pullback.snd aT aT) h h' (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _).symm
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _).symm
    (support_graph_comp_prodMap hf hh hh' w _ _) (prodMap_fst hf) (prodMap_snd hf) w M ψ'
    ((𝔠').kernelTestIso.hom ≫ (R((𝔠').c₁)_![ModuleCat.{u + 1} Λ]).map (𝔠').coeff ≫
      (rightDerivedUpperShriekAdjunction Λ (𝔠').c₁).counit.app M) (by transport_exact hA')
  have key := Eq.trans hA (Eq.trans ?m hB)
  case m => transport_rfl
  unfold kernelTransport
  unfold kernelTransportOfSquares at key
  transport_exact key

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
