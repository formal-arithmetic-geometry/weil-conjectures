/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelTransport

/-!
# The exceptional Künneth isomorphism, proper pushforward and the trace

Let `f : T ⟶ X` be a proper morphism of separated `Ω`-schemes of finite type, `q = f × f` and
`M ∈ D(T, Λ)`. The adjoint `Rp₁_!(Lp₁^* K ⊗ Lp₂^* ω_X) ⟶ K` of the exceptional Künneth isomorphism
of `K = Rf_* M`, precomposed with the trace `τ_f : Rf_* ω_T ⟶ ω_X` in the second factor, is the
Künneth map `Π_f`, the composition law of `q ≫ p₁ = p₁ ≫ f` and `Rf_!` of the adjoint of the
exceptional Künneth isomorphism of `M`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.map_trace_comp_kunnethAdjoint`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))]

namespace CohomologicalCorrespondence

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  [HasCompactification (pullback.fst aT aT ≫ f)] [QuasiCompact (pullback.fst aT aT ≫ f)]
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- **The exceptional Künneth isomorphism and proper pushforward**: the trace `τ_f` in the second
factor followed by the adjoint of the exceptional Künneth isomorphism of `Rf_* M` is the Künneth
map `Π_f`, the composition law of `q ≫ p₁ = p₁ ≫ f` and `Rf_!` of the adjoint of the exceptional
Künneth isomorphism of `M`. -/
theorem map_trace_comp_kunnethAdjoint :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj
            ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf)) ≫
      kunnethAdjoint a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        (prodMapKunnethMap hf M (dualizingComplex Λ aT) ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
            (prodMap a aT hf)).inv.app _) ≫
      (rightDerivedLowerShriekSquareIso Λ (prodMap_fst hf)).hom.app _ ≫
      (R(f)_![ModuleCat.{u + 1} Λ]).map (kunnethAdjoint aT aT M) ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M := by
  sorry

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
