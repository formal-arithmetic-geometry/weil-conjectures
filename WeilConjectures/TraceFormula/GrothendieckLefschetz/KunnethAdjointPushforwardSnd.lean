/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforwardAux

/-!
# The adjoint of the exceptional Künneth isomorphism and the trace in the second factor

Let `f : T ⟶ X` be proper over `s = Spec Ω`. On `T ×_s X`, the trace `τ_f` in the second factor
followed by the adjoint of the exceptional Künneth isomorphism of `M ∈ D(T, Λ)` is the Künneth map
`M ⊠ Rf_* ω_T ⟶ R(𝟙 × f)_*(M ⊠ ω_T)`, the composition law of `(𝟙 × f) ≫ p₁ = p₁` and the adjoint
of the exceptional Künneth isomorphism of `M` on `T ×_s T`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.map_trace_comp_kunnethAdjoint_snd`).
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

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {f : T ⟶ X} [IsProper f]

variable (a f) in
/-- The product `𝟙 × f : T ×_s T ⟶ T ×_s X` over `s = Spec Ω`. -/
noncomputable abbrev prodMapSnd : pullback (f ≫ a) (f ≫ a) ⟶ pullback (f ≫ a) a :=
  pullback.map (f ≫ a) (f ≫ a) (f ≫ a) a (𝟙 T) f (𝟙 (Spec (.of Ω))) (by simp) (by simp)

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] in
/-- The product `𝟙 × f : T ×_s T ⟶ T ×_s X` of a proper morphism is proper. -/
instance isProper_prodMapSnd : IsProper (prodMapSnd a f) :=
  MorphismProperty.of_isPullback (isPullback_map_id_snd (f ≫ a) a f).flip inferInstance

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] [IsProper f] in
/-- The product `𝟙 × f` followed by the first projection is the first projection. -/
lemma prodMapSnd_fst :
    prodMapSnd a f ≫ pullback.fst (f ≫ a) a = pullback.fst (f ≫ a) (f ≫ a) := by
  simp

instance hasCompactification_prodMapSnd_fst :
    HasCompactification (prodMapSnd a f ≫ pullback.fst (f ≫ a) a) :=
  HasCompactification.of_comp_eq _ (pullback.fst (f ≫ a) (f ≫ a) ≫ (f ≫ a)) (f ≫ a) (by simp)

instance quasiCompact_prodMapSnd_fst : QuasiCompact (prodMapSnd a f ≫ pullback.fst (f ≫ a) a) :=
  HasCompactification.quasiCompact_of_locallyOfFiniteType _ (f ≫ a)

variable (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- **The second factor**: on `T ×_s X`, the trace `τ_f` in the second factor followed by the
adjoint of the exceptional Künneth isomorphism of `M` is the Künneth map
`M ⊠ Rf_* ω_T ⟶ R(𝟙 × f)_*(M ⊠ ω_T)`, the composition law of `(𝟙 × f) ≫ p₁ = p₁` and the adjoint
of the exceptional Künneth isomorphism of `M` on `T ×_s T`. -/
theorem map_trace_comp_kunnethAdjoint_snd :
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        (((-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]).obj
          ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M)).map
          ((L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).map
            (dualizingComplexTrace Λ f a rfl))) ≫
      kunnethAdjoint (f ≫ a) a M =
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        (externalProductRightDerivedLowerStarSndMap (ModuleCat.{u + 1} Λ) (f ≫ a) a f M
            (dualizingComplex Λ (f ≫ a)) ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
            (prodMapSnd a f)).inv.app _) ≫
      (rightDerivedLowerShriekCompIso Λ (prodMapSnd a f) (pullback.fst (f ≫ a) a)).inv.app _ ≫
      (rightDerivedLowerShriekCongrIso Λ (prodMapSnd_fst (a := a) (f := f))).hom.app _ ≫
      kunnethAdjoint (f ≫ a) (f ≫ a) M := by
  sorry

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
