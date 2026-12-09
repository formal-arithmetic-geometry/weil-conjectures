/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforwardAux
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LowerShriekTrace
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothTensorCompositionEquation
public import WeilConjectures.SixFunctors.Etale.Derived.ProjectionFormulaCoherence
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoExchangeCompatible
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekLowerStarExchange
public import WeilConjectures.SixFunctors.Etale.Derived.DualizingComplexSquare
public import WeilConjectures.SixFunctors.Etale.Derived.DerivedTensorBraidingSymmetry
import WeilConjectures.Tactic.TransportExact
import WeilConjectures.Tactic.HEqCongr

/-!
# The adjoint of the exceptional Künneth isomorphism and the trace in the second factor

Let `f : T ⟶ X` be proper over `s = Spec Ω`. On `T ×_s X`, the trace `τ_f` in the second factor
followed by the adjoint of the exceptional Künneth isomorphism of `M ∈ D(T, Λ)` is the Künneth map
`M ⊠ Rf_* ω_T ⟶ R(𝟙 × f)_*(M ⊠ ω_T)`, the composition law of `(𝟙 × f) ≫ p₁ = p₁` and the adjoint
of the exceptional Künneth isomorphism of `M` on `T ×_s T`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.map_trace_comp_kunnethAdjoint_snd`).

## Implementation details

Both adjoints are written out by `kunnethAdjoint_eq`. The trace `τ_f` in the second factor,
followed by inverse base change and the counit of `a`, is base change along the composite square
followed by the counit of `f ≫ a` (`map_trace_comp_baseChange`, from the description of `τ_f` as
the counit of `Rf_! ⊣ Rf^!`). The Künneth map is the projection map of `𝟙 × f`, and the projection
formulas of `𝟙 × f` and `p₁` compose to that of `p₁` on `T ×_s T`. The hypotheses of the abstract
lemmas whose two sides are elaborated with different instances are closed by `heq_congr`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

section Generic

/-- Compact-support base change along equal morphisms. -/
lemma rightDerivedLowerShriekBaseChangeMap_app_comp_congrIso {P X Y B : Scheme.{u}}
    {p : P ⟶ X} {q q' : P ⟶ Y} {f : X ⟶ B} {g : Y ⟶ B} (sq : IsPullback p q f g)
    (sq' : IsPullback p q' f g) (w : q = q') [HasCompactification f] [HasCompactification q]
    [QuasiCompact q] [HasCompactification q'] [QuasiCompact q']
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekBaseChangeMap Λ sq).app K ≫
        (rightDerivedLowerShriekCongrIso Λ w).hom.app _ =
      (rightDerivedLowerShriekBaseChangeMap Λ sq').app K := by
  subst w
  simp only [rightDerivedLowerShriekCongrIso_refl, Iso.refl_hom, NatTrans.id_app]
  exact Category.comp_id _

/-- The projection formulas of `g` and `r` compose to the projection formula of `p = g ≫ r`. -/
lemma projectionIsoApp_comp_map_projectionMap_congr {Q Y T : Scheme.{u}} (g : Q ⟶ Y)
    (r : Y ⟶ T) (p : Q ⟶ T) (w : g ≫ r = p) (w' : p = g ≫ r)
    [HasCompactification g] [HasCompactification r] [HasCompactification p]
    [HasCompactification (g ≫ r)] [QuasiCompact g] [QuasiCompact (g ≫ r)]
    (K : DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (projectionIsoApp Λ r ((R(g)_![ModuleCat.{u + 1} Λ]).obj K) M).hom ≫
        (R(r)_![ModuleCat.{u + 1} Λ]).map
          (((projectionMap (ModuleCat.{u + 1} Λ) g).app K).app
            ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M)) ≫
        (R(r)_![ModuleCat.{u + 1} Λ]).map ((R(g)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(Q)[ModuleCat.{u + 1} Λ]).obj K).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g r p w').inv.app M))) ≫
        (rightDerivedLowerShriekCompIso Λ g r).inv.app _ ≫
        (rightDerivedLowerShriekCongrIso Λ w).hom.app _ =
      ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ g r).inv.app K ≫
          (rightDerivedLowerShriekCongrIso Λ w).hom.app K)).app M ≫
        (projectionIsoApp Λ p K M).hom := by
  subst w
  have H := (rightDerivedLowerShriekCompIso_projectionCompCompatible Λ g r).comp K M
  have H' : ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map
      ((rightDerivedLowerShriekCompIso Λ g r).hom.app K)).app M ≫
      (projectionIsoApp Λ r ((R(g)_![ModuleCat.{u + 1} Λ]).obj K) M).hom ≫
        (R(r)_![ModuleCat.{u + 1} Λ]).map
          (((projectionMap (ModuleCat.{u + 1} Λ) g).app K).app
            ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M)) =
      (projectionIsoApp Λ (g ≫ r) K M).hom ≫
        (rightDerivedLowerShriekCompIso Λ g r).hom.app _ ≫
        (R(r)_![ModuleCat.{u + 1} Λ]).map ((R(g)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(Q)[ModuleCat.{u + 1} Λ]).obj K).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g r).hom.app M))) := by
    transport_exact H
  simp only [rightDerivedLowerShriekCongrIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id]
  have ha : (((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map
      ((rightDerivedLowerShriekCompIso Λ g r).inv.app K)).app M ≫
      ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map
      ((rightDerivedLowerShriekCompIso Λ g r).hom.app K)).app M) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
  have hz : (R(r)_![ModuleCat.{u + 1} Λ]).map ((R(g)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(Q)[ModuleCat.{u + 1} Λ]).obj K).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g r).hom.app M))) ≫
      (R(r)_![ModuleCat.{u + 1} Λ]).map ((R(g)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(Q)[ModuleCat.{u + 1} Λ]).obj K).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g r (g ≫ r) w').inv.app M))) =
      𝟙 _ := by
    simp only [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rw [← cancel_epi (((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map
    ((rightDerivedLowerShriekCompIso Λ g r).hom.app K)).app M), reassoc_of% H', reassoc_of% hz,
    Iso.hom_inv_id_app, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  exact Category.comp_id _

omit [Finite Λ] in
/-- The symmetry and a map in the first factor. -/
lemma braiding_inv_comp_whiskerRight_comp_braiding {Q : Scheme.{u}}
    {Z Z' : DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (φ : Z ⟶ Z')
    (K : DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (β_ Z K).inv ≫ ((derivedTensor (ModuleCat.{u + 1} Λ) Q).map φ).app K ≫
        ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) Q).inv.app K).app Z' =
      ((-⊗ᴸ-(Q)[ModuleCat.{u + 1} Λ]).obj K).map φ := by
  rw [derivedTensorBraiding_inv_app_app]
  dsimp only [derivedTensor, curriedTensor_map_app, curriedTensor_obj_map]
  rw [BraidedCategory.braiding_naturality_left, Iso.inv_hom_id_assoc]

end Generic

variable {Ω : Type u} [Field Ω] [HasInvertibleExponent Λ (Spec (.of Ω))]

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

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- `Ra_!` of the trace `τ_f : Rf_* ω_T ⟶ ω_X` followed by the counit of `a` is the counit of
`f ≫ a`, through `Rf_! ≅ Rf_*` and the composition isomorphism `R(f ≫ a)_! ≅ Ra_! Rf_!`. -/
lemma map_dualizingComplexTrace_comp_counit :
    (R(a)_![ModuleCat.{u + 1} Λ]).map (dualizingComplexTrace Λ f a rfl) ≫
        (rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _) =
      (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).inv.app
            (dualizingComplex Λ (f ≫ a))) ≫
        (rightDerivedLowerShriekCompIso Λ f a).inv.app (dualizingComplex Λ (f ≫ a)) ≫
        (rightDerivedUpperShriekAdjunction Λ (f ≫ a)).counit.app (𝟙_ _) := by
  rw [dualizingComplexTrace_eq_lowerShriekDualizingComplexTrace,
    lowerShriekDualizingComplexTrace_eq_map_comp_counit,
    rightDerivedUpperShriekDualizingComplexIso_inv]
  have key := Functor.map_comp_conjugateEquiv_comp_counit (rightDerivedUpperShriekAdjunction Λ f)
    (rightDerivedUpperShriekAdjunction Λ a) (rightDerivedUpperShriekAdjunction Λ (f ≫ a))
    (rightDerivedLowerShriekCompIso Λ f a) (𝟙_ _)
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).inv.app
            (dualizingComplex Λ (f ≫ a)))
  transport_exact key
omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The trace `τ_f` in the second factor on `T ×_s X`, followed by inverse compact-support base
change and the counit of `a`, is the base change map of `𝟙 × f`, the composition law of
`(𝟙 × f) ≫ p₁ = p₁`, inverse compact-support base change and the counit of `f ≫ a`. -/
theorem map_trace_comp_baseChange :
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        ((L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ f a rfl)) ≫
      (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) a).flip
        (dualizingComplex Λ a)).inv ≫
      (L((f ≫ a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom =
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        ((derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
          (CommSq.mk (isPullback_map_id_snd (f ≫ a) a f).w.symm)).app
            (dualizingComplex Λ (f ≫ a)) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
          (prodMapSnd a f)).inv.app _) ≫
      (rightDerivedLowerShriekCompIso Λ (prodMapSnd a f) (pullback.fst (f ≫ a) a)).inv.app _ ≫
      (rightDerivedLowerShriekCongrIso Λ (prodMapSnd_fst (a := a) (f := f))).hom.app _ ≫
      (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) (f ≫ a)).flip
        (dualizingComplex Λ (f ≫ a))).inv ≫
      (L((f ≫ a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ (f ≫ a)).counit.app (𝟙_ _)) ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom := by
  have sqf := (isPullback_map_id_snd (f ≫ a) a f).flip
  have sqg := (IsPullback.of_hasPullback (f ≫ a) a).flip
  have sqgf := sqf.paste_vert sqg
  have hcg : (rightDerivedLowerShriekBaseChangeMap Λ sqgf).app (dualizingComplex Λ (f ≫ a)) ≫
      (rightDerivedLowerShriekCongrIso Λ (prodMapSnd_fst (a := a) (f := f))).hom.app _ =
      (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) (f ≫ a)).flip
        (dualizingComplex Λ (f ≫ a))).hom := by
    rw [rightDerivedLowerShriekBaseChangeIso_hom]
    transport_exact (rightDerivedLowerShriekBaseChangeMap_app_comp_congrIso sqgf
      (IsPullback.of_hasPullback (f ≫ a) (f ≫ a)).flip (prodMapSnd_fst (a := a) (f := f))
      (dualizingComplex Λ (f ≫ a)))
  have hEx := leftDerivedUpperStar_map_lowerStarIso_inv_comp_rightDerivedLowerShriekBaseChangeMap
    sqf (dualizingComplex Λ (f ≫ a))
  have hpaste := (exchangeCompCompatible_of_paste_vert sqf sqg sqgf).comp
    (dualizingComplex Λ (f ≫ a))
  have htrace := map_dualizingComplexTrace_comp_counit (Λ := Λ) (f := f) (a := a)
  have key := Functor.trace_baseChange_eq (R((f)_*[ModuleCat.{u + 1} Λ]))
    (R(f)_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f)
    (R(a)_![ModuleCat.{u + 1} Λ]) (R(f ≫ a)_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekCompIso Λ f a) (L((f ≫ a)^*[ModuleCat.{u + 1} Λ]))
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ]))
    (R((prodMapSnd a f)_*[ModuleCat.{u + 1} Λ])) (R(prodMapSnd a f)_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (prodMapSnd a f))
    (R(prodMapSnd a f ≫ pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (R(pullback.fst (f ≫ a) (f ≫ a))_![ModuleCat.{u + 1} Λ])
    (L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ]))
    (rightDerivedLowerShriekCompIso Λ (prodMapSnd a f) (pullback.fst (f ≫ a) a))
    (rightDerivedLowerShriekCongrIso Λ (prodMapSnd_fst (a := a) (f := f)))
    (fun K ↦ rightDerivedLowerShriekBaseChangeIso Λ sqg K)
    (fun φ ↦ by transport_exact (rightDerivedLowerShriekBaseChangeIso_inv_naturality Λ sqg φ))
    (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) (f ≫ a)).flip
        (dualizingComplex Λ (f ≫ a)))
    ((rightDerivedLowerShriekBaseChangeMap Λ sqgf).app _) hcg
    ((rightDerivedLowerShriekBaseChangeMap Λ sqf).app _)
    ((derivedBaseChangeMap (ModuleCat.{u + 1} Λ) sqf.toCommSq).app (dualizingComplex Λ (f ≫ a)))
    (by transport_exact hEx)
    (by transport_exact hpaste)
    (dualizingComplexTrace Λ f a rfl) ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _))
    ((rightDerivedUpperShriekAdjunction Λ (f ≫ a)).counit.app (𝟙_ _))
    (by transport_exact htrace)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom
  transport_exact key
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
  rw [kunnethAdjoint_eq, kunnethAdjoint_eq, externalProductRightDerivedLowerStarSndMap]
  have hA := Functor.map_whisker_comp_braiding_projection_inv
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ])
    (derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) a))
    ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M) M
    (fun K ↦ projectionIsoApp Λ (pullback.fst (f ≫ a) a) K M)
    ((L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a rfl))
    (projectionIsoApp_inv_naturality_left Λ _ _ M)
    ((rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) a).flip
            (dualizingComplex Λ a)).inv ≫
          (L((f ≫ a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ≫
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom)
    (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) T M).hom
  replace hA := hA.trans (congrArg
    (fun t ↦ _ ≫ _ ≫ ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map t).app M ≫ _) map_trace_comp_baseChange)
  have hB := Functor.kunnethMap_comp_projection_eq
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (R((prodMapSnd a f)_*[ModuleCat.{u + 1} Λ])) (R(prodMapSnd a f)_![ModuleCat.{u + 1} Λ])
    (R(prodMapSnd a f ≫ pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (R(pullback.fst (f ≫ a) (f ≫ a))_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (prodMapSnd a f))
    (rightDerivedLowerShriekCompIso Λ (prodMapSnd a f) (pullback.fst (f ≫ a) a))
    (rightDerivedLowerShriekCongrIso Λ (prodMapSnd_fst (a := a) (f := f)))
    (-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ])
    (derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) a))
    ((derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
      (CommSq.mk (isPullback_map_id_snd (f ≫ a) a f).w.symm)).app (dualizingComplex Λ (f ≫ a)))
    (fun Z ↦ (β_ ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M) Z).hom)
    (fun Z ↦ by transport_exact (derivedTensorBraiding_inv_app_app _ Z
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M)).symm)
    (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) (prodMapSnd a f)).app
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))).app
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M))
    (((projectionMap (ModuleCat.{u + 1} Λ) (prodMapSnd a f)).app
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))).app
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M))
    (by
      refine Eq.trans ?_ (Eq.trans
        (projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar
      (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M)) ?_) <;> heq_congr)
    (β_ ((L((prodMapSnd a f)^*[ModuleCat.{u + 1} Λ])).obj
        ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))).inv
    (((derivedTensor (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) (f ≫ a))).map
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
        (pullback.fst (f ≫ a) a) (pullback.fst (f ≫ a) (f ≫ a))
        (prodMapSnd_fst (a := a) (f := f)).symm).inv.app M)).app
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a))))
    (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) (f ≫ a))).inv.app
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))).app
      ((L((pullback.fst (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj M))
    (((-⊗ᴸ-(pullback (f ≫ a) (f ≫ a))[ModuleCat.{u + 1} Λ]).obj
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))).map
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
        (pullback.fst (f ≫ a) a) (pullback.fst (f ≫ a) (f ≫ a))
        (prodMapSnd_fst (a := a) (f := f)).symm).inv.app M))
    (by
      refine Eq.trans ?_ (Eq.trans (braiding_inv_comp_whiskerRight_comp_braiding
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
        (pullback.fst (f ≫ a) a) (pullback.fst (f ≫ a) (f ≫ a))
        (prodMapSnd_fst (a := a) (f := f)).symm).inv.app M)
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))) ?_) <;> heq_congr)
    (tensorBaseChangeMap (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
      (pullback.snd (f ≫ a) (f ≫ a)) (pullback.snd (f ≫ a) a) f
      (isPullback_map_id_snd (f ≫ a) a f).w
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M) (dualizingComplex Λ (f ≫ a)))
    (by exact (tensorBaseChangeMap_eq_projectionMap (ModuleCat.{u + 1} Λ)
      (prodMapSnd a f) (pullback.snd (f ≫ a) (f ≫ a)) (pullback.snd (f ≫ a) a) f
      (isPullback_map_id_snd (f ≫ a) a f).w
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M) (dualizingComplex Λ (f ≫ a))))
    (fun K ↦ projectionIsoApp Λ (pullback.fst (f ≫ a) a) K M)
    (fun φ ↦ projectionIsoApp_inv_naturality_left Λ (pullback.fst (f ≫ a) a) φ M)
    (projectionIsoApp Λ (pullback.fst (f ≫ a) (f ≫ a))
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a))) M)
    (by transport_exact (projectionIsoApp_comp_map_projectionMap_congr (prodMapSnd a f)
      (pullback.fst (f ≫ a) a) (pullback.fst (f ≫ a) (f ≫ a))
      (prodMapSnd_fst (a := a) (f := f)) (prodMapSnd_fst (a := a) (f := f)).symm
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a))) M))
    ((rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) (f ≫ a)).flip
            (dualizingComplex Λ (f ≫ a))).inv ≫
          (L((f ≫ a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ (f ≫ a)).counit.app (𝟙_ _)) ≫
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom)
    (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) T M).hom
  refine hA.trans ?_
  have hB' := hB.symm
  dsimp only [Functor.flip_obj_obj] at hB' ⊢
  transport_exact hB'

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
