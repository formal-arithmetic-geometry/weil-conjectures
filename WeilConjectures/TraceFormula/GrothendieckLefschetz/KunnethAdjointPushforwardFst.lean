/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforwardAux
public import WeilConjectures.CategoryTheory.Adjunction.KunnethAdjointFirstFactor
import WeilConjectures.Tactic.TransportExact
import WeilConjectures.Tactic.HEqCongr

/-!
# The adjoint of the exceptional Künneth isomorphism and proper pushforward in the first factor

Let `f : T ⟶ X` be proper over `s = Spec Ω`. The adjoint of the exceptional Künneth isomorphism
of `Rf_* M` is the Künneth map `Rf_* M ⊠ ω_X ⟶ R(f × 𝟙)_*(M ⊠ ω_X)`, the composition law of
`(f × 𝟙) ≫ p₁ = p₁ ≫ f` and `Rf_!` of the adjoint of the exceptional Künneth isomorphism of `M`
on `T ×_s X`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethAdjoint_rightDerivedLowerStar`).

## Implementation details

The proof transposes along `Lf^* ⊣ Rf_*` and uses the base change of the adjoint of the exceptional
Künneth isomorphism along `f` in the first factor
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.leftDerivedUpperStar_map_kunnethAdjoint`).
The projection map and compact-support base change lemma used there is elaborated with different
instances than the statement; its hypothesis is closed by `heq_congr` rather than by `exact`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))]

namespace CohomologicalCorrespondence

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {f : T ⟶ X} [IsProper f]

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] in
/-- The product `f × 𝟙 : T ×_s X ⟶ X ×_s X` of a proper morphism is proper. -/
instance isProper_mapOverBaseRight : IsProper (pullback.mapOverBaseRight f a a) :=
  MorphismProperty.of_isPullback (isPullback_mapOverBaseRight_fst a a f).flip inferInstance

instance hasCompactification_mapOverBaseRight_fst :
    HasCompactification (pullback.mapOverBaseRight f a a ≫ pullback.fst a a) :=
  HasCompactification.of_comp_eq _ (pullback.fst (f ≫ a) a ≫ (f ≫ a)) a (by simp)

instance quasiCompact_mapOverBaseRight_fst :
    QuasiCompact (pullback.mapOverBaseRight f a a ≫ pullback.fst a a) :=
  HasCompactification.quasiCompact_of_locallyOfFiniteType _ a

instance hasCompactification_fst_comp : HasCompactification (pullback.fst (f ≫ a) a ≫ f) :=
  HasCompactification.of_comp_eq _ (pullback.fst (f ≫ a) a ≫ (f ≫ a)) a (by simp)

instance quasiCompact_fst_comp : QuasiCompact (pullback.fst (f ≫ a) a ≫ f) :=
  HasCompactification.quasiCompact_of_locallyOfFiniteType _ a

/-- The trace `Rp₁_! Lp₂^* ω_X ⟶ Λ` on `Y ×_s X` relative to the first projection: inverse base
change, the counit of `Ra_! ⊣ Ra^!` and the unit comparison. -/
private noncomputable abbrev fstTrace {Y : Scheme.{u}} (b : Y ⟶ Spec (.of Ω))
    [LocallyOfFiniteType b]
    [QuasiCompact b] :
    (R(pullback.fst b a)_![ModuleCat.{u + 1} Λ]).obj
        ((L((pullback.snd b a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) ⟶ 𝟙_ _ :=
  (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback b a).flip
      (dualizingComplex Λ a)).inv ≫
    (L((b)^*[ModuleCat.{u + 1} Λ])).map
      ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ≫
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) b).hom


omit [HasInvertibleExponent Λ (Spec (.of Ω))] [IsProper f] in
/-- The base change of the traces `Rp₁_! Lp₂^* ω_X ⟶ Λ` along `f` in the first factor. -/
lemma rightDerivedLowerShriekBaseChangeIso_inv_comp_unitIso :
    (rightDerivedLowerShriekBaseChangeIso Λ (isPullback_mapOverBaseRight_fst a a f)
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a))).inv ≫
      (L((f)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a a).flip
            (dualizingComplex Λ a)).inv ≫
          (L((a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ≫
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).hom) ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom =
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
          (pullback.snd a a) (pullback.snd (f ≫ a) a) (by simp)).inv.app (dualizingComplex Λ a)) ≫
      (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) a).flip
        (dualizingComplex Λ a)).inv ≫
      (L((f ≫ a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom := by
  have hunit := leftDerivedUpperStarComp_hom_app_unit (ModuleCat.{u + 1} Λ) f a (f ≫ a) rfl
  simp only [← leftDerivedUpperStarUnitIso_hom_eq_η] at hunit
  have key := Functor.baseChange_inv_comp_map_trace (L((f)^*[ModuleCat.{u + 1} Λ]))
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a a).flip
      (dualizingComplex Λ a))
    (rightDerivedLowerShriekBaseChangeIso Λ (isPullback_mapOverBaseRight_fst a a f)
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)))
    (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) a).flip
        (dualizingComplex Λ a))
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
      (pullback.snd a a) (pullback.snd (f ≫ a) a) (by simp)).app (dualizingComplex Λ a)).symm
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f a (f ≫ a) rfl).app
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a)))
    (rightDerivedLowerShriekBaseChangeMap_paste_horiz (IsPullback.of_hasPullback a a).flip
      (isPullback_mapOverBaseRight_fst a a f) (IsPullback.of_hasPullback (f ≫ a) a).flip rfl
      (by simp) (dualizingComplex Λ a))
    ((L((a)^*[ModuleCat.{u + 1} Λ])).map
      ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)))
    ((L((f ≫ a)^*[ModuleCat.{u + 1} Λ])).map
      ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)))
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f a (f ≫ a) rfl).hom.app (𝟙_ _))
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f a (f ≫ a) rfl).hom.naturality _).symm
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).hom
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom hunit
  exact key

/-- **Base change of the adjoint of the exceptional Künneth isomorphism** along `f` in the first
factor. -/
theorem leftDerivedUpperStar_map_kunnethAdjoint
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((f)^*[ModuleCat.{u + 1} Λ])).map (kunnethAdjoint a a K) =
      (rightDerivedLowerShriekBaseChangeIso Λ (isPullback_mapOverBaseRight_fst a a f) _).hom ≫
        (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
          (((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ)
              (pullback.mapOverBaseRight f a a)).app _).app _ ≫
            ((-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]).map
              (derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ)
                (isPullback_mapOverBaseRight_fst a a f).toCommSq K)).app _ ≫
            ((-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]).obj _).map
              ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
                (pullback.snd a a) (pullback.snd (f ≫ a) a) (by simp)).inv.app
                  (dualizingComplex Λ a))) ≫
        kunnethAdjoint (f ≫ a) a ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K) := by
  have hβ := Functor.map_inv_comp_of_map_hom_comp
    (L((pullback.mapOverBaseRight f a a)^*[ModuleCat.{u + 1} Λ]))
    (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a a)).app
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a))).app
      ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K))
    (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) a)).app
      ((L((pullback.mapOverBaseRight f a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)))).app
      ((L((pullback.mapOverBaseRight f a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K))) _ _
    (leftDerivedUpperStar_map_derivedTensorBraiding_comp_tensorComparison _ _ _)
  have hlam : ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) f).app (𝟙_ _)).app K ≫
      ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map
        (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom).app
          ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) T
        ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K)).hom =
      (L((f)^*[ModuleCat.{u + 1} Λ])).map
        (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X K).hom := by
    rw [leftDerivedUpperStarUnitIso_hom_eq_η]
    exact (leftDerivedUpperStar_map_derivedTensorLeftUnitor_hom f K).symm
  have key := Functor.map_braiding_comp_projection_baseChange
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]) (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (L((f)^*[ModuleCat.{u + 1} Λ])) (L((pullback.mapOverBaseRight f a a)^*[ModuleCat.{u + 1} Λ]))
    (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ]))
    (L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ]))
    (-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ])
    (-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ])
    (derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a a)).inv
    (derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) a)).inv
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ)
      (pullback.mapOverBaseRight f a a)).app X).app Y)
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) f).app X).app Y)
    (fun Y ↦ rightDerivedLowerShriekBaseChangeIso Λ (isPullback_mapOverBaseRight_fst a a f) Y)
    ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a))
    ((L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) K
    (derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ)
      (isPullback_mapOverBaseRight_fst a a f).toCommSq K)
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
      (pullback.snd a a) (pullback.snd (f ≫ a) a) (by simp)).inv.app (dualizingComplex Λ a))
    (projectionIsoApp Λ (pullback.fst a a) _ K)
    (projectionIsoApp Λ (pullback.fst (f ≫ a) a) _ _)
    (projectionIsoApp Λ (pullback.fst (f ≫ a) a) _ _) (fstTrace a) (fstTrace (f ≫ a))
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom
    (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X K).hom
    (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) T ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K)).hom
    (by
      refine Eq.trans ?_ ((projectionMap_rightDerivedLowerShriekBaseChangeMap Λ
        (isPullback_mapOverBaseRight_fst a a f)
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) K).trans ?_)
      · heq_congr
      · heq_congr)
    (by exact (rightDerivedLowerShriekBaseChangeIso_inv_comp_unitIso (Λ := Λ)
      (a := a) (f := f)))
    (by exact hβ)
    (by exact ((rightDerivedLowerShriekBaseChangeMap Λ
      (isPullback_mapOverBaseRight_fst a a f)).naturality _))
    (by exact (projectionIsoApp_inv_naturality_left Λ (pullback.fst (f ≫ a) a)
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
      (pullback.snd a a) (pullback.snd (f ≫ a) a) (by simp)).inv.app (dualizingComplex Λ a))
      ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K)))
    (by exact (NatTrans.congr_app
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) f).naturality (fstTrace a)) K))
    (by exact hlam)
  have e2 := kunnethAdjoint_eq (f ≫ a) a ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K)
  rw [kunnethAdjoint_eq a a K]
  exact key.trans (congrArg (fun t => _ ≫ _ ≫ t) e2.symm)

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [IsProper f] in
/-- The counit morphism of the Künneth map of `f × 𝟙` is the square isomorphism of the derived
pullbacks followed by the counit of `Lf^* ⊣ Rf_*`. -/
private lemma tensorBaseChangeCounitApp_mapOverBaseRight
    (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
      (pullback.fst (f ≫ a) a) (pullback.fst a a) f (isPullback_mapOverBaseRight_fst a a f).w M =
      derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ)
          (isPullback_mapOverBaseRight_fst a a f).toCommSq ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ≫
        (L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).counit.app M) := by
  simp only [tensorBaseChangeCounitApp, derivedSquareUpperStarIsoInvApp,
    derivedSquareUpperStarIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc]

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- Compact-support base change along `f` in the first factor is the mate of the composition law
of `(f × 𝟙) ≫ p₁ = p₁ ≫ f`. -/
private lemma unit_comp_map_rightDerivedLowerShriekBaseChangeMap_mapOverBaseRight
    (Y : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app
      ((R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).obj Y) ≫
      (R((f)_*[ModuleCat.{u + 1} Λ])).map ((rightDerivedLowerShriekBaseChangeMap Λ
        (isPullback_mapOverBaseRight_fst a a f)).app Y) =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (pullback.mapOverBaseRight f a a)).unit.app Y) ≫
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
          (pullback.mapOverBaseRight f a a)).inv.app _) ≫
      (rightDerivedLowerShriekSquareIso Λ (pullback.mapOverBaseRight_fst f a a)).hom.app _ ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app _ := by
  have h := unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app_of_isProper Λ
    (isPullback_mapOverBaseRight_fst a a f) Y
  simp only [rightDerivedLowerShriekSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc]
  transport_exact h

variable (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The transpose along `Lf^* ⊣ Rf_*` of the adjoint of the exceptional Künneth isomorphism of
`Rf_* M`: base change along `f`, the transpose of the Künneth map of `f × 𝟙` and the adjoint of the
exceptional Künneth isomorphism of `M`. -/
lemma leftDerivedUpperStar_map_kunnethAdjoint_comp_counit :
    (L((f)^*[ModuleCat.{u + 1} Λ])).map
        (kunnethAdjoint a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).counit.app M =
    (rightDerivedLowerShriekBaseChangeMap Λ (isPullback_mapOverBaseRight_fst a a f)).app _ ≫
      (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        ((L((pullback.mapOverBaseRight f a a)^*[ModuleCat.{u + 1} Λ])).map
            (externalProductRightDerivedLowerStarMap (ModuleCat.{u + 1} Λ) a a f M
              (dualizingComplex Λ a)) ≫
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
            (pullback.mapOverBaseRight f a a)).counit.app _) ≫
      kunnethAdjoint (f ≫ a) a M :=
  Functor.comp_eq_of_baseChange_of_naturality
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ])
    (L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ]))
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).counit.app M)
    (fun N ↦ kunnethAdjoint (f ≫ a) a N) (kunnethAdjoint_naturality (f ≫ a) a _)
    ((rightDerivedLowerShriekBaseChangeIso Λ (isPullback_mapOverBaseRight_fst a a f) _).hom)
    _ _ _ _ (tensorBaseChangeCounitApp_mapOverBaseRight M)
    (leftDerivedUpperStar_map_kunnethAdjoint _)
    (map_externalProductRightDerivedLowerStarMap_comp_counit (ModuleCat.{u + 1} Λ) a a f M
      (dualizingComplex Λ a))

/-- **The first factor**: the adjoint of the exceptional Künneth isomorphism of `Rf_* M` is the
Künneth map `Rf_* M ⊠ ω_X ⟶ R(f × 𝟙)_*(M ⊠ ω_X)`, the composition law of
`(f × 𝟙) ≫ p₁ = p₁ ≫ f` and `Rf_!` of the adjoint of the exceptional Künneth isomorphism of `M`
on `T ×_s X`. -/
theorem kunnethAdjoint_rightDerivedLowerStar :
    kunnethAdjoint a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (externalProductRightDerivedLowerStarMap (ModuleCat.{u + 1} Λ) a a f M
              (dualizingComplex Λ a) ≫
            (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
              (pullback.mapOverBaseRight f a a)).inv.app _) ≫
        (rightDerivedLowerShriekSquareIso Λ (pullback.mapOverBaseRight_fst f a a)).hom.app _ ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map (kunnethAdjoint (f ≫ a) a M) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M :=
  Adjunction.eq_map_comp_squareIso_of_counit
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]) (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (R((pullback.mapOverBaseRight f a a)_*[ModuleCat.{u + 1} Λ]))
    (R(pullback.mapOverBaseRight f a a)_![ModuleCat.{u + 1} Λ])
    (L((pullback.mapOverBaseRight f a a)^*[ModuleCat.{u + 1} Λ])) (L((f)^*[ModuleCat.{u + 1} Λ]))
    (R((f)_*[ModuleCat.{u + 1} Λ])) (R(f)_![ModuleCat.{u + 1} Λ])
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
      (pullback.mapOverBaseRight f a a))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f)
    (rightDerivedLowerShriekSquareIso Λ (pullback.mapOverBaseRight_fst f a a))
    (fun Y ↦ (rightDerivedLowerShriekBaseChangeMap Λ (isPullback_mapOverBaseRight_fst a a f)).app Y)
    (fun Y ↦ by transport_exact
      (unit_comp_map_rightDerivedLowerShriekBaseChangeMap_mapOverBaseRight (f := f) Y))
    (externalProductRightDerivedLowerStarMap (ModuleCat.{u + 1} Λ) a a f M
      (dualizingComplex Λ a)) (kunnethAdjoint (f ≫ a) a M)
    (kunnethAdjoint a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    (leftDerivedUpperStar_map_kunnethAdjoint_comp_counit M)

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
