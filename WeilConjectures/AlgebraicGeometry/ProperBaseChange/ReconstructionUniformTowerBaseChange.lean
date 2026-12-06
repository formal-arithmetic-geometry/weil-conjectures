/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.ReconstructionUniformTower
import all Mathlib.Algebra.Homology.Localization

/-!
# Inverse images and equipment for uniform local towers

Inverse-image coefficients on the members of the covers of a uniform presentation, the
inverse image of strict towers and equipment of local models.

## Main statements

- `uniformTowerPull`: derived exact inverse image of strict towers.
- `uniformLocalLevel`: the specified level maps of a local model.
- `UniformLocalEquipment`: a coherent lift of the specified local level maps.
- `uniformLocalEquipment_nonempty`: local models admit equipment.

## Implementation details

Equipment is obtained by lifting the specified level maps, which are compatible with the
derived transitions, through `CategoryTheory.exists_derivedTower_hom_of_compatible`.

## References

* Stacks Tags 099M, 099L, 09C7, 09C0
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct ChangeOfRings
namespace AlgebraicGeometry.Scheme
variable {X Y : Scheme.{u}} (g : Y ⟶ X)
  {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)

/-- The inverse-image coefficient diagram on a stratum cover. -/
abbrev uniformLocalRings := pbcAdicRings X d ⋙ adicTowerInverseImage g

/-- The actual restricted completed ring, without recompleting it. -/
abbrev uniformLocalRing := (adicTowerInverseImage g).obj (pbcAdicCompletion X d)

/-- Inverse images of the global projections form a natural cone. -/
theorem uniformLocalProjections_naturality (i j : ℕᵒᵖ) (f : i ⟶ j) :
    ((Functor.const ℕᵒᵖ).obj (uniformLocalRing g d)).map f ≫
        (adicTowerInverseImage g).map (pbcAdicProjection X d j.unop) =
      (adicTowerInverseImage g).map (pbcAdicProjection X d i.unop) ≫
        (uniformLocalRings g d).map f := by
  change 𝟙 ((adicTowerInverseImage g).obj (limit (pbcAdicRings X d))) ≫
      (adicTowerInverseImage g).map (limit.π (pbcAdicRings X d) j) =
    (adicTowerInverseImage g).map (limit.π (pbcAdicRings X d) i) ≫
      (adicTowerInverseImage g).map ((pbcAdicRings X d).map f)
  rw [Category.id_comp, ← Functor.map_comp]
  exact congrArg (adicTowerInverseImage g).map (limit.w (pbcAdicRings X d) f).symm

/-- Restricted limit projections, with their actual mapped projections as components. -/
def uniformLocalProjections :
    (Functor.const ℕᵒᵖ).obj (uniformLocalRing g d) ⟶ uniformLocalRings g d where
  app n := (adicTowerInverseImage g).map (pbcAdicProjection X d n.unop)
  naturality := uniformLocalProjections_naturality g d

/-- The restricted coefficient diagram consists of inverse images of quotient rings. -/
theorem uniformLocalRings_obj (n : ℕᵒᵖ) :
    (uniformLocalRings g d).obj n = (adicTowerInverseImage g).obj ((pbcAdicRings X d).obj n) :=
  rfl

/-- The restricted limit projections are the inverse images of the global projections. -/
theorem uniformLocalProjections_app (n : ℕᵒᵖ) :
    (uniformLocalProjections g d).app n =
      (adicTowerInverseImage g).map (pbcAdicProjection X d n.unop) := rfl

/-- The transitions of the restricted coefficient diagram are inverse images of quotients. -/
theorem uniformLocalRings_map_homOfLE (b a : ℕ) (hab : a ≤ b) :
    (uniformLocalRings g d).map (homOfLE hab).op =
      (adicTowerInverseImage g).map (pbcAdicQuotient X d b a hab) := rfl

/-- Apply exact inverse image to strict towers before derived localization. -/
abbrev uniformModuleTowerPull :=
  (Functor.whiskeringRight ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))
    (pbcModules Y (uniformLocalRing g d))).obj
      (proEtaleRingModulePullback g (pbcAdicCompletion X d)
        (uniformLocalRing g d) (Iso.refl _))

/-- Strict-tower inverse image preserves finite limits, computed at each level. -/
@[instance] theorem uniformModuleTowerPull_preservesFiniteLimits :
    PreservesFiniteLimits (uniformModuleTowerPull g d) := by
  constructor
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation
  intro n
  change PreservesLimitsOfShape J
    ((CategoryTheory.evaluation ℕᵒᵖ _).obj n ⋙
      proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
        (Iso.refl _))
  infer_instance

/-- Strict-tower inverse image preserves finite colimits, computed at each level. -/
@[instance] theorem uniformModuleTowerPull_preservesFiniteColimits :
    PreservesFiniteColimits (uniformModuleTowerPull g d) := by
  constructor
  intro J _ _
  apply preservesColimitsOfShape_of_evaluation
  intro n
  change PreservesColimitsOfShape J
    ((CategoryTheory.evaluation ℕᵒᵖ _).obj n ⋙
      proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
        (Iso.refl _))
  infer_instance

/-- Derived exact restriction of strict towers. -/
def uniformTowerPull :
    DerivedCategory (pbcTowers X (pbcAdicCompletion X d)) ⥤
      DerivedCategory (pbcTowers Y (uniformLocalRing g d)) :=
  (uniformModuleTowerPull g d).mapDerivedCategory

/-- Exact evaluation and exact inverse image commute canonically. -/
def uniformPullEvaluation (n : ℕ) :
    uniformTowerPull g d ⋙ pbcTowerEvaluation Y (uniformLocalRing g d) n ≅
      pbcTowerEvaluation X (pbcAdicCompletion X d) n ⋙
        adicTowerPullback g (pbcAdicCompletion X d) :=
  Functor.mapDerivedCategoryCompIso (uniformModuleTowerPull g d)
    ((CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y (uniformLocalRing g d))).obj (op n)) ≪≫
    Functor.mapDerivedCategoryNatIso (Iso.refl _) ≪≫
    (Functor.mapDerivedCategoryCompIso
      ((CategoryTheory.evaluation ℕᵒᵖ
        (pbcModules X (pbcAdicCompletion X d))).obj (op n))
      (proEtaleRingModulePullback g (pbcAdicCompletion X d)
        (uniformLocalRing g d) (Iso.refl _))).symm

/-- The canonical strict reduction tower of a local complex. -/
def uniformLocalTower (L : CochainComplex (pbcModules Y (uniformLocalRing g d)) ℤ) :
    DerivedCategory (pbcTowers Y (uniformLocalRing g d)) :=
  (localReductionDerived Y (uniformLocalRing g d) (uniformLocalRings g d)
    (uniformLocalProjections g d)).obj (DerivedCategory.Q.obj L)

/-- The canonical scalar unit, read as a map to each evaluation of the strict local tower. -/
def uniformLocalUnit (L : CochainComplex (pbcModules Y (uniformLocalRing g d)) ℤ) (n : ℕ) :
    DerivedCategory.Q.obj L ⟶
      (pbcTowerEvaluation Y (uniformLocalRing g d) n).obj (uniformLocalTower g d L) :=
  (pbcDerivedScalarAdjunction ((uniformLocalProjections g d).app (op n))).unit.app
      (DerivedCategory.Q.obj L) ≫
    (localReductionEvaluation Y (uniformLocalRing g d) (uniformLocalRings g d)
      (uniformLocalProjections g d) n).inv.app (DerivedCategory.Q.obj L)

/-- The specified level map from restricted evaluation to the local reduction tower.
It uses the given e_n and the canonical evaluation and scalar-restriction comparisons. -/
def uniformLocalLevel (M : AdicTower X d) {a b : ℤ}
    (L : AdicTowerLocalModel d g M a b) (n : ℕ) :
    (pbcTowerEvaluation Y (uniformLocalRing g d) n).obj ((uniformTowerPull g d).obj M.tower) ⟶
      (pbcTowerEvaluation Y (uniformLocalRing g d) n).obj
        (uniformLocalTower g d L.complex) :=
  (uniformPullEvaluation g d n).hom.app M.tower ≫
    (adicTowerPullback g (pbcAdicCompletion X d)).map (M.evaluation n).inv ≫
    (proEtaleRingRestrictionDerivedPullback g
      (pbcAdicCompletion X d) ((pbcAdicRings X d).obj (op n))
      (uniformLocalRing g d) ((uniformLocalRings g d).obj (op n))
      (pbcAdicProjection X d n) ((uniformLocalProjections g d).app (op n))
      (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)).inv.app (M.level n) ≫
    (pbcDerivedRestrict ((uniformLocalProjections g d).app (op n))).map
      (L.identification n).hom ≫
    (localReductionEvaluation Y (uniformLocalRing g d) (uniformLocalRings g d)
      (uniformLocalProjections g d) n).inv.app (DerivedCategory.Q.obj L.complex)

/-- Equipment is a coherent derived-tower isomorphism lifting precisely the specified e_n.
No choice or uniqueness of such a lift is built into this definition. -/
structure UniformLocalEquipment (M : AdicTower X d) {a b : ℤ}
    (L : AdicTowerLocalModel d g M a b) where
  comparison : (uniformTowerPull g d).obj M.tower ≅ uniformLocalTower g d L.complex
  evaluation : ∀ n : ℕ,
    (pbcTowerEvaluation Y (uniformLocalRing g d) n).map comparison.hom =
      uniformLocalLevel g d M L n

/-- The canonical quotient-linear counit, adjoint to the actual global limit projection. -/
def uniformReconstructionCounit (M : AdicTower X d) (n : ℕ) :
    (pbcDerivedExtend (pbcAdicProjection X d n)).obj
      ((uniformTowerRlim X (pbcAdicCompletion X d)).obj M.tower) ⟶ M.level n :=
  ((pbcDerivedScalarAdjunction (pbcAdicProjection X d n)).homEquiv _ _).symm
    (uniformTowerProjection X (pbcAdicCompletion X d) M.tower n ≫ (M.evaluation n).inv)

/-- The actual reconstructed object, rather than an independent limit variable. -/
def uniformReconstructionLimit (M : AdicTower X d) :
    DerivedCategory (pbcModules X (pbcAdicCompletion X d)) :=
  (uniformTowerRlim X (pbcAdicCompletion X d)).obj M.tower

/-- The type of local isomorphism families indexed by coherent equipment, with every
local model of a retained uniform presentation on the given finite stratification. -/
abbrev UniformReconstructionFamily (X : Scheme.{u})
    {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
    (S : Stratification X) :=
  ∀ (M : AdicTower X d) (W : UniformAdicTowerData d M S)
    (α : Fin S.n) (U : (S.domain α).ProEt) (f : U ⟶ ⊤_ (S.domain α).ProEt)
    (hf : W.cover α f)
    (_E : UniformLocalEquipment (U.hom ≫ S.immersion α) d M (W.model α U f hf)),
    DerivedCategory.Q.obj (W.model α U f hf).complex ≅
      (adicTowerPullback (U.hom ≫ S.immersion α) (pbcAdicCompletion X d)).obj
        (uniformReconstructionLimit d M)

/-- The evaluation comparison for inverse image on a localized complex of towers. -/
@[reassoc]
theorem uniformPullEvaluation_hom_app_Q (n : ℕ)
    (T : CochainComplex (pbcTowers X (pbcAdicCompletion X d)) ℤ) :
    (uniformPullEvaluation g d n).hom.app (DerivedCategory.Q.obj T) ≫
        (adicTowerPullback g (pbcAdicCompletion X d)).map
          (((CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj
            (op n)).mapDerivedCategoryFactors.hom.app T) ≫
        (proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
          (Iso.refl _)).mapDerivedCategoryFactors.hom.app
            ((((CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj
              (op n)).mapHomologicalComplex (.up ℤ)).obj T) =
      (pbcTowerEvaluation Y (uniformLocalRing g d) n).map
          ((uniformModuleTowerPull g d).mapDerivedCategoryFactors.hom.app T) ≫
        ((CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y (uniformLocalRing g d))).obj
          (op n)).mapDerivedCategoryFactors.hom.app
            (((uniformModuleTowerPull g d).mapHomologicalComplex (.up ℤ)).obj T) := by
  have he : uniformPullEvaluation g d n = Functor.mapDerivedCategorySquareIso
      (F₁ := uniformModuleTowerPull g d)
      (F₂ := (CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y (uniformLocalRing g d))).obj (op n))
      (G₁ := (CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj (op n))
      (G₂ := proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
        (Iso.refl _))
      (Iso.refl _) := rfl
  have hs : Functor.squareChainMap
      (F₁ := uniformModuleTowerPull g d)
      (F₂ := (CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y (uniformLocalRing g d))).obj (op n))
      (G₁ := (CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj (op n))
      (G₂ := proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
        (Iso.refl _))
      (Iso.refl _).hom T = 𝟙 _ := by
    ext
    simp
  rw [he, Functor.mapDerivedCategorySquareIso_hom_app_Q, hs]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The inverse-image evaluation comparisons intertwine the derived tower transitions. -/
@[reassoc]
theorem uniformPullEvaluation_transition
    (N : DerivedCategory (pbcTowers X (pbcAdicCompletion X d))) (b a : ℕ) (hab : a ≤ b) :
    (pbcTowerTransition Y (uniformLocalRing g d) b a hab).app ((uniformTowerPull g d).obj N) ≫
        (uniformPullEvaluation g d a).hom.app N =
      (uniformPullEvaluation g d b).hom.app N ≫
        (adicTowerPullback g (pbcAdicCompletion X d)).map
          ((pbcTowerTransition X (pbcAdicCompletion X d) b a hab).app N) := by
  have key : Functor.whiskerLeft (uniformTowerPull g d)
        (pbcTowerTransition Y (uniformLocalRing g d) b a hab) ≫ (uniformPullEvaluation g d a).hom =
      (uniformPullEvaluation g d b).hom ≫ Functor.whiskerRight
        (pbcTowerTransition X (pbcAdicCompletion X d) b a hab)
        (adicTowerPullback g (pbcAdicCompletion X d)) := by
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (pbcTowers X (pbcAdicCompletion X d)) (.up ℤ))
    intro T
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    rw [← cancel_mono ((adicTowerPullback g (pbcAdicCompletion X d)).map
      (((CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj
        (op a)).mapDerivedCategoryFactors.hom.app T) ≫
      (proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
        (Iso.refl _)).mapDerivedCategoryFactors.hom.app
          ((((CategoryTheory.evaluation ℕᵒᵖ (pbcModules X (pbcAdicCompletion X d))).obj
            (op a)).mapHomologicalComplex (.up ℤ)).obj T))]
    simp only [Category.assoc]
    rw [uniformPullEvaluation_hom_app_Q, ← Functor.map_comp_assoc]
    erw [derivedTowerTransition_app_Q b a hab T]
    rw [Functor.map_comp, Category.assoc]
    erw [Functor.mapDerivedCategoryFactors_hom_naturality]
    rw [uniformPullEvaluation_hom_app_Q_assoc, ← NatTrans.naturality_assoc]
    congr 1
    exact derivedTowerTransition_app_Q b a hab
      (((uniformModuleTowerPull g d).mapHomologicalComplex (.up ℤ)).obj T)
  exact congrArg (fun τ ↦ τ.app N) key

/-- The specified level maps are compatible with the derived tower transitions. -/
theorem uniformLocalLevel_transition (M : AdicTower X d) {a b : ℤ}
    (L : AdicTowerLocalModel d g M a b) (n : ℕ) :
    uniformLocalLevel g d M L (n + 1) ≫
        (pbcTowerTransition Y (uniformLocalRing g d) (n + 1) n (Nat.le_succ n)).app
          (uniformLocalTower g d L.complex) =
      (pbcTowerTransition Y (uniformLocalRing g d) (n + 1) n (Nat.le_succ n)).app
          ((uniformTowerPull g d).obj M.tower) ≫ uniformLocalLevel g d M L n := by
  dsimp only [uniformLocalLevel, uniformLocalTower]
  simp only [Category.assoc]
  rw [localReductionEvaluation_transition, uniformPullEvaluation_transition_assoc]
  congr 1
  have hT : (pbcTowerTransition X (pbcAdicCompletion X d) (n + 1) n (Nat.le_succ n)).app
        M.tower ≫ (M.evaluation n).inv =
      (M.evaluation (n + 1)).inv ≫ (pbcDerivedRestrict (pbcAdicProjection X d (n + 1))).map
        (adicTowerSemilinearTransition X d M.level M.normalization (n + 1) n (Nat.le_succ n)) ≫
        (pbcDerivedRestrictComp (pbcAdicProjection X d (n + 1))
          (pbcAdicQuotient X d (n + 1) n (Nat.le_succ n)) (pbcAdicProjection X d n)
          (pbcAdicProjection_comp X d (n + 1) n (Nat.le_succ n))).hom.app (M.level n) := by
    rw [Iso.eq_inv_comp, ← reassoc_of% (M.transition (n + 1) n (Nat.le_succ n))]
    simp
  slice_rhs 1 2 => rw [← Functor.map_comp, hT]
  simp only [Functor.map_comp, Category.assoc]
  congr 1
  simp only [uniformLocalProjections_app, uniformLocalRings_map_homOfLE, uniformLocalRings_obj,
    uniformLocalRing]
  rw [restrictionDerivedPullback_comp_assoc]
  have hn := (proEtaleRingRestrictionDerivedPullback g (pbcAdicCompletion X d)
    ((pbcAdicRings X d).obj (op (n + 1))) ((adicTowerInverseImage g).obj (pbcAdicCompletion X d))
    ((adicTowerInverseImage g).obj ((pbcAdicRings X d).obj (op (n + 1))))
    (pbcAdicProjection X d (n + 1)) ((adicTowerInverseImage g).map (pbcAdicProjection X d (n + 1)))
    (Iso.refl _) (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).inv.naturality
      (adicTowerSemilinearTransition X d M.level M.normalization (n + 1) n (Nat.le_succ n))
  erw [reassoc_of% hn]
  congr 1
  have hr := (pbcDerivedRestrictComp
    ((adicTowerInverseImage g).map (pbcAdicProjection X d (n + 1)))
    ((adicTowerInverseImage g).map (pbcAdicQuotient X d (n + 1) n (Nat.le_succ n)))
    ((adicTowerInverseImage g).map (pbcAdicProjection X d n))
    (by rw [← Functor.map_comp, pbcAdicProjection_comp])).hom.naturality (L.identification n).hom
  have hcomp := congrArg (pbcDerivedRestrict
    ((adicTowerInverseImage g).map (pbcAdicProjection X d (n + 1)))).map
      (L.compatible (n + 1) n (Nat.le_succ n))
  dsimp only [adicTowerRestrictedTransition] at hcomp
  simp only [Functor.map_comp, Category.assoc] at hcomp
  erw [← reassoc_of% hr]
  erw [reassoc_of% hcomp]
  rfl

/-- Every local model carries coherent equipment lifting its specified level maps. -/
theorem uniformLocalEquipment_nonempty (M : AdicTower X d) {a b : ℤ}
    (L : AdicTowerLocalModel d g M a b) : Nonempty (UniformLocalEquipment g d M L) := by
  obtain ⟨F, hF⟩ := exists_derivedTower_hom_of_compatible.{u + 1} _ _
    (uniformLocalLevel g d M L) (uniformLocalLevel_transition g d M L)
  have (n : ℕ) : IsIso (uniformLocalLevel g d M L n) := by
    dsimp only [uniformLocalLevel]
    infer_instance
  have : IsIso F := derivedTower_isIso_of_evaluation F (fun n ↦ by
    rw [hF n]
    infer_instance)
  exact ⟨⟨asIso F, hF⟩⟩

end AlgebraicGeometry.Scheme
