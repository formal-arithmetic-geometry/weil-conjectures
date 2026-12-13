/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.ReconstructionUniformTowerRlimIsIso
public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.UniformLocalCompletionTermScalarPullback
import all Mathlib.Algebra.Homology.Localization
import WeilConjectures.AlgebraicGeometry.ProperBaseChange.UniformLocalCompletionTermKFlat
public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.UniformLocalCompletionTermComplete
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSiteFiniteFree
import WeilConjectures.Algebra.Homology.BoundedFlatIndependentCoefficients
import all WeilConjectures.CategoryTheory.Exact.ExactEquivalenceDerivedSquares
import WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
import WeilConjectures.AlgebraicGeometry.ProperBaseChange.UniformLocalRingComplete
import WeilConjectures.AlgebraicGeometry.Relative.RelativeCompletedModuleRealizationLocalModel
import WeilConjectures.AlgebraicGeometry.Adic.AdicLisseLocalModelUniqueness
import WeilConjectures.AlgebraicGeometry.ProEtaleSliceLinearIso
import WeilConjectures.RingTheory.AdicCompletionFinite
import WeilConjectures.RingTheory.FiniteFreeProjectiveResolution
import Mathlib.CategoryTheory.Abelian.Projective.Extend
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Locality of the derived completion map of a uniform local tower

Exact inverse image along a morphism whose inverse image preserves limits of towers commutes
with the derived completion map `localReductionCompletion` of `ReconstructionUniformTower`,
in the sense that invertibility of the completion map of the inverse image implies
invertibility of the inverse image of the completion map.

## Main statements

- `localReductionCompletion_isIso_pullback_of_preservesLimitsOfShape`: the locality statement
  for an inverse image preserving limits of towers.
- `localReductionCompletion_isIso_pullback`: the locality statement for a pro-étale object.
- `uniformLocalCompletion_pullback_isIso_of_adicLisseLocalModel`: the derived completion map
  of a module which is locally a completed constant module is invertible on the trivializing
  pro-étale objects.
- `uniformLocalRing_pullback_localReductionComplete`: the coefficient ring on such an object is
  complete for its reduction tower.
- `exists_realization_pullback_iso_of_adicLisseLocalModel`: on such an object the module is the
  completed constant realization of a finite module over the completion of `A`.
- `exists_finiteFree_resolution_of_pullback_iso`: the realization of a finite module is
  represented by a bounded above complex of finite free modules.
- `exists_finiteFree_resolution_of_adicLisseLocalModel`: such a module is represented by a
  bounded above complex of finite free modules.

## Implementation details

Inverse image commutes with the derived limit (`localPullRlimComparison`, the mate of the
commutation `localPullConstIso` of constant towers with inverse image) and, on K-flat
complexes with flat terms, with the strict reduction tower (`localReductionPullComparison`).
The compatibility with the maps from constant towers is checked on such representatives
(`localReductionPullbackCompatible`).

On a trivializing object the module is the completed constant module `lim (N ⊗ Rₙ)` of an
`I`-adically complete module `N`, which is finite over the completion of `A`. Two local models
for the same quotient system are isomorphic over the trivializing object, linearly over the
completed coefficients, since the residues of completed scalars lift locally to constant
sections; so the module agrees with the exact completed constant realization of `N` there
(`IsAdicLisseLocalModel.exists_linearIso`, `proEtaleRingModulePullback_nonempty_iso_of_over`).
A resolution of `N` by finite free modules then gives a bounded above complex of finite free
modules quasi-isomorphic to it. On such a complex the derived completion map is invertible
(`localReductionCompletion_isIso_of_kFlat`), since finite free modules are complete as soon as
the coefficient ring is. The coefficient ring is complete because the inverse image of the
completed constant ring along `V ⟶ X` is the limit of the inverse images of its finite
quotients, which are constant sheaves with surjective transitions.

## References

* Stacks Tags 099M, 0D6D and 0G7E
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct ChangeOfRings
namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)

section Pullback

variable {T : Scheme.{u}} (O : Sheaf (ProEt.topology T) CommRingCat.{u + 1})
  {Z : Scheme.{u}} (h : Z ⟶ T)

/-- Exact inverse image of modules, with exactly the inverse-image coefficient sheaf. -/
abbrev localPullModule :
    pbcModules T O ⥤ pbcModules Z ((adicTowerInverseImage h).obj O) :=
  proEtaleRingModulePullback h O ((adicTowerInverseImage h).obj O) (Iso.refl _)

/-- Exact inverse image of strict towers of modules, computed at each level. -/
abbrev localPullTowerModule :
    pbcTowers T O ⥤ pbcTowers Z ((adicTowerInverseImage h).obj O) :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).obj (localPullModule O h)

/-- Strict-tower inverse image preserves finite limits. -/
@[instance] theorem localPullTowerModule_preservesFiniteLimits :
    PreservesFiniteLimits (localPullTowerModule O h) := by
  constructor
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation
  intro n
  exact inferInstanceAs (PreservesLimitsOfShape J
    ((CategoryTheory.evaluation ℕᵒᵖ _).obj n ⋙ localPullModule O h))

/-- Strict-tower inverse image preserves finite colimits. -/
@[instance] theorem localPullTowerModule_preservesFiniteColimits :
    PreservesFiniteColimits (localPullTowerModule O h) := by
  constructor
  intro J _ _
  apply preservesColimitsOfShape_of_evaluation
  intro n
  exact inferInstanceAs (PreservesColimitsOfShape J
    ((CategoryTheory.evaluation ℕᵒᵖ _).obj n ⋙ localPullModule O h))

/-- Derived exact inverse image of strict towers. -/
abbrev localPullTower :
    DerivedCategory (pbcTowers T O) ⥤
      DerivedCategory (pbcTowers Z ((adicTowerInverseImage h).obj O)) :=
  (localPullTowerModule O h).mapDerivedCategory

/-- Constant towers commute with exact inverse image of modules. -/
def localPullConstStrictIso :
    localPullModule O h ⋙ uniformConstantTower Z ((adicTowerInverseImage h).obj O) ≅
      uniformConstantTower T O ⋙ localPullTowerModule O h :=
  NatIso.ofComponents
    (fun K ↦ (Functor.constComp ℕᵒᵖ K (localPullModule O h)).symm) (fun _ ↦ by
      ext : 2
      simp)

/-- Derived constant towers commute with exact inverse image. -/
def localPullConstIso :
    adicTowerPullback h O ⋙
        (uniformConstantTower Z ((adicTowerInverseImage h).obj O)).mapDerivedCategory ≅
      (uniformConstantTower T O).mapDerivedCategory ⋙ localPullTower O h :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    Functor.mapDerivedCategoryNatIso (localPullConstStrictIso O h) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

/-- The base change comparison `h^* Rlim ⟶ Rlim h^*`, mate of `localPullConstIso`. -/
def localPullRlimComparison :
    uniformTowerRlim T O ⋙ adicTowerPullback h O ⟶
      localPullTower O h ⋙ uniformTowerRlim Z ((adicTowerInverseImage h).obj O) :=
  mateEquiv (uniformTowerAdjunction T O)
    (uniformTowerAdjunction Z ((adicTowerInverseImage h).obj O)) (localPullConstIso O h).hom

/-- If inverse image preserves limits of towers, it commutes with derived limits. -/
theorem localPullRlimComparison_isIso
    [PreservesLimitsOfShape ℕᵒᵖ (proEtaleSheafInverseImage h AddCommGrpCat.{u + 1})]
    (N : DerivedCategory (pbcTowers T O)) :
    IsIso ((localPullRlimComparison O h).app N) := by
  have := proEtaleRingModulePullback_preservesLimitsOfShape h O
    ((adicTowerInverseImage h).obj O) (Iso.refl _) ℕᵒᵖ
  have := pbcModules_hasExactLimitsOfShape_discrete_nat Z ((adicTowerInverseImage h).obj O)
  exact ExactProductsRoos.isIso_derivedBaseChange_constLimAdj_app
    (localPullModule O h) (localPullConstStrictIso O h) (fun _ _ ↦ rfl) N


variable (Rₙ : ℕᵒᵖ ⥤ Sheaf (ProEt.topology T) CommRingCat.{u + 1})
  (ρ : (Functor.const ℕᵒᵖ).obj O ⟶ Rₙ)

/-- The inverse images of the coefficient projections `O ⟶ Rₙ`, as a cone over the
inverse-image coefficient diagram. -/
def localReductionPullbackProjections {Z : Scheme.{u}} (h : Z ⟶ T) :
    (Functor.const ℕᵒᵖ).obj ((adicTowerInverseImage h).obj O) ⟶
      Rₙ ⋙ adicTowerInverseImage h where
  app n := (adicTowerInverseImage h).map (ρ.app n)
  naturality i j f := by
    have hρ := ρ.naturality f
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at hρ
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
      Functor.comp_map, Category.id_comp, ← Functor.map_comp, ← hρ]

/-- The reduction towers commute with exact inverse image: the comparison from the
reduction tower of the inverse image to the inverse image of the reduction tower. -/
def localReductionPullComparison :
    localPullModule O h ⋙ localReductionModuleTower Z ((adicTowerInverseImage h).obj O)
        (Rₙ ⋙ adicTowerInverseImage h) (localReductionPullbackProjections O Rₙ ρ h) ⟶
      localReductionModuleTower T O Rₙ ρ ⋙ localPullTowerModule O h where
  app M := NatTrans.ofOpSequence
    (fun n ↦ (pbcExtendRestrictPullback h (ρ.app (op n))).app M) (fun n ↦ by
      have hc : ρ.app (op (n + 1)) ≫ Rₙ.map (homOfLE (Nat.le_succ n)).op = ρ.app (op n) := by
        simpa using (ρ.naturality (homOfLE (Nat.le_succ n)).op).symm
      have hc' : (adicTowerInverseImage h).map (ρ.app (op (n + 1))) ≫
          (adicTowerInverseImage h).map (Rₙ.map (homOfLE (Nat.le_succ n)).op) =
            (adicTowerInverseImage h).map (ρ.app (op n)) := by
        rw [← Functor.map_comp, hc]
      obtain ⟨t, -, hstep⟩ := localReductionStep_eq_adjunct T O Rₙ ρ n hc
      obtain ⟨t', -, hstep'⟩ := localReductionStep_eq_adjunct Z ((adicTowerInverseImage h).obj O)
        (Rₙ ⋙ adicTowerInverseImage h) (localReductionPullbackProjections O Rₙ ρ h) n hc'
      simp only [localReductionModuleTower, Functor.flip_obj_map,
        Functor.ofOpSequence_map_homOfLE_succ, Functor.comp_obj, Functor.flip_obj_obj,
        Functor.whiskeringRight_obj_obj, Functor.comp_map]
      exact pbcExtendRestrictPullback_transition h _ _ _ hc hc' M _ (t.app M)
        (congrArg (fun τ ↦ τ.app M) hstep) (localReductionStep_unit T O Rₙ ρ n M) _
        (t'.app ((localPullModule O h).obj M))
        (congrArg (fun τ ↦ τ.app ((localPullModule O h).obj M)) hstep')
        (localReductionStep_unit Z _ _ (localReductionPullbackProjections O Rₙ ρ h) n
          ((localPullModule O h).obj M)))
  naturality M N f := by
    apply NatTrans.ext
    funext n
    exact (pbcExtendRestrictPullback h (ρ.app n)).naturality f

/-- The reduction tower comparison is invertible. -/
instance localReductionPullComparison_isIso :
    IsIso (localReductionPullComparison O h Rₙ ρ) := by
  have (M : pbcModules T O) : IsIso ((localReductionPullComparison O h Rₙ ρ).app M) := by
    have (n : ℕᵒᵖ) : IsIso (((localReductionPullComparison O h Rₙ ρ).app M).app n) := by
      exact (inferInstance : IsIso ((pbcExtendRestrictPullback h (ρ.app (op n.unop))).app M))
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The reduction tower comparison carries the scalar-extension units of the inverse image to
the inverse images of the scalar-extension units. -/
theorem localReductionPullComparison_unit (M : pbcModules T O) :
    (localReductionConstantUnit Z ((adicTowerInverseImage h).obj O)
        (Rₙ ⋙ adicTowerInverseImage h) (localReductionPullbackProjections O Rₙ ρ h)).app
          ((localPullModule O h).obj M) ≫
        (localReductionPullComparison O h Rₙ ρ).app M =
      (localPullConstStrictIso O h).hom.app M ≫
        (localPullTowerModule O h).map ((localReductionConstantUnit T O Rₙ ρ).app M) := by
  apply NatTrans.ext
  funext n
  simp only [NatTrans.comp_app, localReductionConstantUnit, localReductionPullComparison,
    NatTrans.ofOpSequence_app, localPullConstStrictIso, NatIso.ofComponents_hom_app,
    Iso.symm_hom, Functor.constComp_inv_app, Functor.whiskeringRight_obj_map,
    Functor.whiskerRight_app, Category.id_comp]
  exact pbcExtendRestrictPullback_unit h (ρ.app n) M


/-- The constant-tower comparison for inverse image on a localized complex. -/
@[reassoc]
theorem localPullConstIso_hom_app_Q (P : CochainComplex (pbcModules T O) ℤ) :
    (localPullConstIso O h).hom.app (DerivedCategory.Q.obj P) ≫
        (localPullTower O h).map
          ((uniformConstantTower T O).mapDerivedCategoryFactors.hom.app P) ≫
        (localPullTowerModule O h).mapDerivedCategoryFactors.hom.app
          (((uniformConstantTower T O).mapHomologicalComplex (.up ℤ)).obj P) =
      (uniformConstantTower Z ((adicTowerInverseImage h).obj O)).mapDerivedCategory.map
          ((localPullModule O h).mapDerivedCategoryFactors.hom.app P) ≫
        (uniformConstantTower Z ((adicTowerInverseImage h).obj O)).mapDerivedCategoryFactors.hom.app
          (((localPullModule O h).mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (localPullConstStrictIso O h).hom (.up ℤ)).app P) := by
  rw [← cancel_mono (DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
    (Iso.refl (uniformConstantTower T O ⋙ localPullTowerModule O h)) (.up ℤ)).hom.app P))]
  simp only [localPullConstIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, Category.assoc]
  rw [Functor.mapDerivedCategoryCompIso_fac]
  rw [Functor.mapDerivedCategoryNatIso_fac]
  rw [Iso.inv_hom_id_app_assoc]
  simp only [← Functor.map_comp]
  congr 3


/-- The cochain counit of the derived reduction tower is invertible on K-flat complexes. -/
theorem localReductionComplexCounit_isIso (P : CochainComplex (pbcModules T O) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients (R := O) P) :
    IsIso (localReductionComplexCounit T O Rₙ ρ P) := by
  rw [localReductionComplexCounit, cochainCounit_app_eq]
  exact (localReductionDerivedData T O Rₙ ρ).kFlat P hP


/-- The strict reduction tower comparison on a complex. -/
def localReductionPullComparisonComplex (P : CochainComplex (pbcModules T O) ℤ) :
    ((localReductionModuleTower Z ((adicTowerInverseImage h).obj O)
        (Rₙ ⋙ adicTowerInverseImage h)
          (localReductionPullbackProjections O Rₙ ρ h)).mapHomologicalComplex (.up ℤ)).obj
          (((localPullModule O h).mapHomologicalComplex (.up ℤ)).obj P) ⟶
      ((localPullTowerModule O h).mapHomologicalComplex (.up ℤ)).obj
        (((localReductionModuleTower T O Rₙ ρ).mapHomologicalComplex (.up ℤ)).obj P) :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).hom.app P ≫
    (NatTrans.mapHomologicalComplex (localReductionPullComparison O h Rₙ ρ) (.up ℤ)).app P ≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).inv.app P

/-- The strict reduction tower comparison on a complex is invertible. -/
instance (P : CochainComplex (pbcModules T O) ℤ) :
    IsIso (localReductionPullComparisonComplex O h Rₙ ρ P) := by
  have : IsIso ((NatTrans.mapHomologicalComplex (localReductionPullComparison O h Rₙ ρ)
      (.up ℤ)).app P) := inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex
        (asIso (localReductionPullComparison O h Rₙ ρ)) (.up ℤ)).hom.app P))
  dsimp only [localReductionPullComparisonComplex]
  infer_instance

/-- The strict constant-tower comparison on a complex. -/
def localPullConstStrictComplex (P : CochainComplex (pbcModules T O) ℤ) :
    ((uniformConstantTower Z ((adicTowerInverseImage h).obj O)).mapHomologicalComplex
          (.up ℤ)).obj (((localPullModule O h).mapHomologicalComplex (.up ℤ)).obj P) ⟶
      ((localPullTowerModule O h).mapHomologicalComplex (.up ℤ)).obj
        (((uniformConstantTower T O).mapHomologicalComplex (.up ℤ)).obj P) :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).hom.app P ≫
    (NatTrans.mapHomologicalComplex (localPullConstStrictIso O h).hom (.up ℤ)).app P ≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).inv.app P

/-- The strict reduction tower comparison carries the strict scalar-extension units of the
inverse image of a complex to the inverse images of the strict units. -/
theorem localReductionPullComparisonComplex_unit (P : CochainComplex (pbcModules T O) ℤ) :
    (NatTrans.mapHomologicalComplex (localReductionConstantUnit Z
        ((adicTowerInverseImage h).obj O) (Rₙ ⋙ adicTowerInverseImage h)
        (localReductionPullbackProjections O Rₙ ρ h)) (.up ℤ)).app
          (((localPullModule O h).mapHomologicalComplex (.up ℤ)).obj P) ≫
        localReductionPullComparisonComplex O h Rₙ ρ P =
      localPullConstStrictComplex O h P ≫
        ((localPullTowerModule O h).mapHomologicalComplex (.up ℤ)).map
          ((NatTrans.mapHomologicalComplex (localReductionConstantUnit T O Rₙ ρ)
            (.up ℤ)).app P) := by
  ext i : 1
  simp only [localReductionPullComparisonComplex, localPullConstStrictComplex,
    HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapHomologicalComplexCompIso_hom_app_f, Functor.mapHomologicalComplexCompIso_inv_app_f,
    Functor.mapHomologicalComplex_map_f, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app]
  exact localReductionPullComparison_unit O h Rₙ ρ (P.X i)

/-- The strict constant-tower comparison on a complex is the mapped constant comparison. -/
theorem localPullConstStrictComplex_eq (P : CochainComplex (pbcModules T O) ℤ) :
    DerivedCategory.Q.map (localPullConstStrictComplex O h P) =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (localPullConstStrictIso O h).hom (.up ℤ)).app P) := by
  congr 1

/-- On a K-flat complex with flat terms, the derived reduction tower commutes with exact
inverse image, compatibly with the maps from the constant towers. -/
theorem localReductionConstantMap_pullback_kFlat (P : CochainComplex (pbcModules T O) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients (R := O) P)
    (hflat : ∀ n : ℤ, SheafOfModules.IsFlatOnSite (J := ProEt.topology T) (R := O) (P.X n)) :
    ∃ Φ : (localPullTower O h).obj
        ((localReductionDerived T O Rₙ ρ).obj (DerivedCategory.Q.obj P)) ≅
        (localReductionDerived Z ((adicTowerInverseImage h).obj O) (Rₙ ⋙ adicTowerInverseImage h)
          (localReductionPullbackProjections O Rₙ ρ h)).obj
            ((adicTowerPullback h O).obj (DerivedCategory.Q.obj P)),
      (localPullConstIso O h).hom.app (DerivedCategory.Q.obj P) ≫
          (localPullTower O h).map
            ((localReductionConstantMap T O Rₙ ρ).app (DerivedCategory.Q.obj P)) ≫ Φ.hom =
        (localReductionConstantMap Z ((adicTowerInverseImage h).obj O)
          (Rₙ ⋙ adicTowerInverseImage h) (localReductionPullbackProjections O Rₙ ρ h)).app
            ((adicTowerPullback h O).obj (DerivedCategory.Q.obj P)) := by
  have hFP := (proEtaleRingModulePullback_isKFlat h O _ (Iso.refl _) P hP hflat).1
  have := localReductionComplexCounit_isIso O Rₙ ρ P hP
  have := localReductionComplexCounit_isIso ((adicTowerInverseImage h).obj O)
    (Rₙ ⋙ adicTowerInverseImage h) (localReductionPullbackProjections O Rₙ ρ h)
    (((localPullModule O h).mapHomologicalComplex (.up ℤ)).obj P) hFP
  refine ⟨(localPullTower O h).mapIso (asIso (localReductionComplexCounit T O Rₙ ρ P)) ≪≫
    (localPullTowerModule O h).mapDerivedCategoryFactors.app _ ≪≫
    (DerivedCategory.Q.mapIso (asIso (localReductionPullComparisonComplex O h Rₙ ρ P))).symm ≪≫
    (asIso (localReductionComplexCounit _ _ _ (localReductionPullbackProjections O Rₙ ρ h)
      (((localPullModule O h).mapHomologicalComplex (.up ℤ)).obj P))).symm ≪≫
    (localReductionDerived _ _ _ (localReductionPullbackProjections O Rₙ ρ h)).mapIso
      ((localPullModule O h).mapDerivedCategoryFactors.app P).symm, ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, asIso_inv,
    Iso.app_hom, Functor.mapIso_inv, Iso.app_inv]
  rw [← cancel_mono ((localReductionDerived _ _ _ (localReductionPullbackProjections O Rₙ ρ h)).map
      ((localPullModule O h).mapDerivedCategoryFactors.hom.app P) ≫
    localReductionComplexCounit _ _ _ (localReductionPullbackProjections O Rₙ ρ h)
      (((localPullModule O h).mapHomologicalComplex (.up ℤ)).obj P))]
  have htail := (localReductionDerived _ _ _
    (localReductionPullbackProjections O Rₙ ρ h)).mapIso
      ((localPullModule O h).mapDerivedCategoryFactors.app P) |>.inv_hom_id_assoc
      (localReductionComplexCounit _ _ _ (localReductionPullbackProjections O Rₙ ρ h)
        (((localPullModule O h).mapHomologicalComplex (.up ℤ)).obj P))
  simp only [Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom] at htail
  simp only [Category.assoc, htail, IsIso.inv_hom_id, Category.comp_id]
  rw [← (localReductionConstantMap _ _ _
      (localReductionPullbackProjections O Rₙ ρ h)).naturality_assoc,
    ← Functor.map_comp_assoc, localReductionConstantMap_app_Q,
    Functor.map_comp_assoc, Functor.mapDerivedCategoryFactors_hom_naturality_assoc,
    localPullConstIso_hom_app_Q_assoc]
  simp only [Functor.comp_obj]
  rw [localReductionConstantMap_app_Q]
  congr 2
  rw [← localPullConstStrictComplex_eq, ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc,
    ← localReductionPullComparisonComplex_unit, Category.assoc, IsIso.hom_inv_id, Category.comp_id]



/-- The derived reduction tower commutes with exact inverse image, compatibly with the maps
from the constant towers: a predicate on an object, invariant under isomorphism. -/
def LocalReductionPullbackCompatible (K : DerivedCategory (pbcModules T O)) : Prop :=
  ∃ Φ : (localPullTower O h).obj ((localReductionDerived T O Rₙ ρ).obj K) ≅
      (localReductionDerived Z ((adicTowerInverseImage h).obj O) (Rₙ ⋙ adicTowerInverseImage h)
        (localReductionPullbackProjections O Rₙ ρ h)).obj ((adicTowerPullback h O).obj K),
    (localPullConstIso O h).hom.app K ≫
        (localPullTower O h).map ((localReductionConstantMap T O Rₙ ρ).app K) ≫ Φ.hom =
      (localReductionConstantMap Z ((adicTowerInverseImage h).obj O)
        (Rₙ ⋙ adicTowerInverseImage h) (localReductionPullbackProjections O Rₙ ρ h)).app
          ((adicTowerPullback h O).obj K)

/-- The compatibility of the derived reduction tower with inverse image is invariant under
isomorphism. -/
theorem LocalReductionPullbackCompatible.of_iso {K K' : DerivedCategory (pbcModules T O)}
    (e : K ≅ K') (hK : LocalReductionPullbackCompatible O h Rₙ ρ K) :
    LocalReductionPullbackCompatible O h Rₙ ρ K' := by
  obtain ⟨Φ, hΦ⟩ := hK
  refine ⟨(localPullTower O h).mapIso ((localReductionDerived T O Rₙ ρ).mapIso e.symm) ≪≫ Φ ≪≫
    (localReductionDerived _ _ _ (localReductionPullbackProjections O Rₙ ρ h)).mapIso
      ((adicTowerPullback h O).mapIso e), ?_⟩
  have h₁ := (localReductionConstantMap T O Rₙ ρ).naturality e.inv
  have h₂ := (localPullConstIso O h).hom.naturality e.inv
  have h₃ := (localReductionConstantMap _ _ _
    (localReductionPullbackProjections O Rₙ ρ h)).naturality ((adicTowerPullback h O).map e.hom)
  simp only [Functor.comp_map] at h₂
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Functor.map_comp_assoc, ← h₁, Functor.map_comp_assoc, ← reassoc_of% h₂,
    reassoc_of% hΦ, ← h₃, ← Functor.map_comp_assoc, ← Functor.map_comp, e.inv_hom_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The derived reduction tower commutes with exact inverse image, compatibly with the maps
from the constant towers. -/
theorem localReductionPullbackCompatible (K : DerivedCategory (pbcModules T O)) :
    LocalReductionPullbackCompatible O h Rₙ ρ K := by
  let : HasSheafify (ProEt.topology T) AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbSheafify.{u, 0} T
  let : (ProEt.topology T).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbLocallyBijective.{u, 0} T
  let : EssentiallySmall.{u + 1} T.ProEt := essentiallySmallSelf.{0, u, u + 1} _
  obtain ⟨P, s, hP, hflat, hs, -⟩ :=
    CochainComplex.exists_isKFlatResolutionIndependentCoefficients (R := O)
      (DerivedCategory.Q.objPreimage K)
  refine LocalReductionPullbackCompatible.of_iso O h Rₙ ρ
    (asIso (DerivedCategory.Q.map s) ≪≫ DerivedCategory.Q.objObjPreimageIso K)
    (localReductionConstantMap_pullback_kFlat O h Rₙ ρ P hP fun n ↦ ?_)
  let := SheafOfModules.isMonoidal_W_independentCoefficients O
  let := SheafOfModules.monoidalCategory O
  exact (exactFunctor _ _).prop_of_iso
    (SheafOfModules.siteSheafTensorRightIso O (P.X n)).symm (hflat n)

/-- Exact inverse image, if it preserves limits of towers, carries the derived completion map
to an invertible map, as soon as the derived completion map of the inverse image, for the
inverse-image coefficients, is invertible. -/
theorem localReductionCompletion_isIso_pullback_of_preservesLimitsOfShape
    [PreservesLimitsOfShape ℕᵒᵖ (proEtaleSheafInverseImage h AddCommGrpCat.{u + 1})]
    (K : DerivedCategory (pbcModules T O))
    (hK : IsIso ((localReductionCompletion Z ((adicTowerInverseImage h).obj O)
      (Rₙ ⋙ adicTowerInverseImage h) (localReductionPullbackProjections O Rₙ ρ h)).app
        ((adicTowerPullback h O).obj K))) :
    IsIso ((adicTowerPullback h O).map ((localReductionCompletion T O Rₙ ρ).app K)) := by
  obtain ⟨Φ, hΦ⟩ := localReductionPullbackCompatible O h Rₙ ρ K
  have := localPullRlimComparison_isIso O h ((localReductionDerived T O Rₙ ρ).obj K)
  have hn := (localPullRlimComparison O h).naturality ((localReductionConstantMap T O Rₙ ρ).app K)
  simp only [Functor.comp_map] at hn
  have key : (adicTowerPullback h O).map ((localReductionCompletion T O Rₙ ρ).app K) ≫
      (localPullRlimComparison O h).app ((localReductionDerived T O Rₙ ρ).obj K) ≫
      (uniformTowerRlim Z ((adicTowerInverseImage h).obj O)).map Φ.hom =
      (localReductionCompletion Z ((adicTowerInverseImage h).obj O)
        (Rₙ ⋙ adicTowerInverseImage h) (localReductionPullbackProjections O Rₙ ρ h)).app
          ((adicTowerPullback h O).obj K) := by
    simp only [localReductionCompletion, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.map_comp, Category.assoc, ← hΦ]
    rw [reassoc_of% hn, ← Category.assoc, localPullRlimComparison, unit_mateEquiv]
    simp only [Category.assoc, Functor.id_obj]
  rw [← key] at hK
  exact IsIso.of_isIso_comp_right _
    ((localPullRlimComparison O h).app ((localReductionDerived T O Rₙ ρ).obj K) ≫
      (uniformTowerRlim Z ((adicTowerInverseImage h).obj O)).map Φ.hom)

/-- Exact inverse image to a pro-étale object carries the derived completion map to an
invertible map, as soon as the derived completion map of the inverse image, for the
inverse-image coefficients, is invertible. -/
theorem localReductionCompletion_isIso_pullback (V : T.ProEt)
    (K : DerivedCategory (pbcModules T O))
    (hK : IsIso ((localReductionCompletion V.left ((adicTowerInverseImage V.hom).obj O)
      (Rₙ ⋙ adicTowerInverseImage V.hom) (localReductionPullbackProjections O Rₙ ρ V.hom)).app
        ((adicTowerPullback V.hom O).obj K))) :
    IsIso ((adicTowerPullback V.hom O).map ((localReductionCompletion T O Rₙ ρ).app K)) := by
  have : WeaklyEtale V.hom := V.prop
  have hV : PreservesLimitsOfShape ℕᵒᵖ (proEtaleSheafInverseImage V.hom AddCommGrpCat.{u + 1}) := by
    have := proEtaleSheafInverseImageAb_preservesLimits_of_weaklyEtale V.hom
    have := preservesLimitsOfSize_shrink.{0, u + 1, 0, u + 1}
      (proEtaleSheafInverseImage V.hom AddCommGrpCat.{u + 1})
    infer_instance
  exact @localReductionCompletion_isIso_pullback_of_preservesLimitsOfShape _ O _ V.hom Rₙ ρ hV K hK

end Pullback

/-- On a pro-étale object `V` of a stratum cover, the coefficient ring, as a module over itself,
is complete for its reduction tower: the inverse images of the quotients `Λ/Iⁿ⁺¹` have
epimorphic transitions, and the inverse image of the completed ring is their limit. -/
theorem uniformLocalRing_pullback_localReductionComplete {S : Stratification X}
    {α : Fin S.n} (U : (S.domain α).ProEt) (V : U.left.ProEt) :
    LocalReductionComplete V.left
      ((adicTowerInverseImage V.hom).obj (uniformLocalRing (U.hom ≫ S.immersion α) d))
      (uniformLocalRings (U.hom ≫ S.immersion α) d ⋙ adicTowerInverseImage V.hom)
      (localReductionPullbackProjections _ _ (uniformLocalProjections _ d) V.hom)
      (SheafOfModules.unit ((adicLisseForget V.left).obj
        ((adicTowerInverseImage V.hom).obj (uniformLocalRing (U.hom ≫ S.immersion α) d)))) := by
  exact localReductionComplete_unit_of_isLimit _ _ _ _
    (isLimitMapConeMapConePbcAdicRings (U.hom ≫ S.immersion α) V.hom d)
    (isLocallySurjective_map_map_pbcAdicProjection (U.hom ≫ S.immersion α) V.hom d)

/-- If the inverse image to a pro-étale object `V` of a module `F` is the inverse image of the
value at a finite module of an exact functor sending the free module of rank one to the unit,
then the inverse image of `F`, placed in degree zero, is represented by a bounded above complex
of finite free modules. -/
theorem exists_finiteFree_resolution_of_pullback_iso {Y : Scheme.{u}}
    (O : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}) (V : Y.ProEt)
    {C : Type (u + 1)} [CommRing C] [IsNoetherianRing C] (c : ModuleCat.{u + 1} C ⥤ pbcModules Y O)
    [c.Additive] [PreservesFiniteLimits c] [PreservesFiniteColimits c]
    (cunit : c.obj (ModuleCat.of C C) ≅ SheafOfModules.unit _)
    (N' : ModuleCat.{u + 1} C) [Module.Finite C N'] (F : pbcModules Y O)
    (eh : (localPullModule O V.hom).obj F ≅ (localPullModule O V.hom).obj (c.obj N')) :
    ∃ (P : CochainComplex (pbcModules V.left ((adicTowerInverseImage V.hom).obj O)) ℤ)
      (b : ℤ), P.IsStrictlyLE b ∧
      (∀ p : ℤ, ∃ r : ℕ, Nonempty (P.X p ≅ ∏ᶜ fun _ : Fin r ↦
        SheafOfModules.unit ((adicLisseForget V.left).obj
          ((adicTowerInverseImage V.hom).obj O)))) ∧
      Nonempty ((adicTowerPullback V.hom O).obj
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj F)) ≅
          DerivedCategory.Q.obj P) := by
  obtain ⟨R, hR⟩ := ModuleCat.exists_projectiveResolution_finite_free N'
  let L := c ⋙ localPullModule O V.hom
  let K := R.cochainComplex
  let P := (L.mapHomologicalComplex (.up ℤ)).obj K
  obtain ⟨eu⟩ := proEtaleRingModulePullback_unit_nonempty_iso O V
  have hfree (p : ℤ) : ∃ r : ℕ, Nonempty (K.X p ≅ ModuleCat.of C (Fin r → C)) := by
    rcases le_or_gt p 0 with hp | hp
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = -k := ⟨p.natAbs, by lia⟩
      obtain ⟨r, ⟨e⟩⟩ := hR k
      exact ⟨r, ⟨R.cochainComplexXIso _ k ≪≫ e⟩⟩
    · refine ⟨0, ⟨IsZero.iso (K.isZero_of_isStrictlyLE 0 p hp) ?_⟩⟩
      exact ModuleCat.isZero_of_subsingleton _
  refine ⟨P, 0, ?_, fun p ↦ ?_, ?_⟩
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact L.map_isZero (K.isZero_of_isStrictlyLE 0 i hi)
  · obtain ⟨r, ⟨e⟩⟩ := hfree p
    refine ⟨r, ⟨L.mapIso (e ≪≫ (ModuleCat.piIsoPi (fun _ : Fin r ↦ ModuleCat.of C C)).symm) ≪≫
      PreservesProduct.iso L _ ≪≫ Pi.mapIso (fun _ ↦ ?_)⟩⟩
    exact (localPullModule O V.hom).mapIso cunit ≪≫ eu
  · let Q := (DerivedCategory.Q : _ ⥤ DerivedCategory (pbcModules V.left
      ((adicTowerInverseImage V.hom).obj O)))
    have : QuasiIso ((L.mapHomologicalComplex (.up ℤ)).map R.π') := inferInstance
    have : IsIso (Q.map ((L.mapHomologicalComplex (.up ℤ)).map R.π')) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 this
    exact ⟨(localPullModule O V.hom).mapDerivedCategoryFactors.app _ ≪≫
      Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex (localPullModule O V.hom)
        (.up ℤ) 0).app F ≪≫ (CochainComplex.singleFunctor _ 0).mapIso eh ≪≫
        ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).app N').symm) ≪≫
      (asIso (Q.map ((L.mapHomologicalComplex (.up ℤ)).map R.π'))).symm⟩

/-- On a pro-étale object over which a module, restricted to the constant completed
coefficients, is isomorphic to the completed constant sheaf of an adically complete
`A`-module that is finite modulo the ideal, the inverse image of the module is the inverse image
of the completed constant realization of a finite module over the completion of `A`. -/
theorem exists_realization_pullback_iso_of_adicLisseLocalModel {S : Stratification X}
    {α : Fin S.n} {U : (S.domain α).ProEt}
    (F : pbcModules U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)) (V : U.left.ProEt)
    (N : ModuleCat.{u + 1} A) (hN : IsAdicComplete d.ideal N)
    (hfin : Module.Finite A (N ⧸ (d.ideal • ⊤ : Submodule A N)))
    (hV : IsAdicLisseLocalModel U.left
      ((adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        (adicLisseConstantRing X A)))
      ((adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        (adicLisseCompletedRing X d.ideal)))
      (fun n ↦ (adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        ((adicLisseRingSystem X d.ideal).obj (op n))))
      (fun n ↦ (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        ((constantSheaf (ProEt.topology X) CommRingCat.{u + 1}).map
          (CommRingCat.ofHom (Ideal.Quotient.mk (d.ideal ^ (n + 1)))))))
      (fun n ↦ (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        (limit.π (adicLisseRingSystem X d.ideal) (op n))))
      (adicLisseModuleSystem X d.ideal N ⋙
        proEtaleModuleInverseImage (U.hom ≫ S.immersion α) (adicLisseConstantRing X A))
      ((pbcRestrict ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        (pbcCompletedComparison X d).hom)).obj F) V) :
    ∃ (c : ModuleCat.{u + 1} (AdicCompletion d.ideal A) ⥤
        pbcModules U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)) (_ : c.Additive),
      PreservesFiniteLimits c ∧ PreservesFiniteColimits c ∧
      Nonempty (c.obj (ModuleCat.of _ (AdicCompletion d.ideal A)) ≅ SheafOfModules.unit _) ∧
      ∃ N' : ModuleCat.{u + 1} (AdicCompletion d.ideal A),
        Module.Finite (AdicCompletion d.ideal A) N' ∧
        Nonempty ((localPullModule _ V.hom).obj F ≅ (localPullModule _ V.hom).obj (c.obj N')) := by
  let := d.noetherian
  obtain ⟨N', hN', ⟨eN⟩⟩ := ModuleCat.exists_finite_adicCompletion_iso d.ideal N hN hfin
  obtain ⟨c, _, hcl, hcc, ⟨cunit⟩, hmodel⟩ :=
    exists_relativeCompletedModuleRealization_localModel X U.left (U.hom ≫ S.immersion α) d
  -- the local model of the realization, for the quotient system of `N`
  let eS := Functor.isoWhiskerRight (adicLisseModuleSystemMapIso X d.ideal eN)
    (proEtaleModuleInverseImage (U.hom ≫ S.immersion α) (adicLisseConstantRing X A))
  have hM : IsAdicLisseLocalModel U.left
      ((adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        (adicLisseConstantRing X A)))
      ((adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        (adicLisseCompletedRing X d.ideal)))
      (fun n ↦ (adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        ((adicLisseRingSystem X d.ideal).obj (op n))))
      (fun n ↦ (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        ((constantSheaf (ProEt.topology X) CommRingCat.{u + 1}).map
          (CommRingCat.ofHom (Ideal.Quotient.mk (d.ideal ^ (n + 1)))))))
      (fun n ↦ (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        (limit.π (adicLisseRingSystem X d.ideal) (op n))))
      (adicLisseModuleSystem X d.ideal N ⋙
        proEtaleModuleInverseImage (U.hom ≫ S.immersion α) (adicLisseConstantRing X A))
      ((pbcRestrict ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        (pbcCompletedComparison X d).hom)).obj (c.obj N')) V :=
      IsAdicLisseLocalModel.of_iso_system (e := eS) (hmodel N' hN' V)
  obtain ⟨ε, hε⟩ := hV.exists_linearIso
    (fun n ↦ isLocallySurjective_inverseImage_constantSheaf_map_mk (U.hom ≫ S.immersion α)
      d.ideal n) hM
  -- linearity over the coefficient ring `O` itself
  let O := uniformLocalRing (U.hom ≫ S.immersion α) d
  let ψ := (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
    (pbcCompletedComparison X d).hom)
  let ψi := (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
    (pbcCompletedComparison X d).inv)
  have hψ : ψi ≫ ψ = 𝟙 _ := by
    simp only [ψ, ψi, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  let ε' : ((SheafOfModules.toSheaf ((adicLisseForget U.left).obj O)).obj F).over V ≅
      ((SheafOfModules.toSheaf ((adicLisseForget U.left).obj O)).obj (c.obj N')).over V := ε
  have hε' : ∀ (W : (Over V)ᵒᵖ) (r : ((adicLisseForget U.left).obj O).obj.obj (op W.unop.left))
      (x : F.val.obj (op W.unop.left)), ε'.hom.hom.app W (r • x) =
        r • @id ((c.obj N').val.obj (op W.unop.left)) (ε'.hom.hom.app W x) := by
    intro W r x
    have h1 := hε W (ψi.hom.app _ r) x
    have h2 : ψ.hom.app _ (ψi.hom.app _ r) = r :=
      congrArg (fun f ↦ f.hom.app (op W.unop.left) r) hψ
    change ε.hom.hom.app W (ψ.hom.app _ (ψi.hom.app _ r) • x) =
      ψ.hom.app _ (ψi.hom.app _ r) • (show (c.obj N').val.obj (op W.unop.left) from
        ε.hom.hom.app W x) at h1
    rw [h2] at h1
    exact h1
  exact ⟨c, inferInstance, hcl, hcc, ⟨cunit⟩, N', hN',
    proEtaleRingModulePullback_nonempty_iso_of_over O V ε' hε'⟩

/-- On a pro-étale object over which a module, restricted to the constant completed
coefficients, is isomorphic to the completed constant sheaf of an adically complete
`A`-module that is finite modulo the ideal, the inverse image of the module, placed in degree
zero, is represented by a bounded above complex of finite free modules. -/
theorem exists_finiteFree_resolution_of_adicLisseLocalModel {S : Stratification X}
    {α : Fin S.n} {U : (S.domain α).ProEt}
    (F : pbcModules U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)) (V : U.left.ProEt)
    (N : ModuleCat.{u + 1} A) (hN : IsAdicComplete d.ideal N)
    (hfin : Module.Finite A (N ⧸ (d.ideal • ⊤ : Submodule A N)))
    (hV : IsAdicLisseLocalModel U.left
      ((adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        (adicLisseConstantRing X A)))
      ((adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        (adicLisseCompletedRing X d.ideal)))
      (fun n ↦ (adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        ((adicLisseRingSystem X d.ideal).obj (op n))))
      (fun n ↦ (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        ((constantSheaf (ProEt.topology X) CommRingCat.{u + 1}).map
          (CommRingCat.ofHom (Ideal.Quotient.mk (d.ideal ^ (n + 1)))))))
      (fun n ↦ (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        (limit.π (adicLisseRingSystem X d.ideal) (op n))))
      (adicLisseModuleSystem X d.ideal N ⋙
        proEtaleModuleInverseImage (U.hom ≫ S.immersion α) (adicLisseConstantRing X A))
      ((pbcRestrict ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        (pbcCompletedComparison X d).hom)).obj F) V) :
    ∃ (P : CochainComplex (pbcModules V.left
        ((adicTowerInverseImage V.hom).obj (uniformLocalRing (U.hom ≫ S.immersion α) d))) ℤ)
      (b : ℤ), P.IsStrictlyLE b ∧
      (∀ p : ℤ, ∃ r : ℕ, Nonempty (P.X p ≅ ∏ᶜ fun _ : Fin r ↦
        SheafOfModules.unit ((adicLisseForget V.left).obj
          ((adicTowerInverseImage V.hom).obj (uniformLocalRing (U.hom ≫ S.immersion α) d))))) ∧
      Nonempty ((adicTowerPullback V.hom _).obj
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj F)) ≅
          DerivedCategory.Q.obj P) := by
  let := d.noetherian
  let : IsNoetherianRing (AdicCompletion d.ideal A) := AdicCompletion.isNoetherianRing d.ideal
  obtain ⟨c, _, _, _, ⟨cunit⟩, N', _, ⟨eh⟩⟩ :=
    exists_realization_pullback_iso_of_adicLisseLocalModel d F V N hN hfin hV
  exact exists_finiteFree_resolution_of_pullback_iso _ V c cunit N' F eh

/-- On a pro-étale object over which a module, restricted to the constant completed
coefficients, is isomorphic to the completed constant sheaf of an adically complete
`A`-module that is finite modulo the ideal, the inverse image of the module, placed in degree
zero, is represented by a K-flat complex of complete modules. -/
theorem exists_kFlat_localReductionComplete_of_adicLisseLocalModel {S : Stratification X}
    {α : Fin S.n} {U : (S.domain α).ProEt}
    (F : pbcModules U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)) (V : U.left.ProEt)
    (N : ModuleCat.{u + 1} A) (hN : IsAdicComplete d.ideal N)
    (hfin : Module.Finite A (N ⧸ (d.ideal • ⊤ : Submodule A N)))
    (hV : IsAdicLisseLocalModel U.left
      ((adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        (adicLisseConstantRing X A)))
      ((adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        (adicLisseCompletedRing X d.ideal)))
      (fun n ↦ (adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        ((adicLisseRingSystem X d.ideal).obj (op n))))
      (fun n ↦ (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        ((constantSheaf (ProEt.topology X) CommRingCat.{u + 1}).map
          (CommRingCat.ofHom (Ideal.Quotient.mk (d.ideal ^ (n + 1)))))))
      (fun n ↦ (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        (limit.π (adicLisseRingSystem X d.ideal) (op n))))
      (adicLisseModuleSystem X d.ideal N ⋙
        proEtaleModuleInverseImage (U.hom ≫ S.immersion α) (adicLisseConstantRing X A))
      ((pbcRestrict ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        (pbcCompletedComparison X d).hom)).obj F) V) :
    ∃ P : CochainComplex (pbcModules V.left
        ((adicTowerInverseImage V.hom).obj (uniformLocalRing (U.hom ≫ S.immersion α) d))) ℤ,
      CochainComplex.IsKFlatIndependentCoefficients
        (R := (adicTowerInverseImage V.hom).obj (uniformLocalRing (U.hom ≫ S.immersion α) d)) P ∧
      (∀ p : ℤ, LocalReductionComplete V.left
        ((adicTowerInverseImage V.hom).obj (uniformLocalRing (U.hom ≫ S.immersion α) d))
        (uniformLocalRings (U.hom ≫ S.immersion α) d ⋙ adicTowerInverseImage V.hom)
        (localReductionPullbackProjections _ _ (uniformLocalProjections _ d) V.hom) (P.X p)) ∧
      Nonempty ((adicTowerPullback V.hom _).obj
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj F)) ≅
          DerivedCategory.Q.obj P) := by
  let B := (adicTowerInverseImage V.hom).obj (uniformLocalRing (U.hom ≫ S.immersion α) d)
  let : HasSheafify (ProEt.topology V.left) AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbSheafify.{u, 0} V.left
  let : (ProEt.topology V.left).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbLocallyBijective.{u, 0} V.left
  let : EssentiallySmall.{u + 1} V.left.ProEt := essentiallySmallSelf.{0, u, u + 1} _
  obtain ⟨P, b, hb, hfree, e⟩ :=
    exists_finiteFree_resolution_of_adicLisseLocalModel d F V N hN hfin hV
  refine ⟨P, SheafOfModules.isKFlatIndependentCoefficients_of_boundedAbove_flatOnSite B P b
    fun p ↦ ?_, fun p ↦ ?_, e⟩
  · obtain ⟨r, ⟨ep⟩⟩ := hfree p
    exact SheafOfModules.isFlatOnSite_of_iso B ep.symm (SheafOfModules.isFlatOnSite_pi_unit B r)
  · obtain ⟨r, ⟨ep⟩⟩ := hfree p
    exact ((uniformLocalRing_pullback_localReductionComplete d U V).pi _ _ _ _ r).of_iso
      _ _ _ _ ep.symm

/-- On a pro-étale object over which a module, restricted to the constant completed
coefficients, is isomorphic to the completed constant sheaf of an adically complete
`A`-module that is finite modulo the ideal, the derived completion map of the inverse image
of the module, placed in degree zero, is invertible. -/
theorem uniformLocalCompletion_pullback_isIso_of_adicLisseLocalModel {S : Stratification X}
    {α : Fin S.n} {U : (S.domain α).ProEt}
    (F : pbcModules U.left (uniformLocalRing (U.hom ≫ S.immersion α) d)) (V : U.left.ProEt)
    (N : ModuleCat.{u + 1} A) (hN : IsAdicComplete d.ideal N)
    (hfin : Module.Finite A (N ⧸ (d.ideal • ⊤ : Submodule A N)))
    (hV : IsAdicLisseLocalModel U.left
      ((adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        (adicLisseConstantRing X A)))
      ((adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        (adicLisseCompletedRing X d.ideal)))
      (fun n ↦ (adicLisseForget U.left).obj ((adicTowerInverseImage (U.hom ≫ S.immersion α)).obj
        ((adicLisseRingSystem X d.ideal).obj (op n))))
      (fun n ↦ (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        ((constantSheaf (ProEt.topology X) CommRingCat.{u + 1}).map
          (CommRingCat.ofHom (Ideal.Quotient.mk (d.ideal ^ (n + 1)))))))
      (fun n ↦ (adicLisseForget U.left).map ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        (limit.π (adicLisseRingSystem X d.ideal) (op n))))
      (adicLisseModuleSystem X d.ideal N ⋙
        proEtaleModuleInverseImage (U.hom ≫ S.immersion α) (adicLisseConstantRing X A))
      ((pbcRestrict ((adicTowerInverseImage (U.hom ≫ S.immersion α)).map
        (pbcCompletedComparison X d).hom)).obj F) V) :
    IsIso ((localReductionCompletion V.left
      ((adicTowerInverseImage V.hom).obj (uniformLocalRing (U.hom ≫ S.immersion α) d))
      (uniformLocalRings (U.hom ≫ S.immersion α) d ⋙ adicTowerInverseImage V.hom)
      (localReductionPullbackProjections _ _ (uniformLocalProjections _ d) V.hom)).app
        ((adicTowerPullback V.hom _).obj
          (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj F)))) := by
  obtain ⟨P, hP, hc, ⟨e⟩⟩ :=
    exists_kFlat_localReductionComplete_of_adicLisseLocalModel d F V N hN hfin hV
  exact (NatTrans.isIso_app_iff_of_iso _ e.symm).1
    (localReductionCompletion_isIso_of_kFlat _ _ _ _ P hP hc)

end AlgebraicGeometry.Scheme
