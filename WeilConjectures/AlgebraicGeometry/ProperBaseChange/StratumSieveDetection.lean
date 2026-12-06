/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.NoetherianStratumDetectionSupplement
public import WeilConjectures.AlgebraicGeometry.BoundedConstructibleTower
public import WeilConjectures.Topology.ConstructibleIsRetrocompact
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import all WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Defs
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.LowerShriek.Open.Conservative
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.DetectionAb
import all WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.LowerShriek.Open.Defs
import all WeilConjectures.AlgebraicGeometry.ProEtale.Ring.ProEtaleRingSheafChangeAdjunctionSupplement

/-!
# Detection by pro-étale covering sieves of the strata of a stratification

A stratification of an arbitrary scheme has constructible, hence retrocompact, strata, so the
stratum immersions are quasi-compact. Abelian sheaves, module sheaves and cohomology sheaves of
derived module objects are then detected by inverse images to covering sieves of the strata.
No noetherian hypothesis is needed.

## References

* Stacks Project, Tags 09AH and 09AB
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

/-- The immersion of a stratum of a stratification is quasi-compact, since constructible
subsets are retrocompact. -/
theorem Stratification.quasiCompact_immersion {X : Scheme.{u}} (S : Stratification X)
    (a : Fin S.n) : QuasiCompact (S.immersion a) := by
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro U hU
  have hr : IsRetrocompact (S.stratum a) :=
    Topology.IsConstructible.isRetrocompact (S.isConstructible_stratum a)
  have hc : IsCompact (S.stratum a ∩ (U : Set X)) := hr hU.isCompact U.isOpen
  have he := (S.immersion a).isEmbedding.isInducing
  rw [← S.range_immersion a] at hc
  have h := (he.isCompact_preimage_iff (K := Set.range (S.immersion a) ∩ (U : Set X))
    Set.inter_subset_left).2 hc
  simpa [Set.preimage_inter] using h

/-- A covering sieve of the terminal object yields a pro-étale cover by members of the sieve. -/
theorem ProEt.cover_of_sieve (X : Scheme.{u})
    (V : Sieve (⊤_ X.ProEt)) (hV : V ∈ ProEt.topology X (⊤_ X.ProEt)) :
    ∃ (I : Type (u + 1)) (U : I → X.ProEt) (f : ∀ i, U i ⟶ ⊤_ X.ProEt),
      Presieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (U i).hom) ∈
        proetalePrecoverage X ∧ ∀ i, V (f i) := by
  let ht : IsTerminal (ProEt.mk (𝟙 X)) := MorphismProperty.Over.mkIdTerminal _ _
  let e : ProEt.mk (𝟙 X) ≅ ⊤_ X.ProEt := ht.uniqueUpToIso terminalIsTerminal
  have h := (ProEt.topology X).pullback_stable e.hom hV
  obtain ⟨P, hP, hPV⟩ := ProEt.mem_topology_iff.mp h
  obtain ⟨I, U, f, rfl⟩ := P.exists_eq_ofArrows
  refine ⟨I, U, fun i ↦ f i ≫ e.hom, ?_, fun i ↦ hPV _ _ ⟨i⟩⟩
  rw [ProEt.mem_precoverage_iff, Presieve.map_ofArrows] at hP
  change Presieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (f i).left) ∈
    proetalePrecoverage X at hP
  have hw (i : I) : (f i).left = (U i).hom := by
    have hw := MorphismProperty.Over.w (f i)
    change (f i).left ≫ 𝟙 X = (U i).hom at hw
    exact (Category.comp_id _).symm.trans hw
  simpa only [hw] using hP

/-- Abelian sheaves are detected by inverse images to the members of covering sieves of all
strata of a stratification. -/
theorem proEtale_isZero_of_stratum_sieves (X : Scheme.{u}) (S : Stratification X)
    (T : ∀ a : Fin S.n, Sieve (⊤_ (S.domain a).ProEt))
    (hT : ∀ a : Fin S.n, T a ∈ ProEt.topology (S.domain a) (⊤_ (S.domain a).ProEt))
    (F : Sheaf (ProEt.topology X) AddCommGrpCat.{u + 1})
    (hF : ∀ (a : Fin S.n) (U : (S.domain a).ProEt) (f : U ⟶ ⊤_ (S.domain a).ProEt), T a f →
      IsZero ((proEtaleSheafInverseImage (U.hom ≫ S.immersion a)
        AddCommGrpCat.{u + 1}).obj F)) : IsZero F := by
  have hstr (a : Fin S.n) :
      IsZero ((proEtaleSheafInverseImage (S.immersion a) AddCommGrpCat.{u + 1}).obj F) := by
    obtain ⟨I, U, f, hU, hf⟩ := ProEt.cover_of_sieve (S.domain a) (T a) (hT a)
    let G := (proEtaleSheafInverseImage (S.immersion a) AddCommGrpCat.{u + 1}).obj F
    let := HasZeroObject.zero'
      (Sheaf (ProEt.topology (S.domain a)) AddCommGrpCat.{u + 1})
    have : ∀ j, WeaklyEtale (U j).hom := fun j ↦ (U j).prop
    have hz (j : I) :
        IsZero ((AlgebraicGeometry.ProEtale.upperStar AddCommGrpCat.{u + 1}
          (U j).hom).obj G) :=
      (hF a (U j) (f j) (hf j)).of_iso ((AlgebraicGeometry.ProEtale.upperStarComp
        AddCommGrpCat.{u + 1} (U j).hom (S.immersion a)).symm.app F)
    have : IsIso (0 : G ⟶ 0) := by
      refine AlgebraicGeometry.ProEtale.isIso_of_isIso_localizationRestriction
        AddCommGrpCat.{u + 1} (0 : G ⟶ 0) (fun j ↦ (U j).hom) hU fun j ↦ ?_
      let e := AlgebraicGeometry.ProEtale.upperStarIsoLocalizationRestriction
        AddCommGrpCat.{u + 1} (U j).hom inferInstance
      exact isIso_of_source_target_iso_zero _ ((hz j).of_iso (e.app G).symm).isoZero
        (((AlgebraicGeometry.ProEtale.upperStar AddCommGrpCat.{u + 1}
          (U j).hom).map_isZero (isZero_zero _)).of_iso
            (e.app (0 : Sheaf (ProEt.topology (S.domain a)) AddCommGrpCat.{u + 1})).symm).isoZero
    exact (isZero_zero _).of_iso (asIso (0 : G ⟶ 0))
  have := S.quasiCompact_immersion
  rw [IsZero.iff_id_eq_zero]
  apply AlgebraicGeometry.ProEtale.eq_zero_of_forall_upperStar_map_eq_zero_addCommGrp S.immersion
  · intro x
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (S.iUnion_stratum_eq_univ.symm ▸ Set.mem_univ x)
    exact ⟨a, (S.range_immersion a).symm ▸ ha⟩
  · intro a
    rw [(AlgebraicGeometry.ProEtale.upperStar AddCommGrpCat.{u + 1}
      (S.immersion a)).map_id]
    exact (hstr a).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- If a cohomology sheaf vanishes after exact derived inverse image, then so does the inverse
image of its underlying abelian sheaf. -/
theorem proEtale_isZero_inverseImage_homology_of_isZero {X Y : Scheme.{u}} (g : X ⟶ Y)
    (R : Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
    (K : DerivedCategory (pbcModules Y R)) (q : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ q).obj
      ((adicTowerPullback g R).obj K))) :
    IsZero ((proEtaleSheafInverseImage g AddCommGrpCat.{u + 1}).obj
      ((SheafOfModules.toSheaf _).obj ((DerivedCategory.homologyFunctor _ q).obj K))) := by
  let R' := (adicTowerInverseImage g).obj R
  let F := proEtaleRingModulePullback g R R' (Iso.refl _)
  let adj := proEtaleRingModuleAdjunction g R R' (Iso.refl _)
  let H := (DerivedCategory.homologyFunctor _ q).obj K
  have hz : IsZero (F.obj H) :=
    h.of_iso ((F.mapDerivedCategoryHomologyFunctorIso q).app K)
  let a := ((proEtaleSheafAdjunction g AddCommGrpCat.{u + 1}).homEquiv
    ((SheafOfModules.toSheaf _).obj H)
    ((SheafOfModules.toSheaf _).obj (F.obj H))).symm
      ((SheafOfModules.toSheaf _).map (adj.unit.app H))
  have : IsIso a := ringUnitComparison g R R' (Iso.refl _) adj H
  exact ((SheafOfModules.toSheaf _).map_isZero hz).of_iso (asIso a)

/-- Cohomology sheaves of derived module objects are detected by exact derived inverse images
to the members of covering sieves of all strata of a stratification. -/
theorem isZero_homology_of_stratum_sieves {X : Scheme.{u}} (S : Stratification X)
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1})
    (T : ∀ a : Fin S.n, Sieve (⊤_ (S.domain a).ProEt))
    (hT : ∀ a : Fin S.n, T a ∈ ProEt.topology (S.domain a) (⊤_ (S.domain a).ProEt))
    (K : DerivedCategory (pbcModules X R)) (q : ℤ)
    (hK : ∀ (a : Fin S.n) (U : (S.domain a).ProEt) (f : U ⟶ ⊤_ (S.domain a).ProEt), T a f →
      IsZero ((DerivedCategory.homologyFunctor _ q).obj
        ((adicTowerPullback (U.hom ≫ S.immersion a) R).obj K))) :
    IsZero ((DerivedCategory.homologyFunctor _ q).obj K) := by
  let H := (DerivedCategory.homologyFunctor _ q).obj K
  have hz : IsZero ((SheafOfModules.toSheaf _).obj H) :=
    proEtale_isZero_of_stratum_sieves X S T hT _ fun a U f hf ↦
      proEtale_isZero_inverseImage_homology_of_isZero _ R K q (hK a U f hf)
  apply (IsZero.iff_id_eq_zero H).2
  apply (SheafOfModules.toSheaf _).map_injective
  simpa using hz.eq_of_src ((SheafOfModules.toSheaf _).map (𝟙 H))
    ((SheafOfModules.toSheaf _).map (0 : H ⟶ H))


/-- Morphisms of derived module objects are detected by exact derived inverse images to the
members of covering sieves of all strata of a stratification. -/
theorem isIso_of_stratum_sieves {X : Scheme.{u}} (S : Stratification X)
    (R : Sheaf (ProEt.topology X) CommRingCat.{u + 1})
    (T : ∀ a : Fin S.n, Sieve (⊤_ (S.domain a).ProEt))
    (hT : ∀ a : Fin S.n, T a ∈ ProEt.topology (S.domain a) (⊤_ (S.domain a).ProEt))
    {K L : DerivedCategory (pbcModules X R)} (φ : K ⟶ L)
    (hφ : ∀ (a : Fin S.n) (U : (S.domain a).ProEt) (f : U ⟶ ⊤_ (S.domain a).ProEt), T a f →
      IsIso ((adicTowerPullback (U.hom ≫ S.immersion a) R).map φ)) : IsIso φ := by
  obtain ⟨M, u, v, hD⟩ := Pretriangulated.distinguished_cocone_triangle φ
  apply (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hD).1
  apply DerivedCategory.isZero_of_forall_isZero_homology
  intro q
  refine isZero_homology_of_stratum_sieves S R T hT M q fun a U f hf ↦ ?_
  exact (DerivedCategory.homologyFunctor _ q).map_isZero
    ((Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
      ((adicTowerPullback (U.hom ≫ S.immersion a) R).map_distinguished _ hD)).2 (hφ a U f hf))

end AlgebraicGeometry.Scheme
