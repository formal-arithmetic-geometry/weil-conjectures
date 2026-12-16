/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.ConstructibleSheaf.Defs
public import WeilConjectures.SixFunctors.ProEtale.Comparison.Defs
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Defs
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.OpenCover
import WeilConjectures.SixFunctors.ProEtale.Comparison.FullyFaithful
import WeilConjectures.SixFunctors.ProEtale.Comparison.SectionsFunctor
import WeilConjectures.SixFunctors.ProEtale.FullCohomologicalDimension
import WeilConjectures.AlgebraicGeometry.ConstructiblePartitionLocalClosedStratum
import WeilConjectures.AlgebraicGeometry.ProEtaleOpenClosedSequence

/-! # Descent of classicality through a finite stratification -/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

private theorem comparison_essImage_of_openCover
    (Λ : Type (u + 1)) [CommRing Λ] {X : Scheme.{u}} {ι : Type*}
    (U : ι → X.Opens) (hU : ∀ x, ∃ i, x ∈ U i)
    (F : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))
    (h : ∀ i, (ν^*(U i)[ModuleCat.{u + 1} Λ]).essImage
      ((((U i).ι)^*[ModuleCat.{u + 1} Λ]).obj F)) :
    (ν^*(X)[ModuleCat.{u + 1} Λ]).essImage F := by
  let adj := comparisonAdjunction (ModuleCat.{u + 1} Λ) X
  rw [← adj.isIso_counit_app_iff_mem_essImage]
  -- the counit is invertible after restriction to every member of the cover
  refine ProEtale.isIso_of_isIso_localizationRestriction _ _ (fun i ↦ (U i).ι)
    (ofArrows_opens_ι_mem_proetalePrecoverage U hU) fun i ↦ ?_
  let adjU := comparisonAdjunction (ModuleCat.{u + 1} Λ) (U i)
  let f := (ProEtale.openImmersionRestriction (ModuleCat.{u + 1} Λ) (U i).ι).map
    (adj.counit.app F)
  change IsIso f
  -- `ν_*` of the restricted counit is the restriction of `ν_*` of the counit
  have : IsIso ((ν_*(U i)[ModuleCat.{u + 1} Λ]).map f) :=
    (NatIso.isIso_map_iff (comparisonLowerStarOpenImmersionRestrictionIso _ (U i).ι) _).mp
      (Functor.map_isIso (Etale.openImmersionRestriction _ (U i).ι) _)
  -- the source and the target of the restricted counit are of étale origin
  let e := ProEtale.upperStarIsoLocalizationRestriction (ModuleCat.{u + 1} Λ) (U i).ι
    inferInstance
  have : IsIso (adjU.counit.app ((ProEtale.openImmersionRestriction _ (U i).ι).obj
      ((ν_*(X)[ModuleCat.{u + 1} Λ] ⋙ ν^*(X)[ModuleCat.{u + 1} Λ]).obj F))) :=
    adjU.isIso_counit_app_of_iso
      ((e.app _).symm ≪≫ (comparisonUpperStarCompUpperStarIso _ (U i).ι).app _)
  have : IsIso (adjU.counit.app ((ProEtale.openImmersionRestriction _ (U i).ι).obj F)) := by
    obtain ⟨G, ⟨e'⟩⟩ := h i
    exact adjU.isIso_counit_app_of_iso ((e.app F).symm ≪≫ e'.symm)
  have : IsIso (adjU.counit.app ((ProEtale.openImmersionRestriction _ (U i).ι).obj
      ((ν_*(X)[ModuleCat.{u + 1} Λ] ⋙ ν^*(X)[ModuleCat.{u + 1} Λ]).obj F)) ≫ f) := by
    rw [show _ ≫ f = (ν^*(U i)[ModuleCat.{u + 1} Λ]).map ((ν_*(U i)[ModuleCat.{u + 1} Λ]).map f) ≫
      adjU.counit.app ((ProEtale.openImmersionRestriction _ (U i).ι).obj F) from
      (adjU.counit.naturality f).symm]
    infer_instance
  exact IsIso.of_isIso_comp_left (adjU.counit.app ((ProEtale.openImmersionRestriction _ (U i).ι).obj
    ((ν_*(X)[ModuleCat.{u + 1} Λ] ⋙ ν^*(X)[ModuleCat.{u + 1} Λ]).obj F))) f

private theorem comparison_essImage_openClosed
    (Λ : Type (u + 1)) [CommRing Λ]
    {X Z U : Scheme.{u}} (i : Z ⟶ X) (j : U ⟶ X)
    [IsClosedImmersion i] [IsOpenImmersion j] [QuasiCompact j]
    (hU : Set.range j = (Set.range i)ᶜ)
    (F : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))
    (hi : (ν^*(Z)[ModuleCat.{u + 1} Λ]).essImage ((i)^*[ModuleCat.{u + 1} Λ].obj F))
    (hj : (ν^*(U)[ModuleCat.{u + 1} Λ]).essImage ((j)^*[ModuleCat.{u + 1} Λ].obj F)) :
    (ν^*(X)[ModuleCat.{u + 1} Λ]).essImage F := by
  obtain ⟨hm, he, hx⟩ := exact_openClosedSequence Λ i j hU F
  let Q := ShortComplex.mk
    ((openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app F)
    ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app F) (hx.toIsComplex.zero 0)
  have hQ : Q.ShortExact :=
    { exact := (Q.exact_iff_exact_toComposableArrows).mpr hx
      mono_f := hm
      epi_g := he }
  apply etaleOrigin_of_shortExact hQ
  · obtain ⟨G, ⟨e⟩⟩ := hj
    exact ⟨(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) j).obj G,
      ⟨(openImmersionLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1} Λ) j).app G ≪≫
        (openImmersionLowerShriek (ModuleCat.{u + 1} Λ) j).mapIso e⟩⟩
  · obtain ⟨G, ⟨e⟩⟩ := hi
    have := isIso_lowerStarComparisonUpperStarBaseChange i (ModuleCat.{u + 1} Λ)
    exact ⟨(Etale.lowerStar (ModuleCat.{u + 1} Λ) i).obj G,
      ⟨asIso ((lowerStarComparisonUpperStarBaseChange i (ModuleCat.{u + 1} Λ)).app G) ≪≫
        (lowerStar (ModuleCat.{u + 1} Λ) i).mapIso e⟩⟩

private def eraseEmptyStratum {X : Scheme.{u}} (S : Scheme.Stratification X)
    {n : ℕ} (hn : S.n = n + 1) (k : Fin (n + 1))
    (hk : S.stratum (Fin.cast hn.symm k) = ∅) : Scheme.Stratification X where
  n := n
  stratum i := S.stratum (Fin.cast hn.symm (k.succAbove i))
  isLocallyClosed_stratum i := S.isLocallyClosed_stratum _
  isConstructible_stratum i := S.isConstructible_stratum _
  pairwise_disjoint_stratum a b hab := S.pairwise_disjoint_stratum
    (by
      intro h
      apply hab
      apply k.succAbove_right_injective
      exact Fin.cast_injective hn.symm h)
  iUnion_stratum_eq_univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ i, S.stratum i := by rw [S.iUnion_stratum_eq_univ]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hik : Fin.cast hn i ≠ k := by
      intro he
      have hie : i = Fin.cast hn.symm k := by subst he; simp
      rw [hie, hk] at hi
      exact hi
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hik
    refine ⟨j, ?_⟩
    simpa [hj] using hi
  domain i := S.domain (Fin.cast hn.symm (k.succAbove i))
  immersion i := S.immersion (Fin.cast hn.symm (k.succAbove i))
  isImmersion i := S.isImmersion _
  range_immersion i := S.range_immersion _

private theorem comparison_essImage_strata_pullback
    (Λ : Type (u + 1)) [CommRing Λ] {X Y : Scheme.{u}}
    (S : Scheme.Stratification X) (g : Y ⟶ X)
    (F : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))
    (hS : ∀ k, (ν^*(S.domain k)[ModuleCat.{u + 1} Λ]).essImage
      (((S.immersion k)^*[ModuleCat.{u + 1} Λ]).obj F)) (k : Fin S.n) :
    (ν^*((S.pullback g).domain k)[ModuleCat.{u + 1} Λ]).essImage
      ((((S.pullback g).immersion k)^*[ModuleCat.{u + 1} Λ]).obj
        (((g)^*[ModuleCat.{u + 1} Λ]).obj F)) := by
  let e := ((upperStarComp (ModuleCat.{u + 1} Λ)
      (pullback.fst (S.immersion k) g) (S.immersion k)).app F).symm ≪≫
    eqToIso (congrArg (fun m ↦ ((m)^*[ModuleCat.{u + 1} Λ]).obj F) pullback.condition) ≪≫
    (upperStarComp (ModuleCat.{u + 1} Λ) (pullback.snd (S.immersion k) g) g).app F
  exact ((ν^*(_)[ModuleCat.{u + 1} Λ]).essImage).prop_of_iso e
    (etaleOrigin_upperStar_obj (pullback.fst (S.immersion k) g) (hS k))

/-- A sheaf is classical if its restrictions to a finite constructible stratification
are classical (Stacks, Tag 09AK). -/
theorem comparison_essImage_of_stratification
    (Λ : Type (u + 1)) [CommRing Λ] {X : Scheme.{u}}
    (S : Scheme.Stratification X)
    (F : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))
    (hS : ∀ k : Fin S.n, (ν^*(S.domain k)[ModuleCat.{u + 1} Λ]).essImage
      (((S.immersion k)^*[ModuleCat.{u + 1} Λ]).obj F)) :
    (ν^*(X)[ModuleCat.{u + 1} Λ]).essImage F := by
  classical
  suffices H : ∀ n, ∀ {X : Scheme.{u}} (S : Scheme.Stratification X), S.n = n →
      ∀ (F : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ)),
      (∀ k, (ν^*(S.domain k)[ModuleCat.{u + 1} Λ]).essImage
        (((S.immersion k)^*[ModuleCat.{u + 1} Λ]).obj F)) →
      (ν^*(X)[ModuleCat.{u + 1} Λ]).essImage F from H S.n S rfl F hS
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X S hn F hS
    have hloc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
        (ν^*(V)[ModuleCat.{u + 1} Λ]).essImage
          ((((V).ι)^*[ModuleCat.{u + 1} Λ]).obj F) := by
      intro x
      have hx : x ∈ ⋃ k, S.stratum k := by rw [S.iUnion_stratum_eq_univ]; trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      cases n with
      | zero => exact Fin.elim0 (Fin.cast hn k)
      | succ m =>
        obtain ⟨V, hV, hxV, hc, _, hcomp⟩ := exists_affineOpen_closed_stratum X S.n
          S.stratum S.iUnion_stratum_eq_univ S.pairwise_disjoint_stratum
          S.isLocallyClosed_stratum S.isConstructible_stratum x k hk
        let T := S.pullback V.ι
        let i := T.immersion k
        have hi : IsClosedImmersion i := IsClosedImmersion.of_isPreimmersion i
          (by rw [T.range_immersion]; exact hc)
        let U : (V : Scheme.{u}).Opens := ⟨(Set.range i)ᶜ,
          i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
        have hcompact : CompactSpace U := by
          apply isCompact_iff_compactSpace.mp
          change IsCompact ((Set.range i)ᶜ)
          rw [T.range_immersion]
          exact hcomp
        have : IsAffine (V : Scheme.{u}) := hV
        have : QuasiCompact U.ι := inferInstance
        let R := T.pullback U.ι
        have hempty : R.stratum k = ∅ := by
          ext y
          change (U.ι y ∈ T.stratum k) ↔ False
          rw [← T.range_immersion]
          exact ⟨fun hy ↦ y.property hy, False.elim⟩
        let R' := eraseEmptyStratum R hn (Fin.cast hn k) (by simpa using hempty)
        have hR : (ν^*(U)[ModuleCat.{u + 1} Λ]).essImage
            ((((U).ι)^*[ModuleCat.{u + 1} Λ]).obj
              ((((V).ι)^*[ModuleCat.{u + 1} Λ]).obj F)) := by
          apply ih m (Nat.lt_succ_self m) R' rfl
          intro a
          exact comparison_essImage_strata_pullback Λ T U.ι
            ((((V).ι)^*[ModuleCat.{u + 1} Λ]).obj F)
            (comparison_essImage_strata_pullback Λ S V.ι F hS) _
        refine ⟨V, hxV, comparison_essImage_openClosed Λ i U.ι (by rw [U.range_ι]; rfl) _ ?_ hR⟩
        exact comparison_essImage_strata_pullback Λ S V.ι F hS k
    choose V hxV hV using hloc
    exact comparison_essImage_of_openCover Λ V (fun x ↦ ⟨x, hxV x⟩) F hV

end AlgebraicGeometry.ProEtale
