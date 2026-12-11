/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.Algebra.Homology.IdealPowerTorsionFunctor
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
import WeilConjectures.Algebra.Homology.ExtInjectiveResolutionComparison
import WeilConjectures.Algebra.Homology.FilteredColimitCochainHomology
import WeilConjectures.Algebra.Homology.QuotientHomComplexColimit
import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-! # Ext-colimit local cohomology and derived ideal-power torsion

## References

* Stacks Project, Tag 0954 (Lemma 47.8.2)
-/

@[expose] public section

universe u
open CategoryTheory Limits Opposite

namespace ModuleCat

section ExtHomology

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R} (E : InjectiveResolution M)

open CochainComplex.HomComplex in
private theorem extMk_zero_eq_zero {X : ModuleCat.{u} R} (f : X ⟶ E.cocomplex.X 0)
    (hf : f ≫ E.cocomplex.d 0 1 = 0) (h : E.extMk f 1 rfl hf = 0) : f = 0 := by
  simp only [← E.extEquivCohomologyClass.apply_eq_iff_eq,
    InjectiveResolution.extEquivCohomologyClass_extMk,
    InjectiveResolution.extEquivCohomologyClass_zero, CohomologyClass.mk_eq_zero_iff] at h
  rw [Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (-1) (by lia)] at h
  obtain ⟨g, hg⟩ := h
  have hg0 : g = 0 :=
    (CochainComplex.isZero_of_isStrictlyGE E.cochainComplex 0 (-1) (by lia)).eq_of_tgt _ _
  rw [hg0, zero_comp] at hg
  simpa using congrArg (· ≫ (E.cochainComplexXIso 0 0 rfl).hom) hg.symm

private theorem iCycles_comp_d (X : ModuleCat.{u} R) (q : ℕ)
    (z : ((homComplexDiagram E.cocomplex).obj (op X)).cycles q) :
    ((homComplexDiagram E.cocomplex).obj (op X)).iCycles q z ≫ E.cocomplex.d q (q + 1) = 0 :=
  congr($(((homComplexDiagram E.cocomplex).obj (op X)).iCycles_d q (q + 1)).hom z)

/-- Cycles of `Hom(X, E)` give Ext classes. -/
private noncomputable def cyclesToExt (X : ModuleCat.{u} R) (q : ℕ) :
    ((homComplexDiagram E.cocomplex).obj (op X)).cycles q ⟶
      ModuleCat.of R (Abelian.Ext X M q) :=
  ModuleCat.ofHom
    { toFun z := E.extMk (((homComplexDiagram E.cocomplex).obj (op X)).iCycles q z) (q + 1) rfl
        (iCycles_comp_d E X q z)
      map_add' x y := by simp [InjectiveResolution.add_extMk]
      map_smul' r x := by simp [InjectiveResolution.smul_extMk] }

private theorem extMk_congr {X : ModuleCat.{u} R} {q : ℕ} {f f' : X ⟶ E.cocomplex.X q}
    (h : f = f')
    (hf : f ≫ E.cocomplex.d q (q + 1) = 0) (hf' : f' ≫ E.cocomplex.d q (q + 1) = 0) :
    E.extMk f (q + 1) rfl hf = E.extMk f' (q + 1) rfl hf' := by
  subst h
  rfl

private theorem extMk_eq_zero_of {X : ModuleCat.{u} R} {q : ℕ} (f : X ⟶ E.cocomplex.X q)
    (hf : f ≫ E.cocomplex.d q (q + 1) = 0)
    (h : ∃ (p : ℕ) (g : X ⟶ E.cocomplex.X p), g ≫ E.cocomplex.d p q = f) :
    E.extMk f (q + 1) rfl hf = 0 := by
  obtain ⟨p, g, rfl⟩ := h
  by_cases hpq : p + 1 = q
  · subst hpq
    exact (E.extMk_eq_zero_iff _ _ rfl hf p rfl).2 ⟨g, rfl⟩
  · have h0 : g ≫ E.cocomplex.d p q = 0 := by
      rw [E.cocomplex.shape _ _ (by simpa using hpq), comp_zero]
    rw [← E.extMk_zero (X := X) (q + 1) rfl]
    exact extMk_congr E h0 _ _

private theorem toCycles_cyclesToExt (X : ModuleCat.{u} R) (q : ℕ) :
    (((homComplexDiagram E.cocomplex).obj (op X)).sc q).toCycles ≫ cyclesToExt E X q = 0 := by
  ext y
  change E.extMk _ (q + 1) rfl (iCycles_comp_d E X q _) = 0
  exact extMk_eq_zero_of E _ _ ⟨_, y,
    (congr($((((homComplexDiagram E.cocomplex).obj (op X)).sc q).toCycles_i).hom y)).symm⟩

/-- Homology of `Hom(X, E)` maps to `Ext`. -/
private noncomputable def homologyToExt (X : ModuleCat.{u} R) (q : ℕ) :
    ((homComplexDiagram E.cocomplex).obj (op X)).homology q ⟶
      ModuleCat.of R (Abelian.Ext X M q) :=
  (((homComplexDiagram E.cocomplex).obj (op X)).sc q).descHomology (cyclesToExt E X q)
    (toCycles_cyclesToExt E X q)

@[reassoc]
private theorem homologyπ_homologyToExt (X : ModuleCat.{u} R) (q : ℕ) :
    ((homComplexDiagram E.cocomplex).obj (op X)).homologyπ q ≫ homologyToExt E X q =
      cyclesToExt E X q :=
  (((homComplexDiagram E.cocomplex).obj (op X)).sc q).π_descHomology _ _

private theorem homologyToExt_naturality {X X' : ModuleCat.{u} R} (g : X' ⟶ X) (q : ℕ) :
    HomologicalComplex.homologyMap ((homComplexDiagram E.cocomplex).map g.op) q ≫
        homologyToExt E X' q =
      homologyToExt E X q ≫
        ((Abelian.linearExtFunctor R (ModuleCat.{u} R) q).map g.op).app M := by
  rw [← cancel_epi (HomologicalComplex.homologyπ _ q),
    HomologicalComplex.homologyπ_naturality_assoc, homologyπ_homologyToExt,
    homologyπ_homologyToExt_assoc]
  ext z
  change E.extMk _ (q + 1) rfl (iCycles_comp_d E X' q _) =
    (Abelian.Ext.mk₀ g).comp (E.extMk _ (q + 1) rfl (iCycles_comp_d E X q z)) (zero_add _)
  rw [InjectiveResolution.mk₀_comp_extMk]
  exact extMk_congr E
    congr($(HomologicalComplex.cyclesMap_i ((homComplexDiagram E.cocomplex).map g.op) q).hom z)
    _ _

private theorem isIso_homologyToExt (X : ModuleCat.{u} R) (q : ℕ) :
    IsIso (homologyToExt E X q) := by
  let K := (homComplexDiagram E.cocomplex).obj (op X)
  have hi : Function.Injective (K.iCycles q) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro h hh
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ q)).1 inferInstance h
    have hz : cyclesToExt E X q z = 0 := by
      rw [← hh]
      exact (congr($(homologyπ_homologyToExt E X q).hom z)).symm
    rcases q with _ | p
    · have : K.iCycles 0 z = 0 := extMk_zero_eq_zero E _ (iCycles_comp_d E X 0 z) hz
      obtain rfl : z = 0 := hi (by rw [this, map_zero])
      exact map_zero _
    · obtain ⟨g, hg⟩ := (E.extMk_eq_zero_iff _ _ rfl (iCycles_comp_d E X (p + 1) z) p rfl).1 hz
      obtain rfl : z = K.toCycles p (p + 1) g := hi (by
        rw [← hg]
        exact (congr($(K.toCycles_i p (p + 1)).hom g)).symm)
      exact congr($(K.toCycles_comp_homologyπ p (p + 1)).hom g)
  · intro α
    obtain ⟨f, hf, rfl⟩ := E.extMk_surjective α (q + 1) rfl
    let φ := ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X q) f)
    have hk : φ ≫ K.d q (q + 1) = 0 := by
      ext
      change ((1 : R) • f) ≫ E.cocomplex.d q (q + 1) = 0
      rw [one_smul, hf]
    let z := K.liftCycles φ (q + 1) (CochainComplex.next ℕ q) hk
    have hz : K.iCycles q (z 1) = f := by
      rw [← ConcreteCategory.comp_apply, K.liftCycles_i]
      simp [φ]
    refine ⟨K.homologyπ q (z 1), ?_⟩
    rw [← ConcreteCategory.comp_apply, homologyπ_homologyToExt]
    exact extMk_congr E hz (iCycles_comp_d E X q _) hf

end ExtHomology

/-- The Ext-colimit computes the right derived functors of ideal-power torsion. -/
theorem nonempty_localCohomology_iso_derived_torsion
    {R : Type u} [CommRing R] (J : Ideal R) (hJ : J.FG)
    (M : ModuleCat.{u} R) (q : ℕ) :
    Nonempty ((localCohomology J q).obj M ≅
      ((idealPowerTorsion J).rightDerived q).obj M) := by
  have _hJ := hJ
  clear _hJ hJ
  let E := injectiveResolution M
  let Q := (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram J)).op
  let F := Q ⋙ homComplexDiagram E.cocomplex
  let e : homComplexDiagram E.cocomplex ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) q ≅
        (Abelian.linearExtFunctor R (ModuleCat.{u} R) q).flip.obj M :=
    NatIso.ofComponents
      (fun X ↦ haveI := isIso_homologyToExt E X.unop q; asIso (homologyToExt E X.unop q))
      (fun g ↦ homologyToExt_naturality E g.unop q)
  obtain ⟨h⟩ := nonempty_colimit_homology_iso F q
  obtain ⟨t⟩ := nonempty_colimit_quotientHomComplex_iso_torsion J E.cocomplex
  let c := CategoryTheory.Limits.colimitObjIsoColimitCompEvaluation
    (localCohomology.diagram (localCohomology.idealPowersDiagram J) q) M
  refine ⟨c ≪≫ ?_ ≪≫ h ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) q).mapIso t ≪≫
      (E.isoRightDerivedObj (idealPowerTorsion J) q).symm⟩
  exact CategoryTheory.Limits.HasColimit.isoOfNatIso
    (NatIso.ofComponents (fun j ↦ e.symm.app (Q.obj j))
      (fun f ↦ e.symm.hom.naturality (Q.map f)))

end ModuleCat
