/-
Copyright (c) 2026 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import
  WeilConjectures.SixFunctors.Etale.SmoothBaseChange.HigherDirectImage.CohomPresheafBasic
import all Mathlib.Algebra.Homology.Localization

/-!
# Higher direct images as sheafified cohomology presheaves

For `h : Y ⟶ X` quasi-compact and quasi-separated and `K ∈ D⁺(Y_ét, Λ)`, the canonical map from
the presheaf `W ↦ H^q(W ×_X Y, K|)` to the `q`-th cohomology sheaf of `Rh_* K` identifies the
latter with the sheafification of the former.

## Main statements

- `AlgebraicGeometry.Etale.isLocallyBijective_derivedHomToHomology`: for `L ∈ D⁺(X_ét, Λ)`,
  classes `Λ[W][0] ⟶ L` are locally the same as sections of `H⁰(L)` over `W`.
- `AlgebraicGeometry.Etale.isIso_higherDirectImagePresheafToSheaf`: `R^q h_* K` is the
  sheafification of `W ↦ H^q(W ×_X Y, K|)` for a quasi-compact quasi-separated `h`.

## Implementation details

The identification of `R^q h_* K` with a sheafified presheaf is stated for quasi-compact
quasi-separated `h`, although it holds for any `h` ([Stacks, Tag 072W]).

## References

- [Stacks, Tag 072W]
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor AlgebraicGeometry.Etale

namespace AlgebraicGeometry

variable (Λ : Type (u + 1)) [CommRing Λ]

attribute [local instance] Etale.moduleSheafCategory Etale.moduleSheafPreadditive
  Etale.moduleSheafAbelian Etale.moduleSheafHasDerivedCategory Etale.moduleSheafEnoughInjectives
  Etale.moduleUpperStarAdditive Etale.moduleLowerStarAdditive
  Etale.moduleUpperStarPreservesFiniteLimits Etale.moduleUpperStarPreservesFiniteColimits

section CohomologyPresheaf

section DerivedSections

open Opposite

variable {X : Scheme.{u}}

variable {Λ}

section Key

variable (M : CochainComplex.Plus (Etale.ModuleSheaf Λ X))

/-- The comparison `H⁰(M) ⟶ H⁰(Q M)` between the homology sheaf of a complex and the homology of
its image in `D⁺`. -/
noncomputable abbrev Etale.homologyComparison :
    M.obj.homology 0 ⟶
      (DerivedCategory.Plus.homologyFunctor _ 0).obj (DerivedCategory.Plus.Q.obj M) :=
  (DerivedCategory.homologyFunctorFactors _ 0).inv.app M.obj

lemma Etale.derivedHomToHomology_app_eq {W : X.Etaleᵒᵖ}
    (β : (DerivedCategory.Plus.singleFunctor _ 0).obj ((Etale.freeSheaf Λ X).obj W.unop) ⟶
      DerivedCategory.Plus.Q.obj M)
    (f : (HomologicalComplex.single _ (.up ℤ) 0).obj ((Etale.freeSheaf Λ X).obj W.unop) ⟶ M.obj)
    (hf : DerivedCategory.Plus.ι.map β = DerivedCategory.Q.map f) :
    (Etale.derivedHomToHomology (DerivedCategory.Plus.Q.obj M)).app W β =
      DerivedCategory.singleCyclesHom _ ≫ HomologicalComplex.cyclesMap f 0 ≫
        M.obj.homologyπ 0 ≫ Etale.homologyComparison M :=
  DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso_inv_app_comp_homologyFunctor_map
    β f hf

theorem Etale.isLocallySurjective_derivedHomToHomology [M.obj.IsKInjective] :
    Presheaf.IsLocallySurjective X.smallEtaleTopology
      (Etale.derivedHomToHomology (DerivedCategory.Plus.Q.obj M) ≫
        Etale.freeSheafSections Λ
          ((DerivedCategory.Plus.homologyFunctor _ 0).obj (DerivedCategory.Plus.Q.obj M))) := by
  have : Sheaf.IsLocallySurjective (M.obj.homologyπ 0) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
  constructor
  intro W σ
  let σ' : ToType ((M.obj.homology 0).obj.obj (op W)) :=
    (inv (Etale.homologyComparison M)).hom.app (op W) σ
  refine GrothendieckTopology.superset_covering _ ?_
    (Presheaf.imageSieve_mem X.smallEtaleTopology (M.obj.homologyπ 0).hom σ')
  rintro V g ⟨c, hc⟩
  let A := (Etale.moduleFreeSheaf Λ X).obj V
  let c' := (Etale.moduleFreeSheafHomEquiv Λ V (M.obj.cycles 0)).symm c
  let τ := DerivedCategory.singleCyclesHom A ≫
    (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) 0 A).hom
  let fM : (HomologicalComplex.single _ (.up ℤ) 0).obj A ⟶ M.obj :=
    HomologicalComplex.mkHomFromSingle (inv τ ≫ c' ≫ M.obj.iCycles 0) (by
      intro k _
      simp)
  have hfM : DerivedCategory.singleCyclesHom A ≫ HomologicalComplex.cyclesMap fM 0 = c' := by
    rw [← cancel_mono (M.obj.iCycles 0), Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.mkHomFromSingle_f]
    have hτ : DerivedCategory.singleCyclesHom A ≫
        ((HomologicalComplex.single _ (.up ℤ) 0).obj A).iCycles 0 ≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom = τ := by
      simp [τ, HomologicalComplex.singleObjCyclesSelfIso_hom]
    rw [reassoc_of% hτ, IsIso.hom_inv_id_assoc]
  obtain ⟨β, hβ⟩ : ∃ β : (DerivedCategory.Plus.singleFunctor _ 0).obj A ⟶
      DerivedCategory.Plus.Q.obj M, DerivedCategory.Plus.ι.map β =
        DerivedCategory.Q.map fM :=
    ⟨DerivedCategory.Plus.ι.preimage _, Functor.map_preimage _ _⟩
  refine ⟨β, ?_⟩
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    Etale.derivedHomToHomology_app_eq M (W := op V) β fM hβ, reassoc_of% hfM,
    ← Etale.moduleFreeSheafHomEquiv_apply, Etale.moduleFreeSheafHomEquiv_comp,
    Equiv.apply_symm_apply]
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    hc]
  erw [NatTrans.naturality_apply (Etale.homologyComparison M).hom g.op σ']
  have hσ : (Etale.homologyComparison M).hom.app (op W) σ' = σ := by
    simp only [σ']
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← ObjectProperty.FullSubcategory.comp_hom, IsIso.inv_hom_id]
    rfl
  rw [hσ]
  rfl

/-- A boundary map from a single complex is null-homotopic, in any abelian category.
This is the existing `homotopyOfSingle` construction with the category abstracted;
`Homotopy.nullHomotopicMap'` and `Homotopy.nullHomotopy'` supply the homotopy. -/
noncomputable def Etale.singleBoundaryHomotopy
    {C : Type*} [Category* C] [Abelian C] (N : CochainComplex C ℤ) {A : C}
    (f : (HomologicalComplex.single _ (.up ℤ) 0).obj A ⟶ N) (b : A ⟶ N.X (-1))
    (hb : f.f 0 = (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom ≫ b ≫ N.d (-1) 0) :
    Homotopy f 0 :=
  (Homotopy.ofEq (HomologicalComplex.from_single_hom_ext (j := 0) (by
    rw [hb, Homotopy.nullHomotopicMap'_f (k₂ := -1) (k₀ := 1) (by simp) (by simp)]
    simp
    rfl)) :
      Homotopy f (Homotopy.nullHomotopicMap' (fun i j (_ : j + 1 = i) ↦
        if hi : i = 0 then
          (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 A i hi).hom ≫ b ≫
            eqToHom (by congr 1; lia)
        else 0))).trans (Homotopy.nullHomotopy' _)

private noncomputable def homotopyOfSingleCycles
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (N : CochainComplex C ℤ) {A : C}
    (f : (HomologicalComplex.single C (.up ℤ) 0).obj A ⟶ N) (b : A ⟶ N.X (-1))
    (hb : DerivedCategory.singleCyclesHom A ≫ HomologicalComplex.cyclesMap f 0 =
      b ≫ N.toCycles (-1) 0) : Homotopy f 0 := by
  let τ := DerivedCategory.singleCyclesHom A ≫
    (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) 0 A).hom
  have hτ : DerivedCategory.singleCyclesHom A ≫
      ((HomologicalComplex.single C (.up ℤ) 0).obj A).iCycles 0 =
        τ ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).inv := by
    simp [τ, HomologicalComplex.singleObjCyclesSelfIso_hom]
  apply Etale.singleBoundaryHomotopy N f (inv τ ≫ b)
  have h := hb =≫ N.iCycles 0
  rw [Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc,
    HomologicalComplex.toCycles_i, ← Category.assoc, hτ, Category.assoc] at h
  simp only [Category.assoc]
  rw [← h]
  simp

/-- A map from a single complex whose degree-`0` component factors through the differential
`M⁻¹ ⟶ M⁰` is null-homotopic. -/
noncomputable def Etale.homotopyOfSingle {A : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    (f : (HomologicalComplex.single _ (.up ℤ) 0).obj A ⟶ M.obj) (b : A ⟶ M.obj.X (-1))
    (hb : f.f 0 = (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A).hom ≫ b ≫ M.obj.d (-1) 0) :
    Homotopy f 0 :=
  (Homotopy.ofEq (HomologicalComplex.from_single_hom_ext (j := 0) (by
    rw [hb, Homotopy.nullHomotopicMap'_f (k₂ := -1) (k₀ := 1) (by simp) (by simp)]
    simp
    rfl)) :
      Homotopy f (Homotopy.nullHomotopicMap' (fun i j (_ : j + 1 = i) ↦
        if hi : i = 0 then
          (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 A i hi).hom ≫ b ≫
            eqToHom (by congr 1; lia)
        else 0))).trans (Homotopy.nullHomotopy' _)

/-- The degree-`0` cycle class of a lift `f` of a class `β` that induces the zero section of
`H⁰`: it vanishes in the homology sheaf. Auxiliary for
`AlgebraicGeometry.Etale.isLocallyInjective_derivedHomToHomology`, stated separately so that
its kernel check does not share caches with the rest of that proof. -/
private theorem Etale.isLocallyInjective_derivedHomToHomology_aux_hz {W : X.Etaleᵒᵖ}
    (β : (DerivedCategory.Plus.singleFunctor _ 0).obj ((Etale.moduleFreeSheaf Λ X).obj W.unop) ⟶
      DerivedCategory.Plus.Q.obj M)
    (hβ : (Etale.derivedHomToHomology (DerivedCategory.Plus.Q.obj M) ≫
      Etale.moduleFreeSheafSections Λ
        ((DerivedCategory.Plus.homologyFunctor _ 0).obj (DerivedCategory.Plus.Q.obj M))).app W β =
      0)
    (f : (HomologicalComplex.single _ (.up ℤ) 0).obj ((Etale.moduleFreeSheaf Λ X).obj W.unop) ⟶
      M.obj)
    (hf : DerivedCategory.Plus.ι.map β =
      DerivedCategory.Q.map f ≫ (DerivedCategory.quotientCompQhIso _).inv.app M.obj) :
    (DerivedCategory.singleCyclesHom ((Etale.moduleFreeSheaf Λ X).obj W.unop) ≫
      HomologicalComplex.cyclesMap f 0) ≫ M.obj.homologyπ 0 = 0 := by
  let z := DerivedCategory.singleCyclesHom ((Etale.moduleFreeSheaf Λ X).obj W.unop) ≫
    HomologicalComplex.cyclesMap f 0
  have hm : IsIso (Etale.homologyComparison M) := by
    dsimp only [Etale.homologyComparison]
    infer_instance
  have h2 : z ≫ M.obj.homologyπ 0 ≫ Etale.homologyComparison M = 0 := by
    apply (Etale.moduleFreeSheafHomEquiv Λ W.unop
      ((DerivedCategory.Plus.homologyFunctor _ 0).obj (DerivedCategory.Plus.Q.obj M))).injective
    rw [Etale.moduleFreeSheafHomEquiv_apply, Etale.moduleFreeSheafHomEquiv_apply, map_zero]
    have hf₀ : DerivedCategory.Plus.ι.map β = DerivedCategory.Q.map f := by
      change _ = _ ≫ 𝟙 _ at hf
      simpa only [Category.comp_id] using hf
    have := Etale.derivedHomToHomology_app_eq M β f hf₀
    simp only [z, Category.assoc]
    rw [← this]
    exact hβ
  calc z ≫ M.obj.homologyπ 0 =
      (z ≫ M.obj.homologyπ 0 ≫ Etale.homologyComparison M) ≫
        inv (Etale.homologyComparison M) := by
        simp only [Category.assoc, IsIso.hom_inv_id]; erw [Category.comp_id]
    _ = 0 := by rw [h2, Limits.zero_comp]

/-- A class `β` whose lift `f` has cycle class locally a boundary vanishes locally.
Auxiliary for `AlgebraicGeometry.Etale.isLocallyInjective_derivedHomToHomology`. -/
private theorem Etale.isLocallyInjective_derivedHomToHomology_aux_cover {W : X.Etaleᵒᵖ}
    {V : X.Etale} (g : V ⟶ W.unop)
    (β : (DerivedCategory.Plus.singleFunctor _ 0).obj ((Etale.moduleFreeSheaf Λ X).obj W.unop) ⟶
      DerivedCategory.Plus.Q.obj M)
    (f : (HomologicalComplex.single _ (.up ℤ) 0).obj ((Etale.moduleFreeSheaf Λ X).obj W.unop) ⟶
      M.obj)
    (hf : DerivedCategory.Plus.ι.map β =
      DerivedCategory.Q.map f ≫ (DerivedCategory.quotientCompQhIso _).inv.app M.obj)
    (b' : (Etale.moduleFreeSheaf Λ X).obj V ⟶ M.obj.X (-1))
    (hφz : (Etale.moduleFreeSheaf Λ X).map g ≫
      (DerivedCategory.singleCyclesHom ((Etale.moduleFreeSheaf Λ X).obj W.unop) ≫
        HomologicalComplex.cyclesMap f 0) = b' ≫ M.obj.toCycles (-1) 0) :
    (DerivedCategory.Plus.singleFunctor _ 0).map ((Etale.moduleFreeSheaf Λ X).map g) ≫ β = 0 := by
  let φ := (Etale.moduleFreeSheaf Λ X).map g
  let A' := (Etale.moduleFreeSheaf Λ X).obj V
  let f' := (HomologicalComplex.single _ (.up ℤ) 0).map φ ≫ f
  have hf'z : DerivedCategory.singleCyclesHom A' ≫ HomologicalComplex.cyclesMap f' 0 =
      b' ≫ M.obj.toCycles (-1) 0 := by
    rw [HomologicalComplex.cyclesMap_comp, ← Category.assoc,
      DerivedCategory.singleCyclesHom_naturality, Category.assoc]
    exact hφz
  have hβ' : DerivedCategory.Plus.ι.map
      ((DerivedCategory.Plus.singleFunctor _ 0).map φ ≫ β) =
        DerivedCategory.Q.map f' ≫ (DerivedCategory.quotientCompQhIso _).inv.app M.obj := by
    rw [Functor.map_comp, hf, Functor.map_comp, Category.assoc]
    rfl
  change _ = _ ≫ 𝟙 _ at hβ'
  rw [Category.comp_id] at hβ'
  exact DerivedCategory.Plus.eq_zero_of_homotopy _ f' hβ'
    (homotopyOfSingleCycles M.obj f' b' hf'z)

theorem Etale.isLocallyInjective_derivedHomToHomology [M.obj.IsKInjective] :
    Presheaf.IsLocallyInjective X.smallEtaleTopology
      (Etale.derivedHomToHomology (DerivedCategory.Plus.Q.obj M) ≫
        Etale.freeSheafSections Λ
          ((DerivedCategory.Plus.homologyFunctor _ 0).obj (DerivedCategory.Plus.Q.obj M))) := by
  constructor
  intro W x y hxy
  let β : (DerivedCategory.Plus.singleFunctor _ 0).obj ((Etale.moduleFreeSheaf Λ X).obj W.unop) ⟶
      DerivedCategory.Plus.Q.obj M := x - y
  have hβ : (Etale.derivedHomToHomology (DerivedCategory.Plus.Q.obj M) ≫
      Etale.moduleFreeSheafSections Λ
        ((DerivedCategory.Plus.homologyFunctor _ 0).obj (DerivedCategory.Plus.Q.obj M))).app W β =
      0 := by
    simp only [β, map_sub]
    exact sub_eq_zero.2 hxy
  have hsieve : Presheaf.equalizerSieve x y = Presheaf.equalizerSieve (x - y) 0 := by
    ext V g
    simp only [Presheaf.equalizerSieve_apply, map_sub, map_zero]
    exact sub_eq_zero.symm
  rw [hsieve]
  let A := (Etale.moduleFreeSheaf Λ X).obj W.unop
  obtain ⟨f, hf⟩ := DerivedCategory.Plus.exists_ι_map_eq M β
  have hf' : DerivedCategory.Plus.ι.map β =
      DerivedCategory.Q.map f ≫ (DerivedCategory.quotientCompQhIso _).inv.app M.obj := by
    change _ = _ ≫ 𝟙 _
    simpa only [Category.comp_id] using hf
  let z := DerivedCategory.singleCyclesHom A ≫ HomologicalComplex.cyclesMap f 0
  have hz : z ≫ M.obj.homologyπ 0 = (0 : A ⟶ M.obj.homology 0) :=
    Etale.isLocallyInjective_derivedHomToHomology_aux_hz M β hβ f hf'
  let S := ShortComplex.mk (M.obj.toCycles (-1) 0) (M.obj.homologyπ 0) (by simp)
  have hS : S.Exact :=
    ShortComplex.exact_of_g_is_cokernel S (M.obj.homologyIsCokernel (-1) 0 (by simp))
  have : Epi S.toCycles := hS.epi_toCycles
  have : Sheaf.IsLocallySurjective S.toCycles :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
  let k' := S.liftCycles z hz
  let k := Etale.moduleFreeSheafHomEquiv Λ W.unop S.cycles k'
  refine GrothendieckTopology.superset_covering _ ?_
    (Presheaf.imageSieve_mem X.smallEtaleTopology S.toCycles.hom k)
  rintro V g ⟨b, hb⟩
  let φ := (Etale.moduleFreeSheaf Λ X).map g
  let b' := (Etale.moduleFreeSheafHomEquiv Λ V (M.obj.X (-1))).symm b
  have hφz : φ ≫ z = b' ≫ M.obj.toCycles (-1) 0 := by
    apply (Etale.moduleFreeSheafHomEquiv Λ V _).injective
    have hz' : z = k' ≫ S.iCycles := (S.liftCycles_i z hz).symm
    rw [hz', Etale.moduleFreeSheafHomEquiv_map, Etale.moduleFreeSheafHomEquiv_comp,
      Etale.moduleFreeSheafHomEquiv_comp, Equiv.apply_symm_apply]
    erw [← NatTrans.naturality_apply S.iCycles.hom g.op k, ← hb,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← ObjectProperty.FullSubcategory.comp_hom, S.toCycles_i]
  simp only [Presheaf.equalizerSieve_apply, map_zero]
  exact Etale.isLocallyInjective_derivedHomToHomology_aux_cover M g β f hf' b' hφz

end Key

/-- For every `L ∈ D⁺(X_ét, Λ)`, the map `W ↦ (Hom(Λ[W][0], L) ⟶ Γ(W, H⁰(L)))` is locally
injective and locally surjective: classes of maps to `L` are locally determined by the
section of `H⁰(L)` they induce, and every section of `H⁰(L)` locally comes from such a class. -/
theorem Etale.isLocallyBijective_derivedHomToHomology
    (L : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    Presheaf.IsLocallyInjective X.smallEtaleTopology
        (Etale.derivedHomToHomology L ≫
          Etale.freeSheafSections Λ ((DerivedCategory.Plus.homologyFunctor _ 0).obj L)) ∧
      Presheaf.IsLocallySurjective X.smallEtaleTopology
        (Etale.derivedHomToHomology L ≫
          Etale.freeSheafSections Λ ((DerivedCategory.Plus.homologyFunctor _ 0).obj L)) := by
  obtain ⟨n, hn⟩ := L.property
  have : L.IsGE n := (L.isGE_ι_obj_iff n).1 hn
  obtain ⟨L', _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso L n
  let M := (InjectiveObject.ι _).mapCochainComplexPlus.obj L'
  -- Synthesize the instance at its own type first: elaborating it against `M.obj.IsKInjective`
  -- with the category still a metavariable takes minutes.
  have hL' : CochainComplex.IsKInjective
    (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj L'.obj) := inferInstance
  have : M.obj.IsKInjective := hL'
  have := Etale.isLocallyInjective_derivedHomToHomology M
  have := Etale.isLocallySurjective_derivedHomToHomology M
  have hw : Functor.whiskerLeft (Etale.freeSheaf Λ X).op
      (preadditiveYoneda.map ((DerivedCategory.Plus.homologyFunctor _ 0).map e.inv)) ≫
      Functor.whiskerLeft (Etale.freeSheaf Λ X).op
        (preadditiveYoneda.map ((DerivedCategory.Plus.homologyFunctor _ 0).map e.hom)) ≫
      Etale.freeSheafSections Λ ((DerivedCategory.Plus.homologyFunctor _ 0).obj L) =
      Etale.freeSheafSections Λ ((DerivedCategory.Plus.homologyFunctor _ 0).obj L) := by
    rw [← Category.assoc, ← Functor.whiskerLeft_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Functor.whiskerLeft_id', Category.id_comp]
  have hfac : Etale.derivedHomToHomology L ≫
      Etale.freeSheafSections Λ ((DerivedCategory.Plus.homologyFunctor _ 0).obj L) =
    (Functor.isoWhiskerLeft (Etale.freeSheaf Λ X ⋙ DerivedCategory.Plus.singleFunctor _ 0).op
      (preadditiveYoneda.mapIso e.symm)).hom ≫
      (Etale.derivedHomToHomology (DerivedCategory.Plus.Q.obj M) ≫
        Etale.freeSheafSections Λ
          ((DerivedCategory.Plus.homologyFunctor _ 0).obj (DerivedCategory.Plus.Q.obj M))) ≫
      ((sheafToPresheaf _ _).mapIso ((sheafCompose X.smallEtaleTopology
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).mapIso
          ((DerivedCategory.Plus.homologyFunctor _ 0).mapIso e))).hom := by
    rw [Etale.sectionsMap_eq_mapIso_hom, Functor.mapIso_hom, Category.assoc,
      Etale.freeSheafSections_naturality
        (G' := (DerivedCategory.Plus.homologyFunctor _ 0).obj L),
      Functor.isoWhiskerLeft_hom, Functor.mapIso_hom,
      Iso.symm_hom, ← Category.assoc, Etale.derivedHomToHomology_naturality, Category.assoc, hw]
  rw [hfac]
  constructor <;> infer_instance

end DerivedSections

/-- The canonical map from `W ↦ Hᵠ(W ×_X Y, K|)` to `Hᵠ(Rh_* K)` is locally injective and
locally surjective, for every morphism `h`. -/
theorem Etale.isLocallyBijective_higherDirectImagePresheafToSheaf {X Y : Scheme.{u}}
    (h : Y ⟶ X) (q : ℤ)
    (K : DerivedCategory.Plus (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    Presheaf.IsLocallyInjective X.smallEtaleTopology
        (Etale.higherDirectImagePresheafToSheaf Λ h q K) ∧
      Presheaf.IsLocallySurjective X.smallEtaleTopology
        (Etale.higherDirectImagePresheafToSheaf Λ h q K) := by
  have : IsIso (Etale.sectionsMap (Etale.homologyShiftComparison Λ h q K)) :=
    Functor.map_isIso (sheafToPresheaf _ _) ((sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).map _)
  have hφ : Etale.higherDirectImagePresheafToSheaf Λ h q K =
      (Etale.higherDirectImagePresheafIso Λ h q K).hom ≫
        (Etale.derivedHomToHomology (R+((Etale.moduleLowerStar Λ h)).obj (K⟦q⟧)) ≫
          Etale.moduleFreeSheafSections Λ _) ≫
        Etale.sectionsMap (Etale.homologyShiftComparison Λ h q K) := by
    simp only [Etale.higherDirectImagePresheafToSheaf, Etale.higherDirectImagePresheafToHom,
      Category.assoc]
    rw [Etale.moduleFreeSheafSections_naturality]
  obtain ⟨_, _⟩ := Etale.isLocallyBijective_derivedHomToHomology
    (R+((Etale.moduleLowerStar Λ h)).obj (K⟦q⟧))
  rw [hφ]
  constructor <;> infer_instance

/-- Higher direct images for quasi-compact quasi-separated morphisms, for complexes: if
`h : Y ⟶ X` is quasi-compact and quasi-separated and `K ∈ D⁺(Y_ét, Λ)`, then the `q`-th
cohomology sheaf of `Rh_* K` is, as a sheaf of abelian groups, the sheafification of the
presheaf `W ↦ H^q(W ×_X Y, K|)` on the small étale site of `X`, via the canonical map
`AlgebraicGeometry.Etale.higherDirectImagePresheafToSheaf`. -/
theorem Etale.isIso_higherDirectImagePresheafToSheaf {X Y : Scheme.{u}}
    (h : Y ⟶ X) [QuasiCompact h] [QuasiSeparated h] (q : ℤ)
    (K : DerivedCategory.Plus (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsIso (((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u + 1}).homEquiv _ _).symm
      (Etale.higherDirectImagePresheafToSheaf Λ h q K)) := by
  obtain ⟨_, _⟩ := Etale.isLocallyBijective_higherDirectImagePresheafToSheaf Λ h q K
  set ψ := ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u + 1}).homEquiv _ _).symm
    (Etale.higherDirectImagePresheafToSheaf Λ h q K)
  have hfac : toSheafify _ _ ≫ ψ.hom = Etale.higherDirectImagePresheafToSheaf Λ h q K := by
    have := ((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u + 1}).homEquiv
      _ _).apply_symm_apply (Etale.higherDirectImagePresheafToSheaf Λ h q K)
    rw [Adjunction.homEquiv_unit] at this
    exact this
  have : PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
    preservesLimitsOfSize_shrink.{u + 1, u + 1, u, u + 1} _
  have : X.smallEtaleTopology.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
    inferInstance
  refine (Sheaf.isLocallyBijective_iff_isIso ψ).1 ⟨?_, ?_⟩
  · have : Presheaf.IsLocallyInjective X.smallEtaleTopology (toSheafify _ _ ≫ ψ.hom) := by
      rw [hfac]; infer_instance
    exact Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective
      X.smallEtaleTopology
      (toSheafify _ _) ψ.hom
  · have : Presheaf.IsLocallySurjective X.smallEtaleTopology (toSheafify _ _ ≫ ψ.hom) := by
      rw [hfac]; infer_instance
    exact Presheaf.isLocallySurjective_of_isLocallySurjective X.smallEtaleTopology
      (toSheafify _ _) ψ.hom

/-- Higher direct images for quasi-compact quasi-separated morphisms: if `h : Y ⟶ X` is
quasi-compact and quasi-separated and `F` is an étale sheaf of `Λ`-modules on `Y`, then
`R^q h_* F` is, as a sheaf of abelian groups, the sheafification of the presheaf
`W ↦ H^q(W ×_X Y, F|)` on the small étale site of `X`. -/
theorem Etale.isIso_higherDirectImagePresheafToSheaf_singleFunctor
    {X Y : Scheme.{u}} (h : Y ⟶ X) [QuasiCompact h] [QuasiSeparated h] (q : ℤ)
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    IsIso (((sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u + 1}).homEquiv _ _).symm
      (Etale.higherDirectImagePresheafToSheaf Λ h q
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :=
  Etale.isIso_higherDirectImagePresheafToSheaf Λ h q _

end CohomologyPresheaf

end AlgebraicGeometry
