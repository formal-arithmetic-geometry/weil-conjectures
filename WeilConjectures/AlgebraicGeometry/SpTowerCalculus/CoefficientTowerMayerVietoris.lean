/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerShriekInterfaces
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerMayerVietorisFinite
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.CommSq
public import WeilConjectures.AlgebraicGeometry.ProEtale.Intrinsic.ProEtaleIntrinsicExtensionByZeroAdjunction

/-!
# The Mayer–Vietoris triangle for extension by zero on strict towers

Let `eU : U ⟶ T` and `eV : V ⟶ T` be open immersions covering `T`, and let
`jW = pullback.fst eU eV ≫ eU` be the inclusion of `W = U ×_T V`. For every object `M` of the
derived category of coefficient towers on `T` there is a distinguished triangle
`jW_! jW^* M ⟶ eU_! eU^* M ⊞ eV_! eV^* M ⟶ M ⟶ jW_! jW^* M[1]`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.shortExact_openCounit_mayerVietoris`: for a
  strict system `X` on `T`, the sequence
  `0 ⟶ jW_! jW^* X ⟶ eU_! eU^* X ⊞ eV_! eV^* X ⟶ X ⟶ 0` is short exact.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_distTriang_openD_mayerVietoris`: the
  Mayer–Vietoris triangle in the derived category of strict systems.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_distTriang_openExtension_mayerVietoris`:
  the Mayer–Vietoris triangle in the derived category of coefficient towers.

## Implementation details

Exactness of a sequence of strict systems is checked on the level evaluations. The evaluation of
the counit of the strict open adjunction is, up to isomorphisms, the image under the canonical
coefficient realization of the counit of extension by zero of pro-étale sheaves of modules, for
which the statement is `AlgebraicGeometry.ProEtale.openCounit_isPullback` together with
`AlgebraicGeometry.ProEtale.openCounit_hom_ext_of_cover`. The short exact sequences of systems
are natural, hence give a termwise short exact sequence of complexes, whose triangle
(`DerivedCategory.triangleOfSES`) is distinguished.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
-- Reuse the inherited coefficient-universe sheafification instead of small-site transport.
section
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

section Generic

variable {C D : Type*} [Category C] [Category D]

/-- Let `cU`, `cV`, `cW` be morphisms to `F` such that every factorization of `cW` through `cU`
and `cV` is a pullback square. Then the same holds for morphisms `aU`, `aV`, `aW` which are
identified with the images of `cU`, `cV`, `cW` under an equivalence, up to isomorphisms of the
sources and a common isomorphism of the target. -/
theorem isPullback_of_isPullback_equivalence (e : C ⥤ D) [e.IsEquivalence]
    {BU BV BW F : C} {cU : BU ⟶ F} {cV : BV ⟶ F} {cW : BW ⟶ F}
    (hc : ∀ (ψU : BW ⟶ BU) (ψV : BW ⟶ BV), ψU ≫ cU = cW → ψV ≫ cV = cW →
      IsPullback ψU ψV cU cV)
    {BU' BV' BW' F' : D} {aU : BU' ⟶ F'} {aV : BV' ⟶ F'} {aW : BW' ⟶ F'}
    (βU : BU' ≅ e.obj BU) (βV : BV' ≅ e.obj BV) (βW : BW' ≅ e.obj BW) (γ : e.obj F ≅ F')
    (hU : aU = βU.hom ≫ e.map cU ≫ γ.hom) (hV : aV = βV.hom ≫ e.map cV ≫ γ.hom)
    (hW : aW = βW.hom ≫ e.map cW ≫ γ.hom)
    {ψU : BW' ⟶ BU'} {ψV : BW' ⟶ BV'} (hψU : ψU ≫ aU = aW) (hψV : ψV ≫ aV = aW) :
    IsPullback ψU ψV aU aV := by
  have key := hc (e.preimage (βW.inv ≫ ψU ≫ βU.hom)) (e.preimage (βW.inv ≫ ψV ≫ βV.hom))
    (e.map_injective (by
      rw [e.map_comp, e.map_preimage, ← cancel_mono γ.hom, ← cancel_epi βW.hom]
      simp [← hU, hW, hψU]))
    (e.map_injective (by
      rw [e.map_comp, e.map_preimage, ← cancel_mono γ.hom, ← cancel_epi βW.hom]
      simp [← hV, hW, hψV]))
  refine IsPullback.of_iso (key.map e) βW.symm βU.symm βV.symm γ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [hU]
  · simp [hV]

/-- Let `cU` and `cV` be jointly epimorphic morphisms to `F`. Then so are morphisms `aU`, `aV`
which are identified with the images of `cU`, `cV` under an equivalence, up to isomorphisms of
the sources and a common isomorphism of the target. -/
theorem hom_ext_of_hom_ext_equivalence (e : C ⥤ D) [e.IsEquivalence]
    {BU BV F : C} {cU : BU ⟶ F} {cV : BV ⟶ F}
    (hc : ∀ {G : C} (h h' : F ⟶ G), cU ≫ h = cU ≫ h' → cV ≫ h = cV ≫ h' → h = h')
    {BU' BV' F' : D} {aU : BU' ⟶ F'} {aV : BV' ⟶ F'}
    (βU : BU' ≅ e.obj BU) (βV : BV' ≅ e.obj BV) (γ : e.obj F ≅ F')
    (hU : aU = βU.hom ≫ e.map cU ≫ γ.hom) (hV : aV = βV.hom ≫ e.map cV ≫ γ.hom)
    {G' : D} (h h' : F' ⟶ G') (hhU : aU ≫ h = aU ≫ h') (hhV : aV ≫ h = aV ≫ h') :
    h = h' := by
  have key := hc (e.preimage (γ.hom ≫ h ≫ (e.objObjPreimageIso G').inv))
    (e.preimage (γ.hom ≫ h' ≫ (e.objObjPreimageIso G').inv))
    (e.map_injective (by
      rw [e.map_comp, e.map_comp, e.map_preimage, e.map_preimage, ← cancel_epi βU.hom]
      simp only [← Category.assoc, ← hU]
      simp [hhU]))
    (e.map_injective (by
      rw [e.map_comp, e.map_comp, e.map_preimage, e.map_preimage, ← cancel_epi βV.hom]
      simp only [← Category.assoc, ← hV]
      simp [hhV]))
  have := congrArg e.map key
  rw [e.map_preimage, e.map_preimage, cancel_epi, cancel_mono] at this
  exact this

/-- A pullback square `t, l, r, b` in an abelian category for which `[r, -b]` is an
epimorphism gives a short exact sequence `X₁ ⟶ X₂ ⊞ X₃ ⟶ X₄`. -/
theorem shortExact_of_isPullback [Abelian C] {X₁ X₂ X₃ X₄ : C} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
    {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (h : IsPullback t l r b)
    (hg : Epi (biprod.desc r (-b))) :
    (ShortComplex.mk (biprod.lift t l) (biprod.desc r (-b)) (by simp [h.w])).ShortExact where
  exact := h.exact_shortComplex'
  mono_f := h.mono_shortComplex'_f
  epi_g := hg

/-- The image under an additive functor of a short complex `X₁ ⟶ X₂ ⊞ X₃ ⟶ X₄` given by two
pairs of morphisms is short exact if the corresponding short complex formed with the images of
the four morphisms is. -/
theorem shortExact_map_biprod [Abelian C] [Abelian D] (G : C ⥤ D) [G.Additive]
    {X₁ X₂ X₃ X₄ : C} (p₁ : X₁ ⟶ X₂) (p₂ : X₁ ⟶ X₃) (q₁ : X₂ ⟶ X₄) (q₂ : X₃ ⟶ X₄)
    (w : biprod.lift p₁ p₂ ≫ biprod.desc q₁ (-q₂) = 0)
    {w' : biprod.lift (G.map p₁) (G.map p₂) ≫ biprod.desc (G.map q₁) (-G.map q₂) = 0}
    (h : (ShortComplex.mk _ _ w').ShortExact) :
    ((ShortComplex.mk _ _ w).map G).ShortExact := by
  have := preservesBinaryBiproducts_of_preservesBiproducts G
  refine ShortComplex.shortExact_of_iso ?_ h
  refine ShortComplex.isoMk (Iso.refl _) (G.mapBiprod X₂ X₃).symm (Iso.refl _) ?_ ?_
  · exact (Category.id_comp _).trans (biprod.lift_mapBiprod G X₂ X₃ p₁ p₂).symm
  · exact (biprod.mapBiprod_inv_map_desc G X₂ X₃ q₁ (-q₂)).trans (by simp)

/-- A natural transformation `τ : F ⟶ 𝟭 C` induces, on every complex `K`, the morphism of
complexes `F(K) ⟶ K` given by `τ` in each degree. -/
@[simps]
def mapHomologicalComplexToSelf [Preadditive C] {F : C ⥤ C} [F.Additive] (τ : F ⟶ 𝟭 C)
    {ι : Type*} (c : ComplexShape ι) (K : HomologicalComplex C c) :
    (F.mapHomologicalComplex c).obj K ⟶ K where
  f i := τ.app (K.X i)
  comm' i j _ := (τ.naturality (K.d i j)).symm

end Generic

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The abelian structure on strict systems, with its universes made explicit. -/
local instance abelianSystems (T : Scheme.{u}) : Abelian (SpTowerShriek.S l E T) :=
  SemilinearSections.moduleAbelian.{u + 1, u, u + 1} _ _

/-- Binary biproducts of strict systems, from their abelian structure. -/
local instance (priority := high) hasBinaryBiproductsSystems (T : Scheme.{u}) :
    HasBinaryBiproducts (SpTowerShriek.S l E T) :=
  @Abelian.hasBinaryBiproducts _ _ (abelianSystems l E T)

/-- The abelian structure on sheaves of modules over a level coefficient ring. -/
local instance abelianLevel (T : Scheme.{u}) (n : ℕ) :
    Abelian (SemilinearSections.Mod (Scheme.ProEt.topology T) (SpTowerShriek.B l E T n)) :=
  SemilinearSections.moduleAbelian.{u + 1, u, u + 1} _ _

/-- Binary biproducts of level module sheaves, from their abelian structure. -/
local instance (priority := high) hasBinaryBiproductsLevel (T : Scheme.{u}) (n : ℕ) :
    HasBinaryBiproducts
      (SemilinearSections.Mod (Scheme.ProEt.topology T) (SpTowerShriek.B l E T n)) :=
  @Abelian.hasBinaryBiproducts _ _ (abelianLevel l E T n)

open ZeroObject in
/-- A short complex of strict systems is short exact if all its level evaluations are. -/
theorem shortExact_of_forall_ev (b : SpTowerShriek.Base l E) {T : Scheme.{u}}
    (s : ShortComplex (SpTowerShriek.S l E T))
    (h : ∀ n : ℕ, (s.map (SpTowerShriek.ev l E T n)).ShortExact) : s.ShortExact where
  exact := ((b.calculus T).componentwise s).mpr fun n ↦ (h n).exact
  mono_f := by
    rw [← (ShortComplex.mk (0 : 0 ⟶ s.X₁) s.f (by simp)).exact_iff_mono rfl,
      (b.calculus T).componentwise]
    intro n
    rw [ShortComplex.exact_iff_mono _ (by simp)]
    exact (h n).mono_f
  epi_g := by
    rw [← (ShortComplex.mk s.g (0 : s.X₃ ⟶ 0) (by simp)).exact_iff_epi rfl,
      (b.calculus T).componentwise]
    intro n
    rw [ShortComplex.exact_iff_epi _ (by simp)]
    exact (h n).epi_g

variable (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)

/-- For open immersions `i : W ⟶ U` and `j : U ⟶ T` with composite `k`, the canonical morphism
`k_! k^* ⟶ j_! j^*` of strict systems, factoring the counit of `k_! ⊣ k^*` through the counit
of `j_! ⊣ j^*` (`openCounitFactor_app_comp_counit`). It is built from the identification of
`k_!` with `j_! i_!` as left adjoints of `k^* ≅ i^* j^*`, and the counit of `i_! ⊣ i^*`. -/
def openCounitFactor {W U T : Scheme.{u}} (i : W ⟶ U) (j : U ⟶ T) (k : W ⟶ T)
    [IsOpenImmersion i] [IsOpenImmersion j] [IsOpenImmersion k] (h : i ≫ j = k) :
    (o.geometry k).pull ⋙ (o.openOp k).extension ⟶
      (o.geometry j).pull ⋙ (o.openOp j).extension := by
  subst h
  exact Functor.whiskerLeft (o.geometry (i ≫ j)).pull
      ((((o.openOp i).ordinaryAdjunction.comp (o.openOp j).ordinaryAdjunction).ofNatIsoRight
        (o.ordinaryComp i j)).leftAdjointUniq (o.openOp (i ≫ j)).ordinaryAdjunction).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      (Functor.whiskerRight (o.ordinaryComp i j).inv (o.openOp i).extension ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (o.geometry j).pull (o.openOp i).ordinaryAdjunction.counit ≫
        (Functor.rightUnitor _).hom) (o.openOp j).extension

/-- The morphism `openCounitFactor` factors the counit of `k_! ⊣ k^*` through the counit of
`j_! ⊣ j^*`. -/
@[reassoc (attr := simp)]
theorem openCounitFactor_app_comp_counit {W U T : Scheme.{u}} (i : W ⟶ U) (j : U ⟶ T)
    (k : W ⟶ T) [IsOpenImmersion i] [IsOpenImmersion j] [IsOpenImmersion k] (h : i ≫ j = k)
    (X : SpTowerShriek.S l E T) :
    (openCounitFactor l E b o i j k h).app X ≫ (o.openOp j).ordinaryAdjunction.counit.app X =
      (o.openOp k).ordinaryAdjunction.counit.app X := by
  subst h
  have key := Adjunction.leftAdjointUniq_hom_app_counit
    (((o.openOp i).ordinaryAdjunction.comp (o.openOp j).ordinaryAdjunction).ofNatIsoRight
      (o.ordinaryComp i j)) (o.openOp (i ≫ j)).ordinaryAdjunction X
  rw [← cancel_epi (((((o.openOp i).ordinaryAdjunction.comp
    (o.openOp j).ordinaryAdjunction).ofNatIsoRight (o.ordinaryComp i j)).leftAdjointUniq
      (o.openOp (i ≫ j)).ordinaryAdjunction).hom.app ((o.geometry (i ≫ j)).pull.obj X)), key]
  simp [openCounitFactor]

/-- The level evaluation of the counit of the strict open adjunction is, up to isomorphism of
the source, the image under the coefficient realization of the counit of extension by zero of
pro-étale sheaves of modules, followed by the realization counit. -/
theorem exists_ev_map_openCounit {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] (n : ℕ)
    (X : SpTowerShriek.S l E T) :
    ∃ β : (SpTowerShriek.ev l E T n).obj
        ((o.openOp j).extension.obj ((o.geometry j).pull.obj X)) ≅
      (sfIntrinsicModuleEquivalence T (SpTowerShriek.R l E n)).functor.obj
        ((openImmersionLowerShriek
          (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) j).obj
          ((openImmersionRestriction
            (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) j).obj
            ((sfIntrinsicModuleEquivalence T (SpTowerShriek.R l E n)).inverse.obj
              ((SpTowerShriek.ev l E T n).obj X)))),
      (SpTowerShriek.ev l E T n).map ((o.openOp j).ordinaryAdjunction.counit.app X) =
        β.hom ≫ (sfIntrinsicModuleEquivalence T (SpTowerShriek.R l E n)).functor.map
          ((openImmersionLowerShriekAdjunction
            (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) j).counit.app
            ((sfIntrinsicModuleEquivalence T (SpTowerShriek.R l E n)).inverse.obj
              ((SpTowerShriek.ev l E T n).obj X))) ≫
          (sfIntrinsicModuleEquivalence T (SpTowerShriek.R l E n)).counitIso.hom.app
            ((SpTowerShriek.ev l E T n).obj X) := by
  refine ⟨((o.openOp j).evaluation n).app _ ≪≫
    (sfIntrinsicExtensionByZero j (SpTowerShriek.R l E n)).mapIso
      (((o.openOp j).ordinaryPullEvaluation n).app X ≪≫
        ((SpTowerShriek.finiteOpenAdjunction l E b j n).rightAdjointUniq
          (sfIntrinsicExtensionByZeroAdjunction j (SpTowerShriek.R l E n))).app _) ≪≫
    (sfIntrinsicModuleEquivalence T (SpTowerShriek.R l E n)).functor.mapIso
      ((openImmersionLowerShriek
        (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) j).mapIso
        ((sfIntrinsicModuleEquivalence U (SpTowerShriek.R l E n)).symm.counitIso.app _)), ?_⟩
  have h := (o.openOp j).counit_evaluation n X
  rw [← Adjunction.rightAdjointUniq_hom_app_counit (SpTowerShriek.finiteOpenAdjunction l E b j n)
    (sfIntrinsicExtensionByZeroAdjunction j (SpTowerShriek.R l E n))] at h
  rw [← cancel_epi (((o.openOp j).evaluation n).inv.app ((o.geometry j).pull.obj X)), h]
  simp [sfIntrinsicExtensionByZeroAdjunction, sfIntrinsicExtensionByZero]

/-- The morphism `jW_! jW^* ⟶ eU_! eU^*` for `jW = pullback.fst eU eV ≫ eU`. -/
abbrev mayerVietorisLeft {T U V : Scheme.{u}} (eU : U ⟶ T) (eV : V ⟶ T) [IsOpenImmersion eU]
    [IsOpenImmersion eV] :=
  openCounitFactor l E b o (pullback.fst eU eV) eU (pullback.fst eU eV ≫ eU) rfl

/-- The morphism `jW_! jW^* ⟶ eV_! eV^*` for `jW = pullback.fst eU eV ≫ eU`. -/
abbrev mayerVietorisRight {T U V : Scheme.{u}} (eU : U ⟶ T) (eV : V ⟶ T) [IsOpenImmersion eU]
    [IsOpenImmersion eV] :=
  openCounitFactor l E b o (pullback.snd eU eV) eV (pullback.fst eU eV ≫ eU)
    pullback.condition.symm

/-- The Mayer–Vietoris sequence of strict systems is a complex. -/
theorem mayerVietoris_zero {T U V : Scheme.{u}} (eU : U ⟶ T) (eV : V ⟶ T) [IsOpenImmersion eU]
    [IsOpenImmersion eV] (X : SpTowerShriek.S l E T) :
    biprod.lift ((mayerVietorisLeft l E b o eU eV).app X)
        ((mayerVietorisRight l E b o eU eV).app X) ≫
      biprod.desc ((o.openOp eU).ordinaryAdjunction.counit.app X)
        (-(o.openOp eV).ordinaryAdjunction.counit.app X) = 0 := by
  simp

/-- **Mayer–Vietoris for strict systems.** For open immersions `eU`, `eV` covering `T` and
`jW = pullback.fst eU eV ≫ eU`, the sequence
`0 ⟶ jW_! jW^* X ⟶ eU_! eU^* X ⊞ eV_! eV^* X ⟶ X ⟶ 0` is short exact. -/
theorem shortExact_openCounit_mayerVietoris {T U V : Scheme.{u}} (eU : U ⟶ T) (eV : V ⟶ T)
    [IsOpenImmersion eU] [IsOpenImmersion eV] (hcov : eU.opensRange ⊔ eV.opensRange = ⊤)
    (X : SpTowerShriek.S l E T) :
    (ShortComplex.mk _ _ (mayerVietoris_zero l E b o eU eV X)).ShortExact := by
  refine shortExact_of_forall_ev l E b _ fun n ↦ ?_
  let e := (sfIntrinsicModuleEquivalence T (SpTowerShriek.R l E n)).functor
  let G := (sfIntrinsicModuleEquivalence T (SpTowerShriek.R l E n)).inverse.obj
    ((SpTowerShriek.ev l E T n).obj X)
  obtain ⟨βU, hU⟩ := exists_ev_map_openCounit l E b o eU n X
  obtain ⟨βV, hV⟩ := exists_ev_map_openCounit l E b o eV n X
  obtain ⟨βW, hW⟩ := exists_ev_map_openCounit l E b o (pullback.fst eU eV ≫ eU) n X
  have hP := isPullback_of_isPullback_equivalence e
    (fun ψU ψV h₁ h₂ ↦ openCounit_isPullback (ULift.{u + 1} (SpTowerShriek.R l E n)) eU eV G
      ψU ψV h₁ h₂) βU βV βW _ hU hV hW
    (ψU := (SpTowerShriek.ev l E T n).map ((mayerVietorisLeft l E b o eU eV).app X))
    (ψV := (SpTowerShriek.ev l E T n).map ((mayerVietorisRight l E b o eU eV).app X))
    (by rw [← Functor.map_comp, openCounitFactor_app_comp_counit])
    (by rw [← Functor.map_comp, openCounitFactor_app_comp_counit])
  have : Epi (biprod.desc ((SpTowerShriek.ev l E T n).map
      ((o.openOp eU).ordinaryAdjunction.counit.app X))
      (-(SpTowerShriek.ev l E T n).map ((o.openOp eV).ordinaryAdjunction.counit.app X))) := by
    refine ⟨fun {Z} h h' hh ↦ ?_⟩
    refine hom_ext_of_hom_ext_equivalence e
      (fun h h' h₁ h₂ ↦ openCounit_hom_ext_of_cover (ULift.{u + 1} (SpTowerShriek.R l E n))
        eU eV hcov G h h' h₁ h₂) βU βV _ hU hV h h' ?_ ?_
    · simpa using biprod.inl ≫= hh
    · simpa using biprod.inr ≫= hh
  exact shortExact_map_biprod _ _ _ _ _ _ (shortExact_of_isPullback hP this)

/-- The Mayer–Vietoris short exact sequence of complexes of strict systems. -/
theorem shortExact_openCounit_mayerVietoris_complex {T U V : Scheme.{u}} (eU : U ⟶ T)
    (eV : V ⟶ T) [IsOpenImmersion eU] [IsOpenImmersion eV]
    (hcov : eU.opensRange ⊔ eV.opensRange = ⊤) (K : CochainComplex (SpTowerShriek.S l E T) ℤ) :
    (ShortComplex.mk
      (biprod.lift
        ((NatTrans.mapHomologicalComplex (mayerVietorisLeft l E b o eU eV) _).app K)
        ((NatTrans.mapHomologicalComplex (mayerVietorisRight l E b o eU eV) _).app K))
      (biprod.desc (mapHomologicalComplexToSelf (o.openOp eU).ordinaryAdjunction.counit _ K)
        (-mapHomologicalComplexToSelf (o.openOp eV).ordinaryAdjunction.counit _ K))
      (by
        ext
        simp)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  exact shortExact_map_biprod _ _ _ _ _ _
    (shortExact_openCounit_mayerVietoris l E b o eU eV hcov (K.X i))

/-- **Mayer–Vietoris triangle for strict systems.** For open immersions `eU`, `eV` covering
`T` and `jW = pullback.fst eU eV ≫ eU`, every object `M` of the derived category of strict
systems on `T` sits in a distinguished triangle
`jW_! jW^* M ⟶ eU_! eU^* M ⊞ eV_! eV^* M ⟶ M ⟶ jW_! jW^* M[1]`. -/
theorem exists_distTriang_openD_mayerVietoris {T U V : Scheme.{u}} (eU : U ⟶ T) (eV : V ⟶ T)
    [IsOpenImmersion eU] [IsOpenImmersion eV] (hcov : eU.opensRange ⊔ eV.opensRange = ⊤)
    (M : SpTowerShriek.D l E T) :
    ∃ (Δ : Triangle (SpTowerShriek.D l E T)) (_ : Δ ∈ distTriang _),
      Nonempty (Δ.obj₁ ≅ (SpTowerShriek.openD l E b (o.openOp (pullback.fst eU eV ≫ eU))).obj
        ((SpTowerShriek.pull l E b (o.geometry (pullback.fst eU eV ≫ eU))).obj M)) ∧
      Nonempty (Δ.obj₂ ≅ (SpTowerShriek.openD l E b (o.openOp eU)).obj
          ((SpTowerShriek.pull l E b (o.geometry eU)).obj M) ⊞
        (SpTowerShriek.openD l E b (o.openOp eV)).obj
          ((SpTowerShriek.pull l E b (o.geometry eV)).obj M)) ∧
      Nonempty (Δ.obj₃ ≅ M) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (DerivedCategory.Q (C := SpTowerShriek.S l E T))
  let eK := DerivedCategory.Q.objObjPreimageIso M
  let iso {Y : Scheme.{u}} (j : Y ⟶ T) [IsOpenImmersion j] :
      DerivedCategory.Q.obj ((((o.geometry j).pull ⋙ (o.openOp j).extension).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (DerivedCategory.Q.objPreimage M)) ≅
      (SpTowerShriek.openD l E b (o.openOp j)).obj
        ((SpTowerShriek.pull l E b (o.geometry j)).obj M) :=
    (((o.geometry j).pull ⋙ (o.openOp j).extension).mapDerivedCategoryFactors.app _).symm ≪≫
      (Functor.mapDerivedCategoryCompIso (o.geometry j).pull (o.openOp j).extension).symm.app _ ≪≫
      (SpTowerShriek.openD l E b (o.openOp j)).mapIso
        ((SpTowerShriek.pull l E b (o.geometry j)).mapIso eK)
  exact ⟨_, DerivedCategory.triangleOfSES_distinguished
    (shortExact_openCounit_mayerVietoris_complex l E b o eU eV hcov
      (DerivedCategory.Q.objPreimage M)),
    ⟨iso (pullback.fst eU eV ≫ eU)⟩,
    ⟨(DerivedCategory.Q (C := SpTowerShriek.S l E T)).mapBiprod _ _ ≪≫
      biprod.mapIso (iso eU) (iso eV)⟩, ⟨eK⟩⟩

/-- **Mayer–Vietoris triangle for coefficient towers.** For open immersions `eU`, `eV`
covering `T` and `jW = pullback.fst eU eV ≫ eU`, every object `M` of the derived category of
coefficient towers on `T` sits in a distinguished triangle
`jW_! jW^* M ⟶ eU_! eU^* M ⊞ eV_! eV^* M ⟶ M ⟶ jW_! jW^* M[1]`. -/
theorem exists_distTriang_openExtension_mayerVietoris (x : SpTowerShriek.OpenExchange l E b o)
    (_hL : SpTowerShriek.Laws l E b o x) (q : Coordinates l E b) {T U V : Scheme.{u}}
    (eU : U ⟶ T) (eV : V ⟶ T) [IsOpenImmersion eU] [IsOpenImmersion eV]
    (hcov : eU.opensRange ⊔ eV.opensRange = ⊤)
    (M : spDerivedCoefficientTowers l E T (q.abelian T)) :
    ∃ (Δ : Triangle (spDerivedCoefficientTowers l E T (q.abelian T))) (_ : Δ ∈ distTriang _),
      Nonempty (Δ.obj₁ ≅ (openExtension l E b o q (pullback.fst eU eV ≫ eU)).obj
        ((etalePullback l E b o q (pullback.fst eU eV ≫ eU)).obj M)) ∧
      Nonempty (Δ.obj₂ ≅ (openExtension l E b o q eU).obj ((etalePullback l E b o q eU).obj M) ⊞
        (openExtension l E b o q eV).obj ((etalePullback l E b o q eV).obj M)) ∧
      Nonempty (Δ.obj₃ ≅ M) := by
  let R {Y : Scheme.{u}} := realization l E b Y (q.abelian Y)
  obtain ⟨Δ, hΔ, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ :=
    exists_distTriang_openD_mayerVietoris l E b o eU eV hcov (R.functor.obj M)
  let iso {Y : Scheme.{u}} (j : Y ⟶ T) [IsOpenImmersion j] :
      (SpTowerShriek.openD l E b (o.openOp j)).obj
          ((SpTowerShriek.pull l E b (o.geometry j)).obj (R.functor.obj M)) ≅
        R.functor.obj ((openExtension l E b o q j).obj ((etalePullback l E b o q j).obj M)) :=
    (SpTowerShriek.openD l E b (o.openOp j)).mapIso (R.counitIso.app _).symm ≪≫
      (R.counitIso.app _).symm
  let := (q.abelian T).hasDerived
  let := b.realizationAdditive T
  let G := (b.realization T).inverse.mapDerivedCategory
  have := preservesBinaryBiproducts_of_preservesBiproducts G
  exact ⟨G.mapTriangle.obj Δ, G.map_distinguished Δ hΔ,
    ⟨G.mapIso (e₁ ≪≫ iso _) ≪≫ (R.unitIso.app _).symm⟩,
    ⟨G.mapIso (e₂ ≪≫ biprod.mapIso (iso eU) (iso eV)) ≪≫ G.mapBiprod _ _ ≪≫
      biprod.mapIso (R.unitIso.app _).symm (R.unitIso.app _).symm⟩,
    ⟨G.mapIso e₃ ≪≫ (R.unitIso.app M).symm⟩⟩

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
