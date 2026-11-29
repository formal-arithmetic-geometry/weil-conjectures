/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Pbc.PbcScalarAmbientOperations
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcScalarAmbientOperations
public import WeilConjectures.AlgebraicGeometry.Pbc.PbcActualRingedExchange
public import WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenExchangeTransport
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcActualScalarPullbackSupplement
import all WeilConjectures.AlgebraicGeometry.StrictTowerRingedSquare.ProEtaleRingedSquareLocalization
import all WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.FourCornersSupplement

/-! # The datum exchange and the actual ambient exchange

The ordinary integral pullback of a coefficient datum and the actual ordinary derived pullback
share their right adjoint. The canonical comparison `pbcPullComparison` between them is the
inverse of the universal-counit transport, and it carries the integral exchange of the datum to
the actual ambient exchange.

## Main statements

- `AlgebraicGeometry.Scheme.pbcPullComparison_eq_transport_inv`
- `AlgebraicGeometry.Scheme.pbcPullComparison_pullSquare`
- `AlgebraicGeometry.Scheme.pbcPullComparison_integralExchange`

## Implementation details

The datum and actual functors agree only after unfolding coefficient identifications. Mates and
conjugates are therefore passed through auxiliary variables whose defining equations are proved
by `rfl` for whole natural transformations; comparing their components directly makes kernel
checking unfold the mates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme

/-- Natural transformations out of a derived category of completed modules agree once they
agree on flat-term K-flat complexes. -/
theorem pbcNatTrans_ext_flatKFlat {T : Scheme.{u}} {A : Type (u + 1)} [CommRing A]
    {d : AdicCoefficientDatum A} {D : Type*} [Category D]
    {F G : PbcCompletedDerived T d ⥤ D} {α β : F ⟶ G}
    (h : ∀ P, PbcFlatKFlat T d P →
      α.app (DerivedCategory.Q.obj P) = β.app (DerivedCategory.Q.obj P)) : α = β := by
  ext K
  obtain ⟨P, s, hs, hP⟩ := pbcFlatKFlat_resolution T d (DerivedCategory.Q.objPreimage K)
  have : IsIso (DerivedCategory.Q.map s) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact hs
  let e : DerivedCategory.Q.obj P ≅ K :=
    asIso (DerivedCategory.Q.map s) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  rw [← cancel_epi (F.map e.hom), α.naturality, β.naturality, h P hP]

/-- Mates along two pairs of adjunctions with common right adjoints are compatible with
comparisons of the horizontal functors, once the squares are compatible with the conjugates
of the identity. -/
theorem mateEquiv_app_comp_conjugate {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂]
    [Category C₃] [Category C₄] {LD₁ LA₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁}
    {LD₂ LA₂ : C₃ ⥤ C₄} {R₂ : C₄ ⥤ C₃} {GD GA : C₁ ⥤ C₃} {HD HA : C₂ ⥤ C₄}
    (adjD₁ : LD₁ ⊣ R₁) (adjA₁ : LA₁ ⊣ R₁) (adjD₂ : LD₂ ⊣ R₂) (adjA₂ : LA₂ ⊣ R₂)
    (c₁ : LD₁ ⟶ LA₁) (hc₁ : c₁ = (conjugateEquiv adjA₁ adjD₁).symm (𝟙 _))
    (c₂ : LD₂ ⟶ LA₂) (hc₂ : c₂ = (conjugateEquiv adjA₂ adjD₂).symm (𝟙 _))
    (cG : GD ⟶ GA) (cH : HD ⟶ HA) (αD : TwoSquare GD LD₁ LD₂ HD)
    (αA : TwoSquare GA LA₁ LA₂ HA)
    (h : ∀ N, αD.app N ≫ cH.app (LD₁.obj N) ≫ HA.map (c₁.app N) =
      c₂.app (GD.obj N) ≫ LA₂.map (cG.app N) ≫ αA.app N)
    (μD : R₁ ⋙ GD ⟶ HD ⋙ R₂) (hμD : μD = mateEquiv adjD₁ adjD₂ αD)
    (μA : R₁ ⋙ GA ⟶ HA ⋙ R₂) (hμA : μA = mateEquiv adjA₁ adjA₂ αA) (K : C₂)
    (m : R₂.obj (HD.obj K) ⟶ R₂.obj (HA.obj K)) (hm : m = R₂.map (cH.app K)) :
    μD.app K ≫ m = cG.app (R₁.obj K) ≫ μA.app K := by
  subst hc₁ hc₂ hμD hμA hm
  have hu : adjD₂.unit.app (GD.obj (R₁.obj K)) ≫
      R₂.map (((conjugateEquiv adjA₂ adjD₂).symm (𝟙 _)).app (GD.obj (R₁.obj K))) =
      adjA₂.unit.app (GD.obj (R₁.obj K)) := by
    simp
  have hc := conjugateEquiv_counit_symm adjA₁ adjD₁ (𝟙 _) K
  simp only [NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp] at hc
  simp only [mateEquiv, Equiv.coe_fn_mk, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.comp_map, Functor.leftUnitor_hom_app,
    Category.id_comp, Category.assoc, Functor.comp_obj]
  simp only [Functor.id_obj, Category.id_comp, Category.comp_id, ← R₂.map_comp]
  rw [cH.naturality, hc, HA.map_comp, reassoc_of% h,
    R₂.map_comp, reassoc_of% hu, R₂.map_comp,
    ← reassoc_of% (adjA₂.unit.naturality (cG.app (R₁.obj K)))]

/-- Composition comparisons of two families of left adjoints with common right adjoints agree
along equalities of the left adjoints with compatible units, once their conjugates agree. -/
theorem conjugateEquiv_comp_transport {CV CW CZ : Type*} [Category CV] [Category CW]
    [Category CZ] {GDk GAk : CV ⥤ CW} {Pk : CW ⥤ CV} {GDh GAh : CW ⥤ CZ} {Ph : CZ ⥤ CW}
    {GDc GAc : CV ⥤ CZ} {Pc : CZ ⥤ CV}
    (adjDk : GDk ⊣ Pk) (adjAk : GAk ⊣ Pk) (ek : GDk = GAk)
    (huk : ∀ M, adjDk.unit.app M ≫ Pk.map ((eqToHom ek).app M) = adjAk.unit.app M)
    (adjDh : GDh ⊣ Ph) (adjAh : GAh ⊣ Ph) (eh : GDh = GAh)
    (huh : ∀ M, adjDh.unit.app M ≫ Ph.map ((eqToHom eh).app M) = adjAh.unit.app M)
    (adjDc : GDc ⊣ Pc) (adjAc : GAc ⊣ Pc) (ec : GDc = GAc)
    (huc : ∀ M, adjDc.unit.app M ≫ Pc.map ((eqToHom ec).app M) = adjAc.unit.app M)
    (a : GDc ⟶ GDk ⋙ GDh) (b : GAc ⟶ GAk ⋙ GAh)
    (hab : conjugateEquiv (adjDk.comp adjDh) adjDc a =
      conjugateEquiv (adjAk.comp adjAh) adjAc b) :
    a ≫ whiskerRight (eqToHom ek) GDh ≫ whiskerLeft GAk (eqToHom eh) = eqToHom ec ≫ b := by
  subst ek eh ec
  obtain rfl : adjDk = adjAk := Adjunction.ext (by ext M; simpa using huk M)
  obtain rfl : adjDh = adjAh := Adjunction.ext (by ext M; simpa using huh M)
  obtain rfl : adjDc = adjAc := Adjunction.ext (by ext M; simpa using huc M)
  simpa using (conjugateEquiv _ _).injective hab

/-- The canonical ringed composition comparison of module pullbacks is the actual composition
comparison, along the identifications of the module pullbacks. -/
theorem pbcModulePullComp_transport {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
    {V W Z : Scheme.{u}} (h : Z ⟶ W) (k : W ⟶ V)
    (c : (proEtaleSheafInverseImage (h ≫ k) CommRingCat.{u + 1}).obj (d.completedRing V) ≅
      d.completedRing Z) (hc : c = d.integralRingIso (h ≫ k))
    (a : proEtaleRingModulePullback (h ≫ k) (d.completedRing V) (d.completedRing Z) c ≅
      proEtaleRingModulePullback k (d.completedRing V) (d.completedRing W) (d.integralRingIso k) ⋙
        proEtaleRingModulePullback h (d.completedRing W) (d.completedRing Z)
          (d.integralRingIso h))
    (ha : ∀ (N : proEtaleRingModules Z (d.completedRing Z)) (U : V.ProEt)
      (m : ((proEtaleRingModuleDirectImage h (d.completedRing W) (d.completedRing Z)
        (d.integralRingIso h) ⋙ proEtaleRingModuleDirectImage k (d.completedRing V)
          (d.completedRing W) (d.integralRingIso k)).obj N).val.obj (Opposite.op U)),
      ((conjugateIsoEquiv
          ((proEtaleRingModuleAdjunction k (d.completedRing V) (d.completedRing W)
            (d.integralRingIso k)).comp
            (proEtaleRingModuleAdjunction h (d.completedRing W) (d.completedRing Z)
              (d.integralRingIso h)))
          (proEtaleRingModuleAdjunction (h ≫ k) (d.completedRing V) (d.completedRing Z) c)
          a).hom.app N).val.app (Opposite.op U) m =
        N.val.map ((MorphismProperty.Over.pullbackComp h k).hom.app U).op m) :
    a.hom ≫ whiskerRight (eqToHom (pbcModulePull_eq k d)) _ ≫
        whiskerLeft (pbcActualModulePull k d) (eqToHom (pbcModulePull_eq h d)) =
      eqToHom (by subst hc; exact pbcModulePull_eq (h ≫ k) d) ≫
        (pbcActualModulePullCompIso h k d).hom := by
  subst hc
  have ha' : ∀ (N : proEtaleRingModules Z (d.completedRing Z)) (U : V.ProEt)
      (m : ((proEtaleRingModuleDirectImage h (d.completedRing W) (d.completedRing Z)
        (d.integralRingIso h) ⋙ proEtaleRingModuleDirectImage k (d.completedRing V)
          (d.completedRing W) (d.integralRingIso k)).obj N).val.obj (Opposite.op U)),
      ((conjugateEquiv
          ((proEtaleRingModuleAdjunction k (d.completedRing V) (d.completedRing W)
            (d.integralRingIso k)).comp
            (proEtaleRingModuleAdjunction h (d.completedRing W) (d.completedRing Z)
              (d.integralRingIso h)))
          (proEtaleRingModuleAdjunction (h ≫ k) (d.completedRing V) (d.completedRing Z)
            (d.integralRingIso (h ≫ k))) a.hom).app N).val.app (Opposite.op U) m =
        N.val.map ((MorphismProperty.Over.pullbackComp h k).hom.app U).op m := ha
  refine conjugateEquiv_comp_transport
    (proEtaleRingModuleAdjunction k (d.completedRing V) (d.completedRing W)
      (d.integralRingIso k)) (pbcActualModuleAdjunction k d) (pbcModulePull_eq k d)
    (pbcModuleAdjunction_unit_compat k d)
    (proEtaleRingModuleAdjunction h (d.completedRing W) (d.completedRing Z)
      (d.integralRingIso h)) (pbcActualModuleAdjunction h d)
    (pbcModulePull_eq h d) (pbcModuleAdjunction_unit_compat h d)
    (proEtaleRingModuleAdjunction (h ≫ k) (d.completedRing V) (d.completedRing Z)
      (d.integralRingIso (h ≫ k)))
    (pbcActualModuleAdjunction (h ≫ k) d) (pbcModulePull_eq (h ≫ k) d)
    (pbcModuleAdjunction_unit_compat (h ≫ k) d) a.hom (pbcActualModulePullCompIso h k d).hom ?_
  have hA : conjugateEquiv ((pbcActualModuleAdjunction k d).comp (pbcActualModuleAdjunction h d))
      (pbcActualModuleAdjunction (h ≫ k) d) (pbcActualModulePullCompIso h k d).hom =
      (pbcActualModuleDirectCompIso h k d).hom :=
    congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply _)
  refine Eq.trans ?_ hA.symm
  have hs := (pbcActualModuleDirectCompIso_exists h k d).exists.choose_spec
  apply NatTrans.ext
  funext N
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext m
  exact (ha' N U.unop m).trans (hs N U.unop m).symm

-- Termwise transport along an equality of functors is the identity transport of complexes.
private theorem mapHomologicalComplex_eqToHom_app {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] {G G' : C ⥤ D} [G.Additive] [G'.Additive] (e : G = G')
    (P : CochainComplex C ℤ) :
    (NatTrans.mapHomologicalComplex (eqToHom e) (.up ℤ)).app P =
      eqToHom (by subst e; rfl) := by
  subst e
  simp

/-- The canonical comparison from the datum pullback to the actual derived pullback is the
inverse of the universal-counit transport. -/
theorem pbcPullComparison_eq_transport_inv {X Y : Scheme.{u}} (g : X ⟶ Y)
    {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A) :
    pbcPullComparison g d = (cbcDatumOrdinaryTransport d g).inv := by
  rw [← Iso.comp_hom_eq_id]
  apply pbcNatTrans_ext_flatKFlat
  intro P hP
  have ht : (cbcDatumOrdinaryTransport d g).hom.app (DerivedCategory.Q.obj P) ≫
      (proEtaleRingModulePullback g (d.completedRing Y) (d.completedRing X)
        (d.integralRingIso g)).mapDerivedCategoryFactors.hom.app P =
      completedOrdinaryPullbackComplexCounit g d P ≫
        DerivedCategory.Q.map (eqToIso (cbcDatumModulePullComplex_eq d g P)).hom :=
    (cbcDatumOrdinaryTransport_exists d g).exists.choose_spec P
  have hc := pbcPullComparison_app g d P hP
  rw [NatTrans.comp_app, NatTrans.id_app, ← cancel_mono ((proEtaleRingModulePullback g
    (d.completedRing Y) (d.completedRing X) (d.integralRingIso g)).mapDerivedCategoryFactors.hom.app
    P), Category.assoc, ht, ← Category.assoc, Category.id_comp]
  erw [hc]
  rw [Category.assoc, ← Functor.map_comp, eqToIso.hom, pbcModulePullIso, eqToIso.hom,
    mapHomologicalComplex_eqToHom_app, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

section Composition

variable {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
  {V W Z : Scheme.{u}} (h : Z ⟶ W) (k : W ⟶ V)

/-- The canonical pullback comparisons carry an exact composition comparison of the datum,
compatible with the actual module composition comparison, to the actual derived composition
comparison. -/
theorem pbcPullComparison_comp
    (a : proEtaleRingModulePullback (h ≫ k) (d.completedRing V) (d.completedRing Z)
        (d.integralRingIso (h ≫ k)) ≅
      proEtaleRingModulePullback k (d.completedRing V) (d.completedRing W) (d.integralRingIso k) ⋙
        proEtaleRingModulePullback h (d.completedRing W) (d.completedRing Z)
          (d.integralRingIso h))
    (ha : a.hom ≫ whiskerRight (eqToHom (pbcModulePull_eq k d)) _ ≫
        whiskerLeft (pbcActualModulePull k d) (eqToHom (pbcModulePull_eq h d)) =
      eqToHom (pbcModulePull_eq (h ≫ k) d) ≫ (pbcActualModulePullCompIso h k d).hom)
    (N : PbcCompletedDerived V d) :
    (Functor.mapDerivedCategoryNatIso a ≪≫ (Functor.mapDerivedCategoryCompIso
        (proEtaleRingModulePullback k (d.completedRing V) (d.completedRing W)
          (d.integralRingIso k))
        (proEtaleRingModulePullback h (d.completedRing W) (d.completedRing Z)
          (d.integralRingIso h))).symm).hom.app N ≫
      (pbcPullComparison h d).app ((d.pull k).obj N) ≫
      (pbcActualDerivedPull h d).map ((pbcPullComparison k d).app N) =
    (pbcPullComparison (h ≫ k) d).app N ≫ (pbcActualDerivedPullCompIso h k d).hom.app N := by
  have hc {S T : Scheme.{u}} (q : S ⟶ T)
      (P : CochainComplex (pbcModules T (pbcAdicCompletion T d)) ℤ) (hP : PbcFlatKFlat T d P) :
      (pbcPullComparison q d).app (DerivedCategory.Q.obj P) ≫ pbcActualPullComplexCounit q d P =
        (proEtaleRingModulePullback q (d.completedRing T) (d.completedRing S)
          (d.integralRingIso q)).mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (eqToHom (pbcModulePull_eq q d)) (.up ℤ)).app P) :=
    pbcPullComparison_app q d P hP
  have key : (Functor.mapDerivedCategoryNatIso a ≪≫ (Functor.mapDerivedCategoryCompIso
        (proEtaleRingModulePullback k (d.completedRing V) (d.completedRing W)
          (d.integralRingIso k))
        (proEtaleRingModulePullback h (d.completedRing W) (d.completedRing Z)
          (d.integralRingIso h))).symm).hom ≫
      whiskerLeft (d.pull k) (pbcPullComparison h d) ≫
      whiskerRight (pbcPullComparison k d) (pbcActualDerivedPull h d) =
      pbcPullComparison (h ≫ k) d ≫ (pbcActualDerivedPullCompIso h k d).hom := by
    apply pbcNatTrans_ext_flatKFlat
    intro P hP
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    have hGP : PbcFlatKFlat W d
        (((pbcActualModulePull k d).mapHomologicalComplex (.up ℤ)).obj P) :=
      pull_good k d P hP.1 hP.2
    have := pbcActualPullComplexCounit_isIso k d P hP
    have := pbcActualPullComplexCounit_isIso h d _ hGP
    have hcomp : (pbcActualDerivedPullCompIso h k d).hom.app (DerivedCategory.Q.obj P) ≫
        (pbcActualDerivedPull h d).map (pbcActualPullComplexCounit k d P) ≫
        pbcActualPullComplexCounit h d
          (((pbcActualModulePull k d).mapHomologicalComplex (.up ℤ)).obj P) =
        pbcActualPullComplexCounit (h ≫ k) d P ≫
          DerivedCategory.Q.map ((pbcActualModulePullCompComplexIso h k d).hom.app P) :=
      (pbcActualDerivedPullCompIso_exists h k d).exists.choose_spec P hP.1 hP.2
    rw [← cancel_mono ((pbcActualDerivedPull h d).map (pbcActualPullComplexCounit k d P) ≫
      pbcActualPullComplexCounit h d _)]
    simp only [Category.assoc]
    rw [hcomp, reassoc_of% (hc (h ≫ k) P hP), ← Functor.map_comp_assoc, hc k P hP,
      ← reassoc_of% ((pbcPullComparison h d).naturality _), hc h _ hGP]
    have hnat : (proEtaleRingDerivedPullback h (W.pbcAdicCompletion d) (Z.pbcAdicCompletion d)
          (pbcCompletedCoefficientIso h d)).map (DerivedCategory.Q.map
            ((NatTrans.mapHomologicalComplex (eqToHom (pbcModulePull_eq k d)) (.up ℤ)).app P)) ≫
        (proEtaleRingModulePullback h (d.completedRing W) (d.completedRing Z)
          (d.integralRingIso h)).mapDerivedCategoryFactors.hom.app
            (((pbcActualModulePull k d).mapHomologicalComplex (.up ℤ)).obj P) =
        (proEtaleRingModulePullback h (d.completedRing W) (d.completedRing Z)
          (d.integralRingIso h)).mapDerivedCategoryFactors.hom.app
            (((proEtaleRingModulePullback k (d.completedRing V) (d.completedRing W)
              (d.integralRingIso k)).mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map (((proEtaleRingModulePullback h (d.completedRing W)
          (d.completedRing Z) (d.integralRingIso h)).mapHomologicalComplex (.up ℤ)).map
            ((NatTrans.mapHomologicalComplex (eqToHom (pbcModulePull_eq k d)) (.up ℤ)).app P)) :=
      Functor.mapDerivedCategoryFactors_hom_naturality _ _
    have hci := Functor.mapDerivedCategoryCompIso_hom_app_factors
      (proEtaleRingModulePullback k (d.completedRing V) (d.completedRing W)
        (d.integralRingIso k))
      (proEtaleRingModulePullback h (d.completedRing W) (d.completedRing Z)
        (d.integralRingIso h)) P
    have hni := Functor.mapDerivedCategoryNatIso_fac a P
    rw [Functor.map_comp, Category.assoc, reassoc_of% hnat, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Category.assoc]
    erw [reassoc_of% hci]
    rw [reassoc_of% hni]
    simp only [← Functor.map_comp]
    congr 2
    apply HomologicalComplex.hom_ext
    intro n
    have hn := NatTrans.congr_app ha (P.X n)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hn
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      Functor.mapHomologicalComplex_map_f, pbcActualModulePullCompComplexIso, Iso.trans_hom,
      NatTrans.comp_app, NatIso.mapHomologicalComplex_hom_app_f, Iso.symm_hom,
      Functor.mapHomologicalComplexCompIso_inv_app_f, Iso.refl_inv, NatTrans.id_app]
    exact hn.trans (by simp)
  exact NatTrans.congr_app key N

-- Exact descent of an equality of exact functors is the equality of their descents.
private theorem mapDerivedCategoryNatIso_eqToIso {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] {F G : C ⥤ D}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F = G) :
    (Functor.mapDerivedCategoryNatIso (eqToIso e)).hom = eqToHom (by subst e; rfl) := by
  subst e
  exact Functor.mapDerivedCategoryNatIso_refl

-- `pbcPullComparison_comp` for a normalized composition comparison over any coefficient
-- identification equal to the datum one.
private theorem pullComparison_comp_of_normalized
    (c : (proEtaleSheafInverseImage (h ≫ k) CommRingCat.{u + 1}).obj (d.completedRing V) ≅
      d.completedRing Z) (hc : c = d.integralRingIso (h ≫ k))
    (a : proEtaleRingModulePullback (h ≫ k) (d.completedRing V) (d.completedRing Z) c ≅
      proEtaleRingModulePullback k (d.completedRing V) (d.completedRing W) (d.integralRingIso k) ⋙
        proEtaleRingModulePullback h (d.completedRing W) (d.completedRing Z)
          (d.integralRingIso h))
    (ha : ∀ (N : proEtaleRingModules Z (d.completedRing Z)) (U : V.ProEt)
      (m : ((proEtaleRingModuleDirectImage h (d.completedRing W) (d.completedRing Z)
        (d.integralRingIso h) ⋙ proEtaleRingModuleDirectImage k (d.completedRing V)
          (d.completedRing W) (d.integralRingIso k)).obj N).val.obj (Opposite.op U)),
      ((conjugateIsoEquiv
          ((proEtaleRingModuleAdjunction k (d.completedRing V) (d.completedRing W)
            (d.integralRingIso k)).comp
            (proEtaleRingModuleAdjunction h (d.completedRing W) (d.completedRing Z)
              (d.integralRingIso h)))
          (proEtaleRingModuleAdjunction (h ≫ k) (d.completedRing V) (d.completedRing Z) c)
          a).hom.app N).val.app (Opposite.op U) m =
        N.val.map ((MorphismProperty.Over.pullbackComp h k).hom.app U).op m)
    (N : PbcCompletedDerived V d) :
    (Functor.mapDerivedCategoryNatIso a ≪≫ (Functor.mapDerivedCategoryCompIso
        (proEtaleRingModulePullback k (d.completedRing V) (d.completedRing W)
          (d.integralRingIso k))
        (proEtaleRingModulePullback h (d.completedRing W) (d.completedRing Z)
          (d.integralRingIso h))).symm).hom.app N ≫
      (pbcPullComparison h d).app ((d.pull k).obj N) ≫
      (pbcActualDerivedPull h d).map ((pbcPullComparison k d).app N) =
    (eqToHom (congrArg (fun c' ↦ proEtaleRingDerivedPullback (h ≫ k) (d.completedRing V)
        (d.completedRing Z) c') hc)).app N ≫
      (pbcPullComparison (h ≫ k) d).app N ≫ (pbcActualDerivedPullCompIso h k d).hom.app N := by
  have e : proEtaleRingModulePullback (h ≫ k) (d.completedRing V) (d.completedRing Z) c =
      proEtaleRingModulePullback (h ≫ k) (d.completedRing V) (d.completedRing Z)
        (d.integralRingIso (h ≫ k)) :=
    congrArg (fun c' ↦ proEtaleRingModulePullback (h ≫ k) (d.completedRing V)
      (d.completedRing Z) c') hc
  have h5 := pbcModulePullComp_transport d h k c hc a ha
  have h5' : (eqToIso e.symm ≪≫ a).hom ≫ whiskerRight (eqToHom (pbcModulePull_eq k d)) _ ≫
        whiskerLeft (pbcActualModulePull k d) (eqToHom (pbcModulePull_eq h d)) =
      eqToHom (pbcModulePull_eq (h ≫ k) d) ≫ (pbcActualModulePullCompIso h k d).hom := by
    rw [Iso.trans_hom, Category.assoc, h5, eqToIso.hom, eqToHom_trans_assoc]
  have key := pbcPullComparison_comp d h k (eqToIso e.symm ≪≫ a) h5' N
  rw [Iso.trans_hom, NatTrans.comp_app,
    Functor.mapDerivedCategoryNatIso_trans, mapDerivedCategoryNatIso_eqToIso,
    NatTrans.comp_app, eqToHom_app] at key
  simp only [Category.assoc] at key
  rw [← key, Iso.trans_hom, NatTrans.comp_app, eqToHom_app, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.assoc]

-- The canonical pullback comparisons carry the canonical derived composition comparison of
-- the datum to the actual derived composition comparison.
private theorem pullComparison_canonicalComp (N : PbcCompletedDerived V d) :
    (proEtaleCanonicalDerivedPullbackComparison h k (d.completedRing V) (d.completedRing W)
        (d.completedRing Z) (d.integralRingIso k) (d.integralRingIso h)).hom.app N ≫
      (pbcPullComparison h d).app ((d.pull k).obj N) ≫
      (pbcActualDerivedPull h d).map ((pbcPullComparison k d).app N) =
    (eqToHom (congrArg (fun c' ↦ proEtaleRingDerivedPullback (h ≫ k) (d.completedRing V)
        (d.completedRing Z) c') (fourCornersIntegral_comp d h k).symm)).app N ≫
      (pbcPullComparison (h ≫ k) d).app N ≫ (pbcActualDerivedPullCompIso h k d).hom.app N := by
  rw [composition_localization]
  exact pullComparison_comp_of_normalized d h k _ (fourCornersIntegral_comp d h k).symm _
    (exchangeModuleComposition_existsUnique h k _ _ _ _ _).choose_spec.1 N

end Composition

section Square

variable {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
  {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
  (sq : ChosenCartesianSquare g' f' f g)

-- The canonical pullback comparison commutes with transport along an equality of morphisms.
private theorem pullComparison_eqToHom {S T : Scheme.{u}} {q₁ q₂ : S ⟶ T} (e : q₁ = q₂)
    (N : PbcCompletedDerived T d) :
    (eqToHom (congrArg (fun q ↦ d.pull q) e)).app N ≫ (pbcPullComparison q₂ d).app N =
      (pbcPullComparison q₁ d).app N ≫
        (eqToHom (congrArg (fun q ↦ pbcActualDerivedPull q d) e)).app N := by
  subst e
  simp

/-- The canonical pullback comparisons carry the pullback square of the datum to the actual
pullback square. -/
theorem pbcPullComparison_pullSquare (N : PbcCompletedDerived Y d) :
    (proEtaleAmbientRingedPullbackComparison sq (d.completedRing X) (d.completedRing Y)
        (d.completedRing X') (d.completedRing Y') (d.integralRingIso f) (d.integralRingIso g)
        (d.integralRingIso g') (d.integralRingIso f') (d.integral_coherent sq)).hom.app N ≫
      (pbcPullComparison g' d).app ((d.pull f).obj N) ≫
      (pbcActualDerivedPull g' d).map ((pbcPullComparison f d).app N) =
    (pbcPullComparison f' d).app ((d.pull g).obj N) ≫
      (pbcActualDerivedPull f' d).map ((pbcPullComparison g d).app N) ≫
      (pbcActualCompletedPullSquareIso d sq).hom.app N := by
  have hL := pullComparison_canonicalComp d f' g N
  have hR := pullComparison_canonicalComp d g' f N
  have hSq : (proEtaleAmbientRingedPullbackComparison sq (d.completedRing X) (d.completedRing Y)
        (d.completedRing X') (d.completedRing Y') (d.integralRingIso f) (d.integralRingIso g)
        (d.integralRingIso g') (d.integralRingIso f') (d.integral_coherent sq)).hom =
      ((proEtaleCanonicalDerivedPullbackComparison f' g (d.completedRing Y) (d.completedRing Y')
        (d.completedRing X') (d.integralRingIso g) (d.integralRingIso f')).inv ≫
      eqToHom (by rw [← fourCornersIntegral_comp, ← fourCornersIntegral_comp, sq.w])) ≫
      (proEtaleCanonicalDerivedPullbackComparison g' f (d.completedRing Y) (d.completedRing X)
        (d.completedRing X') (d.integralRingIso f) (d.integralRingIso g')).hom := rfl
  have hSqA : (pbcActualCompletedPullSquareIso d sq).hom =
      (pbcActualDerivedPullCompIso f' g d).inv ≫
        eqToHom (congrArg (fun a ↦ pbcActualDerivedPull a d) sq.w.symm) ≫
        (pbcActualDerivedPullCompIso g' f d).hom := rfl
  have hq := pullComparison_eqToHom d sq.w.symm N
  rw [hSq, hSqA, ← cancel_epi ((proEtaleCanonicalDerivedPullbackComparison f' g
    (d.completedRing Y) (d.completedRing Y') (d.completedRing X') (d.integralRingIso g)
    (d.integralRingIso f')).hom.app N)]
  simp only [NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% hL, hR, Iso.hom_inv_id_app_assoc, ← reassoc_of% hq]
  simp only [eqToHom_app, eqToHom_trans_assoc]

-- The integral exchange is the mate of the datum pullback square.
private theorem integralExchange_eq_mate : d.integralExchange sq = mateEquiv
      (proEtaleRingDerivedAdjunction f (d.completedRing Y) (d.completedRing X)
        (d.integralRingIso f))
      (proEtaleRingDerivedAdjunction f' (d.completedRing Y') (d.completedRing X')
        (d.integralRingIso f'))
      (proEtaleAmbientRingedPullbackComparison sq (d.completedRing X)
        (d.completedRing Y) (d.completedRing X') (d.completedRing Y') (d.integralRingIso f)
        (d.integralRingIso g) (d.integralRingIso g') (d.integralRingIso f')
        (d.integral_coherent sq)).hom := rfl

-- The actual ambient exchange is the mate of the actual pullback square.
private theorem actualAmbientExchange_eq_mate : pbcActualCompletedAmbientExchange d sq =
    mateEquiv (pbcActualDerivedAdjunction f d) (pbcActualDerivedAdjunction f' d)
      (pbcActualCompletedPullSquareIso d sq).hom := rfl

/-- The canonical pullback comparisons carry the integral exchange of the datum to the actual
ambient exchange. -/
theorem pbcPullComparison_integralExchange (K : PbcCompletedDerived X d) :
    (d.integralExchange sq).app K ≫ (d.push f').map ((pbcPullComparison g' d).app K) =
      (pbcPullComparison g d).app ((d.push f).obj K) ≫
        (pbcActualCompletedAmbientExchange d sq).app K :=
  mateEquiv_app_comp_conjugate
    (proEtaleRingDerivedAdjunction f (d.completedRing Y) (d.completedRing X)
        (d.integralRingIso f)) (pbcActualDerivedAdjunction f d)
    (proEtaleRingDerivedAdjunction f' (d.completedRing Y') (d.completedRing X')
        (d.integralRingIso f'))
    (pbcActualDerivedAdjunction f' d) (pbcPullComparison f d) rfl (pbcPullComparison f' d) rfl
    (pbcPullComparison g d) (pbcPullComparison g' d) _ _
    (pbcPullComparison_pullSquare d sq) _ (integralExchange_eq_mate d sq) _
    (actualAmbientExchange_eq_mate d sq) K _ rfl

end Square

end AlgebraicGeometry.Scheme
