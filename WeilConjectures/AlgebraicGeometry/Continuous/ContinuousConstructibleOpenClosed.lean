/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module


public import WeilConjectures.AlgebraicGeometry.RationalStratum.RationalStratumIntegralModelBasic
public import WeilConjectures.AlgebraicGeometry.FiniteLocallyClosedStratification
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import WeilConjectures.AlgebraicGeometry.Integral.IntegralUniformCoefficient
public import WeilConjectures.CategoryTheory.RingedSiteModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainTensorUniverses
public import WeilConjectures.Algebra.Homology.Site.SiteTensorFunctorialitySupplement
public import WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
public import WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import WeilConjectures.Mathlib.Algebra.Homology.Monoidal
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationOfUniverses
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import all WeilConjectures.AlgebraicGeometry.ProEtale.Ringed.ProEtaleRingedOpenClosed
import all WeilConjectures.Algebra.Homology.SheafRingCoefficientOrdinaryAdjunction
import WeilConjectures.AlgebraicGeometry.CompletedConstantSheafReduction
import WeilConjectures.AlgebraicGeometry.ProperBaseChange.LatticeCoefficientPullbackIso
public import WeilConjectures.AlgebraicGeometry.Continuous.ContinuousConstructibleModule

/-! # Continuous constructibility of closed direct images and open extensions by zero

## Main statements

* `isContinuousConstructible_continuousModuleDirectImage`: direct image along a closed
  immersion of Noetherian schemes preserves continuous constructibility.
* `isContinuousConstructible_continuousModuleExtensionByZero`: extension by zero along a
  quasi-compact open immersion of Noetherian schemes preserves continuous constructibility.

## References

* Bhatt--Scholze, Lemma 6.8.13
* Stacks Tag 03DJ
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 2048

universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings
namespace AlgebraicGeometry.ProEtale

section Functoriality

open SheafOfModules.CoefficientOrdinaryProof

variable (A : Type u) [TopologicalSpace A] [CommRing A] [IsTopologicalRing A]

/-- The continuous module pullback as a functor. -/
private def continuousModulePullbackFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) :
    SheafOfModules.{u + 1} (latticeModuleRing Y A) ⥤
      SheafOfModules.{u + 1} (latticeModuleRing X A) :=
  Scheme.proEtaleModuleInverseImage f (latticeCoefficientSheaf Y A) ⋙
    tensorFunctor.{u + 1, u + 1, u} (continuousCoefficientInverseImageMap f A)

/-- The continuous module pullback is left adjoint to the continuous direct image. -/
private def continuousModulePullbackAdjunction {X Y : Scheme.{u}} (f : X ⟶ Y) :
    continuousModulePullbackFunctor A f ⊣ continuousModuleDirectImage f A :=
  (Scheme.ringedInverseImageAdjunction f (latticeCoefficientSheaf Y A)).comp
    (tensorAdjunction.{u + 1, u + 1, u} (continuousCoefficientInverseImageMap f A))

/-- The direct-image coefficient map as a map of sheaves of rings. -/
private def continuousDirectRingMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    latticeModuleRing Y A ⟶ ((Scheme.proEtaleBaseChange f).sheafPushforwardContinuous
      RingCat.{u + 1} (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X)).obj
        (latticeModuleRing X A) :=
  (sheafCompose (Scheme.ProEt.topology Y) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
    (continuousCoefficientDirectImageMap f A)

/-- The unit followed by the direct image of the inverse-image coefficient map is the
direct-image coefficient map. -/
private theorem unit_comp_continuousCoefficientInverseImageMap {X Y : Scheme.{u}}
    (f : X ⟶ Y) :
    (Scheme.proEtaleSheafAdjunction f CommRingCat.{u + 1}).unit.app _ ≫
      (Scheme.proEtaleSheafDirectImage f CommRingCat.{u + 1}).map
        (continuousCoefficientInverseImageMap f A) =
      continuousCoefficientDirectImageMap f A := by
  rw [continuousCoefficientInverseImageMap]
  exact ((Scheme.proEtaleSheafAdjunction f CommRingCat.{u + 1}).homEquiv_unit _ _ _).symm.trans
    (Equiv.apply_symm_apply _ _)

/-- The continuous direct image is the pushforward along the direct-image coefficient map. -/
private def continuousModuleDirectImageIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    continuousModuleDirectImage f A ≅
      SheafOfModules.pushforward.{u + 1} (continuousDirectRingMap A f) := by
  refine ?_ ≪≫ SheafOfModules.pushforwardCongr (congrArg
    (sheafCompose (Scheme.ProEt.topology Y) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
      (unit_comp_continuousCoefficientInverseImageMap A f))
  exact NatIso.ofComponents (fun M ↦ (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W ↦ Iso.refl _) (fun _ _ _ ↦ rfl))) (by
      intro M N a
      rfl)

/-- Composition of the pushforwards along the direct-image coefficient maps. -/
private theorem continuousDirectRingMap_comp {T Y X : Scheme.{u}} (a : Y ⟶ T) (b : X ⟶ Y) :
    letI := Functor.isContinuous_comp (Scheme.proEtaleBaseChange a)
      (Scheme.proEtaleBaseChange b) (Scheme.ProEt.topology T) (Scheme.ProEt.topology Y)
      (Scheme.ProEt.topology X)
    continuousDirectRingMap A a ≫
      ((Scheme.proEtaleBaseChange a).sheafPushforwardContinuous RingCat.{u + 1}
        (Scheme.ProEt.topology T) (Scheme.ProEt.topology Y)).map (continuousDirectRingMap A b) ≫
      (Functor.sheafPushforwardContinuousNatTrans
        (MorphismProperty.Over.pullbackComp (P := @WeaklyEtale) (Q := ⊤) b a).hom
        RingCat.{u + 1} (Scheme.ProEt.topology T) (Scheme.ProEt.topology X)).app
          (latticeModuleRing X A) = continuousDirectRingMap A (b ≫ a) := by
  ext W s
  apply ULift.ext
  ext x
  exact congrArg (fun g ↦ s.down (g.base x))
    (MorphismProperty.Over.pullbackComp_left_fst_fst b a W.unop)

/-- Composition of continuous direct images. -/
private def continuousModuleDirectImageComp {T Y X : Scheme.{u}} (a : Y ⟶ T) (b : X ⟶ Y) :
    continuousModuleDirectImage b A ⋙ continuousModuleDirectImage a A ≅
      continuousModuleDirectImage (b ≫ a) A := by
  letI := Functor.isContinuous_comp (Scheme.proEtaleBaseChange a)
    (Scheme.proEtaleBaseChange b) (Scheme.ProEt.topology T) (Scheme.ProEt.topology Y)
    (Scheme.ProEt.topology X)
  refine Functor.isoWhiskerRight (continuousModuleDirectImageIso A b) _ ≪≫
    Functor.isoWhiskerLeft _ (continuousModuleDirectImageIso A a) ≪≫ ?_ ≪≫
      (continuousModuleDirectImageIso A (b ≫ a)).symm
  exact SheafOfModules.pushforwardComp _ _ ≪≫
    SheafOfModules.pushforwardNatIso _
      (MorphismProperty.Over.pullbackComp (P := @WeaklyEtale) (Q := ⊤) b a) ≪≫
        SheafOfModules.pushforwardCongr (continuousDirectRingMap_comp A a b)

/-- Composition of continuous module pullbacks. -/
private def continuousModulePullbackComp {T Y X : Scheme.{u}} (a : Y ⟶ T) (b : X ⟶ Y) :
    continuousModulePullbackFunctor A (b ≫ a) ≅
      continuousModulePullbackFunctor A a ⋙ continuousModulePullbackFunctor A b :=
  ((continuousModulePullbackAdjunction A a).comp
    (continuousModulePullbackAdjunction A b)).leftAdjointUniq
      ((continuousModulePullbackAdjunction A (b ≫ a)).ofNatIsoRight
        (continuousModuleDirectImageComp A a b).symm) |>.symm

/-- Restriction of scalars along a locally surjective map of sheaves of rings is fully
faithful. -/
private noncomputable def restrictScalarsFullyFaithful
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R R' : Sheaf J RingCat.{u + 1}} (α : R ⟶ R')
    [Presheaf.IsLocallySurjective J α.hom] :
    (SheafOfModules.restrictScalars.{u + 1} α).FullyFaithful := by
  refine ⟨(fun {M N} f ↦
    ⟨(PresheafOfModules.restrictHomEquivOfIsLocallySurjective α.hom N.isSheaf).symm
      f.val⟩), ?_, ?_⟩
  · intro M N f
    apply SheafOfModules.hom_ext
    exact (PresheafOfModules.restrictHomEquivOfIsLocallySurjective
      α.hom N.isSheaf).apply_symm_apply f.val
  · intro M N f
    apply SheafOfModules.hom_ext
    exact (PresheafOfModules.restrictHomEquivOfIsLocallySurjective
      α.hom N.isSheaf).symm_apply_apply f.val

/-- For a closed immersion with invertible coefficient map, the continuous direct image
is fully faithful. -/
private noncomputable def continuousModuleDirectImageFullyFaithful
    {S V : Scheme.{u}} (t : S ⟶ V) [IsClosedImmersion t]
    [IsIso (continuousCoefficientInverseImageMap t A)] :
    (continuousModuleDirectImage t A).FullyFaithful := by
  have : IsIso ((sheafToPresheaf _ _).map ((sheafCompose (Scheme.ProEt.topology S)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
        (continuousCoefficientInverseImageMap t A))) := inferInstance
  let ai := Scheme.ringedInverseImageAdjunction t (latticeCoefficientSheaf V A)
  have hc := Scheme.proEtale_ringed_closed_counit t (latticeCoefficientSheaf V A) ai
  have : IsIso ai.counit := NatIso.isIso_of_isIso_app _
  exact (restrictScalarsFullyFaithful _).comp ai.fullyFaithfulROfIsIsoCounit

/-- Restriction of continuous-coefficient modules to an object of the pro-étale site, as a
pushforward along `Over.map`. -/
private def continuousRestriction {X : Scheme.{u}} (U : X.ProEt) :
    SheafOfModules.{u + 1} (latticeModuleRing X A) ⥤
      SheafOfModules.{u + 1} (latticeModuleRing U.left A) := by
  let G : U.left.ProEt ⥤ X.ProEt := MorphismProperty.Over.map ⊤ U.prop
  let : G.IsContinuous (Scheme.ProEt.topology U.left) (Scheme.ProEt.topology X) :=
    Scheme.ProEt.isContinuous_overMap U.prop
  exact SheafOfModules.pushforward (F := G)
    (J := Scheme.ProEt.topology U.left) (K := Scheme.ProEt.topology X)
    (S := latticeModuleRing U.left A) (R := latticeModuleRing X A)
    ⟨{ app := fun _ ↦ 𝟙 _
       naturality := fun _ _ _ ↦ rfl }⟩

/-- Restriction followed by the slice transport is restriction to the slice site. -/
private def continuousRestrictionCompOpenSliceModules {X : Scheme.{u}} (U : X.ProEt) :
    continuousRestriction A U ⋙ openSliceModules U A ≅
      SheafOfModules.overFunctor (latticeModuleRing X A) U := by
  let G : U.left.ProEt ⥤ X.ProEt := MorphismProperty.Over.map ⊤ U.prop
  let : G.IsContinuous (Scheme.ProEt.topology U.left) (Scheme.ProEt.topology X) :=
    Scheme.ProEt.isContinuous_overMap U.prop
  let := Scheme.ProEt.sliceDense X U
  let : (Scheme.ProEt.sliceEquiv X U).functor.IsContinuous
      ((Scheme.ProEt.topology X).over U) (Scheme.ProEt.topology U.left) := inferInstance
  let H := (Scheme.ProEt.sliceEquiv X U).functor ⋙ G
  let : H.IsContinuous ((Scheme.ProEt.topology X).over U) (Scheme.ProEt.topology X) :=
    Functor.isContinuous_comp _ _ _ (Scheme.ProEt.topology U.left) _
  let e : H ≅ Over.forget U := NatIso.ofComponents (fun V ↦
    MorphismProperty.Over.isoMk (Iso.refl _)
      ((Category.id_comp _).trans (MorphismProperty.Over.w V.hom).symm)) (by
        intro V W f
        apply MorphismProperty.Over.Hom.ext
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let φ : (latticeModuleRing X A).over U ⟶
      (H.sheafPushforwardContinuous RingCat.{u + 1}
        ((Scheme.ProEt.topology X).over U) (Scheme.ProEt.topology X)).obj
          (latticeModuleRing X A) :=
    ⟨{ app := fun _ ↦ 𝟙 _
       naturality := fun _ _ _ ↦ rfl }⟩
  let ψ : latticeModuleRing U.left A ⟶
      (G.sheafPushforwardContinuous RingCat.{u + 1}
        (Scheme.ProEt.topology U.left) (Scheme.ProEt.topology X)).obj
          (latticeModuleRing X A) :=
    ⟨{ app := fun _ ↦ 𝟙 _
       naturality := fun _ _ _ ↦ rfl }⟩
  let χ : (latticeModuleRing X A).over U ⟶
      ((Scheme.ProEt.sliceEquiv X U).functor.sheafPushforwardContinuous RingCat.{u + 1}
        ((Scheme.ProEt.topology X).over U) (Scheme.ProEt.topology U.left)).obj
          (latticeModuleRing U.left A) :=
    ⟨{ app := fun _ ↦ 𝟙 _
       naturality := fun _ _ _ ↦ rfl }⟩
  refine (SheafOfModules.pushforwardComp χ ψ) ≪≫ ?_
  refine (SheafOfModules.pushforwardCongr ?_) ≪≫
    SheafOfModules.pushforwardCongr₂ φ e.symm (by
      ext V s
      rfl)
  ext V s
  rfl

/-- The slice transport of continuous-coefficient modules is an equivalence. -/
private noncomputable def openSliceEquivalence {X : Scheme.{u}} (U : X.ProEt) :
    SheafOfModules.{u + 1} (latticeModuleRing U.left A) ≌
      SheafOfModules.{u + 1} ((latticeModuleRing X A).over U) := by
  letI := Scheme.ProEt.sliceDense X U
  letI : (Scheme.ProEt.sliceEquiv X U).functor.IsContinuous
      ((Scheme.ProEt.topology X).over U) (Scheme.ProEt.topology U.left) := inferInstance
  exact SheafOfModules.pushforwardPushforwardEquivalence (Scheme.ProEt.sliceEquiv X U)
    ⟨{ app := fun _ ↦ 𝟙 _
       naturality := fun _ _ _ ↦ rfl }⟩
    ⟨{ app := fun _ ↦ 𝟙 _
       naturality := fun _ _ _ ↦ rfl }⟩
    (by
      ext V : 2
      exact ((latticeModuleRing U.left A).obj.map_id V).trans rfl)
    (by
      ext V : 2
      exact (((latticeModuleRing X A).over U).obj.map_id V).trans (by simp))

/-- Extension by zero is left adjoint to the slice restriction. -/
private def continuousModuleExtensionByZeroAdjunction {X : Scheme.{u}} (U : X.ProEt) :
    continuousModuleExtensionByZero U A ⊣
      SheafOfModules.overFunctor (latticeModuleRing X A) U ⋙
        (openSliceEquivalence A U).inverse :=
  (openSliceEquivalence A U).toAdjunction.comp
    (SheafOfModules.extensionSheafAdjunction (latticeModuleRing X A) U)

/-- For an open immersion, the unit of the extension-by-zero adjunction is an isomorphism. -/
private theorem isIso_continuousModuleExtensionByZeroAdjunction_unit {X : Scheme.{u}}
    (U : X.ProEt) [IsOpenImmersion U.hom]
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left A)) :
    IsIso ((continuousModuleExtensionByZeroAdjunction A U).unit.app P) := by
  have hsub (V : X.ProEt) : Subsingleton (V ⟶ U) := by
    constructor
    intro f g
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono U.hom).1
    exact f.w.trans g.w.symm
  have := SheafOfModules.extensionSheafAdjunction_unit_isIso (latticeModuleRing X A) U hsub
  rw [continuousModuleExtensionByZeroAdjunction, Adjunction.comp_unit_app]
  infer_instance

/-- Restriction to an object of the pro-étale site is the continuous module pullback along
its structure map. -/
private def continuousRestrictionIsoPullback {X : Scheme.{u}} (U : X.ProEt) :
    continuousRestriction A U ≅ continuousModulePullbackFunctor A U.hom := by
  let G : U.left.ProEt ⥤ X.ProEt := MorphismProperty.Over.map ⊤ U.prop
  let : G.IsContinuous (Scheme.ProEt.topology U.left) (Scheme.ProEt.topology X) :=
    Scheme.ProEt.isContinuous_overMap U.prop
  let P := Scheme.proEtaleBaseChange U.hom
  let : P.IsContinuous (Scheme.ProEt.topology X) (Scheme.ProEt.topology U.left) :=
    Scheme.proEtaleBaseChange_isContinuous U.hom
  let a : G ⊣ P := MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ U.hom U.prop trivial
  let φ : latticeModuleRing U.left A ⟶ (G.sheafPushforwardContinuous RingCat.{u + 1}
      (Scheme.ProEt.topology U.left) (Scheme.ProEt.topology X)).obj (latticeModuleRing X A) :=
    ⟨{ app := fun _ ↦ 𝟙 _
       naturality := fun _ _ _ ↦ rfl }⟩
  let ψ := continuousDirectRingMap A U.hom
  have H₁ : Functor.whiskerRight (NatTrans.op a.counit) (latticeModuleRing X A).obj =
      ψ.hom ≫ P.op.whiskerLeft φ.hom := by
    ext V s
    apply ULift.ext
    ext x
    rfl
  have H₂ : φ.hom ≫ G.op.whiskerLeft ψ.hom ≫
      Functor.whiskerRight (NatTrans.op a.unit) (latticeModuleRing U.left A).obj =
        𝟙 (latticeModuleRing U.left A).obj := by
    ext W s
    apply ULift.ext
    ext x
    have h : (a.unit.app W.unop).left ≫ pullback.fst _ _ = 𝟙 _ := by
      simp only [a]
      exact pullback.lift_fst _ _ _
    exact congrArg (fun g ↦ s.down (g x)) h
  exact (SheafOfModules.pushforwardPushforwardAdj a φ ψ H₁ H₂).leftAdjointUniq
    ((continuousModulePullbackAdjunction A U.hom).ofNatIsoRight
      (continuousModuleDirectImageIso A U.hom))

/-- For a closed immersion with invertible coefficient map, pulling back the continuous direct
image recovers the module. -/
private def continuousModulePullbackDirectImageIso {S V : Scheme.{u}} (t : S ⟶ V)
    [IsClosedImmersion t] [IsIso (continuousCoefficientInverseImageMap t A)]
    (N : SheafOfModules.{u + 1} (latticeModuleRing S A)) :
    continuousModulePullback t A ((continuousModuleDirectImage t A).obj N) ≅ N := by
  have := (continuousModuleDirectImageFullyFaithful A t).full
  have := (continuousModuleDirectImageFullyFaithful A t).faithful
  exact asIso ((continuousModulePullbackAdjunction A t).counit.app N)

/-- For an open immersion, pulling back the extension by zero recovers the module. -/
private def continuousModulePullbackExtensionByZeroIso {X : Scheme.{u}} (U : X.ProEt)
    [IsOpenImmersion U.hom] (P : SheafOfModules.{u + 1} (latticeModuleRing U.left A)) :
    continuousModulePullback U.hom A ((continuousModuleExtensionByZero U A).obj P) ≅ P := by
  have := isIso_continuousModuleExtensionByZeroAdjunction_unit A U P
  let e := openSliceEquivalence A U
  let r : continuousRestriction A U ≅
      SheafOfModules.overFunctor (latticeModuleRing X A) U ⋙ e.inverse :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ e.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (continuousRestrictionCompOpenSliceModules A U) e.inverse
  exact (continuousRestrictionIsoPullback A U).symm.app _ ≪≫ r.app _ ≪≫
    (asIso ((continuousModuleExtensionByZeroAdjunction A U).unit.app P)).symm

/-- The pullback of a closed direct image to the complementary open is zero. -/
private theorem isZero_continuousModulePullback_directImage {S V : Scheme.{u}} (t : S ⟶ V)
    [IsClosedImmersion t] (U : V.ProEt) [IsOpenImmersion U.hom] [QuasiCompact U.hom]
    (hU : Set.range U.hom = (Set.range t)ᶜ) (N : SheafOfModules.{u + 1} (latticeModuleRing S A)) :
    IsZero (continuousModulePullback U.hom A ((continuousModuleDirectImage t A).obj N)) := by
  obtain ⟨q, ⟨e⟩, -, -, -, -, hz, -⟩ :=
    Scheme.proEtale_ringed_open_closed t U hU (latticeCoefficientSheaf V A)
  have h : IsZero ((Scheme.proEtaleModuleInverseImage U.hom (latticeCoefficientSheaf V A)).obj
      ((continuousModuleDirectImage t A).obj N)) :=
    (q.inverse.map_isZero ((hz _).of_iso (e.app _))).of_iso (q.unitIso.app _)
  have := (tensorAdjunction.{u + 1, u + 1, u}
    (continuousCoefficientInverseImageMap U.hom A)).isLeftAdjoint
  exact (tensorFunctor.{u + 1, u + 1, u} _).map_isZero h

/-- The pullback of an open extension by zero to the complementary closed subscheme is zero. -/
private theorem isZero_continuousModulePullback_extensionByZero {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (U : X.ProEt) [IsOpenImmersion U.hom] [QuasiCompact U.hom]
    (hU : Set.range U.hom = (Set.range i)ᶜ)
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left A)) :
    IsZero (continuousModulePullback i A ((continuousModuleExtensionByZero U A).obj P)) := by
  obtain ⟨-, -, -, -, -, -, -, hz, -⟩ :=
    Scheme.proEtale_ringed_open_closed i U hU (latticeCoefficientSheaf X A)
  have := (tensorAdjunction.{u + 1, u + 1, u}
    (continuousCoefficientInverseImageMap i A)).isLeftAdjoint
  exact (tensorFunctor.{u + 1, u + 1, u} _).map_isZero (hz _)

/-- The continuous coefficient module of the zero module is zero. -/
private theorem isZero_continuousCoefficientModule_punit (X : Scheme.{u}) :
    IsZero (continuousCoefficientModule X A (ModuleCat.of (ULift.{u + 1} A) PUnit)) := by
  have := Scheme.CompletedConstantReduction.constant_additive X (ULift.{u + 1} A)
  have := (tensorAdjunction.{u + 1, u + 1, u} (continuousCoefficientConstantMap X A)).isLeftAdjoint
  exact (tensorFunctor.{u + 1, u + 1, u} _).map_isZero
    ((Scheme.adicLisseConstantModules X _).map_isZero (ModuleCat.isZero_of_subsingleton _))

/-- Restricting a zero module to an object of the site gives zero. -/
private theorem isZero_over {X : Scheme.{u}}
    {M : SheafOfModules.{u + 1} (latticeModuleRing X A)}
    (hM : IsZero M) (V : X.ProEt) : IsZero (M.over V) :=
  (SheafOfModules.overFunctor _ V).map_isZero hM

/-- A single terminal object covers the pro-étale site. -/
private theorem coversTop_terminal (X : Scheme.{u}) :
    (Scheme.ProEt.topology X).CoversTop (fun _ : PUnit.{u + 2} ↦ ⊤_ X.ProEt) := by
  rw [GrothendieckTopology.coversTop_iff_of_isTerminal _ (⊤_ X.ProEt) terminalIsTerminal]
  exact (Scheme.ProEt.topology X).superset_covering (fun _ f _ ↦ ⟨PUnit.unit, ⟨f⟩⟩)
    ((Scheme.ProEt.topology X).top_mem _)

/-- **Adjoining a complementary stratum.** Let `t : X ⟶ V` be an immersion and `g : C ⟶ V` an
immersion onto the complement of its range. If `N` on `X` is continuous constructible, `M` on
`V` pulls back along `i ≫ t` like `N` along `i` for every immersion `i` into `X`, and `M`
pulls back to zero along `g`, then `M` is continuous constructible. -/
private theorem isContinuousConstructible_of_isZero_complement {X V C : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace V]
    (t : X ⟶ V) [IsImmersion t] (g : C ⟶ V) [IsImmersion g]
    (hg : Set.range g = (Set.range t)ᶜ)
    (M : SheafOfModules.{u + 1} (latticeModuleRing V A))
    (N : SheafOfModules.{u + 1} (latticeModuleRing X A))
    (hN : IsContinuousConstructible X A N)
    (e : ∀ {D : Scheme.{u}} (i : D ⟶ X) [IsImmersion i],
      Nonempty (continuousModulePullback (i ≫ t) A M ≅ continuousModulePullback i A N))
    (hz : IsZero (continuousModulePullback g A M)) :
    IsContinuousConstructible V A M := by
  obtain ⟨s, hs⟩ := hN
  let D : Fin (s.n + 1) → Scheme.{u} := Fin.cases C s.domain
  let m : ∀ k, D k ⟶ V := Fin.cases g (fun k ↦ s.immersion k ≫ t)
  have hm : ∀ k, IsImmersion (m k) := Fin.cases ‹_› (fun k ↦ inferInstanceAs
    (IsImmersion (s.immersion k ≫ t)))
  have hrange (k : Fin s.n) : Set.range (m k.succ) = t '' s.stratum k := by
    rw [← s.range_immersion k, ← Set.range_comp]
    rfl
  have hrange₀ : Set.range (m 0) = (Set.range t)ᶜ := hg
  have hst : ⋃ k, s.stratum k = Set.univ := s.iUnion_stratum_eq_univ
  refine ⟨Scheme.Stratification.ofNoetherianSpace (s.n + 1) (fun k ↦ Set.range (m k))
    (fun k ↦ (m k).isLocallyClosed_range) ?_ ?_ D m hm (fun _ ↦ rfl), ?_⟩
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ Set.range t
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hst ▸ Set.mem_univ y)
      refine Set.mem_iUnion.mpr ⟨k.succ, ?_⟩
      rw [hrange]
      exact ⟨y, hk, rfl⟩
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      rw [hrange₀]
      exact hx
  · have h0 (k : Fin s.n) : Disjoint (Set.range (m 0)) (Set.range (m k.succ)) := by
      rw [hrange₀, hrange]
      exact Set.disjoint_compl_left_iff_subset.mpr (Set.image_subset_range _ _)
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact h0 j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (h0 i).symm
      | succ j =>
        simp only [Function.onFun, hrange]
        exact (Set.disjoint_image_iff t.isEmbedding.injective).mpr
          (s.pairwise_disjoint_stratum fun h ↦ hij (congrArg Fin.succ h))
  · intro k
    cases k using Fin.cases with
    | zero =>
      refine ⟨PUnit, fun _ ↦ ⊤_ C.ProEt, coversTop_terminal C, fun _ ↦
        ⟨ModuleCat.of (ULift.{u + 1} A) PUnit, inferInstance, ⟨?_⟩⟩⟩
      exact (isZero_over A hz _).iso
        (isZero_over A (isZero_continuousCoefficientModule_punit A C) _)
    | succ k =>
      obtain ⟨I, W, hW, h⟩ := hs k
      refine ⟨I, W, hW, fun i ↦ ?_⟩
      obtain ⟨P, hP, ⟨f⟩⟩ := h i
      obtain ⟨e'⟩ := e (s.immersion k)
      exact ⟨P, hP, ⟨(SheafOfModules.overFunctor _ _).mapIso e' ≪≫ f⟩⟩

end Functoriality

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- Direct image along a closed immersion of Noetherian schemes preserves continuous
constructibility of integral module sheaves. -/
theorem isContinuousConstructible_continuousModuleDirectImage {V S : Scheme.{u}}
    [IsNoetherian V] [IsNoetherian S] (t : S ⟶ V) [IsClosedImmersion t]
    (N : SheafOfModules.{u + 1} (latticeModuleRing S (latticeCoefficientIntegers l E)))
    (hN : IsContinuousConstructible S (latticeCoefficientIntegers l E) N) :
    IsContinuousConstructible V (latticeCoefficientIntegers l E)
      ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N) := by
  have := (latticeCoefficientPullback_isIso l E t).1
  let O : V.Opens := ⟨(Set.range t)ᶜ, t.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have : IsOpenImmersion (Scheme.ProEt.mk O.ι).hom := inferInstanceAs (IsOpenImmersion O.ι)
  have : QuasiCompact (Scheme.ProEt.mk O.ι).hom := inferInstanceAs (QuasiCompact O.ι)
  refine isContinuousConstructible_of_isZero_complement _ t O.ι O.range_ι _ N hN
    (fun i _ ↦ ⟨(continuousModulePullbackComp _ t i).app _ ≪≫
      (continuousModulePullbackFunctor _ i).mapIso
        (continuousModulePullbackDirectImageIso _ t N)⟩) ?_
  exact isZero_continuousModulePullback_directImage _ t (Scheme.ProEt.mk O.ι) O.range_ι N

/-- Extension by zero along a quasi-compact open immersion of Noetherian schemes preserves
continuous constructibility of integral module sheaves. -/
theorem isContinuousConstructible_continuousModuleExtensionByZero {X : Scheme.{u}}
    [IsNoetherian X] (U : X.ProEt) [IsOpenImmersion U.hom] [QuasiCompact U.hom]
    [IsNoetherian U.left]
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left (latticeCoefficientIntegers l E)))
    (hP : IsContinuousConstructible U.left (latticeCoefficientIntegers l E) P) :
    IsContinuousConstructible X (latticeCoefficientIntegers l E)
      ((continuousModuleExtensionByZero U (latticeCoefficientIntegers l E)).obj P) := by
  let g := U.hom.closedComplement
  have hg : Set.range g = (Set.range U.hom)ᶜ := Scheme.Hom.range_closedComplement U.hom
  refine isContinuousConstructible_of_isZero_complement (X := U.left) (V := X) _ U.hom g hg _ P hP
    (fun i _ ↦ ⟨(continuousModulePullbackComp _ U.hom i).app _ ≪≫
      (continuousModulePullbackFunctor _ i).mapIso
        (continuousModulePullbackExtensionByZeroIso _ U P)⟩) ?_
  refine isZero_continuousModulePullback_extensionByZero _ g U ?_ P
  rw [hg, compl_compl]
  rfl

end AlgebraicGeometry.ProEtale
