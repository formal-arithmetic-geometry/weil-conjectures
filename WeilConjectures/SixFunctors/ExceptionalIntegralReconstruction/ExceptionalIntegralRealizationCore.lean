/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralReconstructionInterfaces
import WeilConjectures.SixFunctors.IntegralSystemRealization.ConstructibleReductionGood
import WeilConjectures.SixFunctors.IntegralSystemRealization.Open.IntegralOpenMateNormalization
import WeilConjectures.SixFunctors.IntegralSystemRealization.Open.OpenSupportStepBounds
import WeilConjectures.SmoothPurity.Supporting.DirectImagesConstructible
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.IntegralTowers
import WeilConjectures.SmoothPurity.Pur.PurReductionLimitShiftUnique
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportMapRealization
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralRealizationShift
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralRightCompositeShift
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportShift
import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalSystemComparisonShift
import WeilConjectures.SixFunctors.IntegralSystemRealization.IntegralSystemOperationModels
import WeilConjectures.SixFunctors.IntegralSystemRealization.Reduction.IntegralReductionPullbackModel

/-!
# The integral proper/open realization of a system adjunction

For a normalized system adjunction, the integral left operation `R lim ∘ s.left ∘ red`
is compared with the integral proper/open word `Rg_* j_!` once the system word `s.left` is
identified with the system operations `Operations.push ∘ Operations.shriek`.

## Main definitions

* `integralLeftShift`: the shift of the integral left operation transported from the ambient
  composite `R lim ∘ s.left ∘ red`.
* `openRealization`: the integral open comparison `R lim (j_! red K) ≅ j_! K` on finite-Tor
  integral complexes.
* `systemRealization`: the realization of the integral left operation by `Rg_* j_!`, given an
  identification of `s.left` with the system operations.
* `RealizationCore`: the non-formal part of a `Realization`.

## Main statements

* `integralLeft_isTriangulated`: the integral left operation is triangulated for its
  transported shift.
* `openRealization_isIso`: the open reduction mate and the reconstruction unit of `j_! K` are
  invertible for finite-Tor integral complexes `K`.

## References

* [Zheng, Section 5, Construction 5.25 and Proposition 5.24]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

attribute [local instance] integralTriangulated systemLeftShift systemRightShift

/-- Inverse invertible unit components are natural. -/
private theorem inv_unit_naturality {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    {L : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (adj : L ⊣ R) {A B : C₁} (g : A ⟶ B)
    [IsIso (adj.unit.app A)] [IsIso (adj.unit.app B)] :
    inv (adj.unit.app A) ≫ g = R.map (L.map g) ≫ inv (adj.unit.app B) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← Functor.comp_map, ← adj.unit.naturality g,
    Functor.id_map, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

/-- The shift of the integral left operation, transported from the ambient composite
`R lim ∘ s.left ∘ red` along `leftComposite`. -/
@[instance_reducible]
def integralLeftShift (rX : Reconstruction l E X) (rY : Reconstruction l E Y)
    (s : Systems l E c) (a : SystemAdjunction l E c s) :
    (integralLeft l E c rX rY s a).CommShift ℤ :=
  letI := rX.shifts.reduction_shift
  letI := rY.shifts.limit_shift
  Functor.CommShift.ofComp (leftComposite l E c rX rY s a) ℤ

/-- The transported shift makes `leftComposite` commute with shifts. -/
theorem leftComposite_commShift (rX : Reconstruction l E X) (rY : Reconstruction l E Y)
    (s : Systems l E c) (a : SystemAdjunction l E c s) :
    letI := integralLeftShift l E c rX rY s a
    letI := rX.shifts.reduction_shift
    letI := rY.shifts.limit_shift
    (leftComposite l E c rX rY s a).hom.CommShift ℤ :=
  letI := rX.shifts.reduction_shift
  letI := rY.shifts.limit_shift
  Functor.CommShift.ofComp_compatibility (leftComposite l E c rX rY s a) ℤ

/-- The system word `s.left` is triangulated: the proper/open word is exact for the shift of
the transport record, and the coordinate changes are exact equivalences. -/
theorem Systems.left_isTriangulated (s : Systems l E c) : (s.left l E c).IsTriangulated := by
  let := s.transport.val.leftShift
  have : (exceptionalProSupport s.properOpen).IsTriangulated := s.transport.property.2.2.2.2.2.2.1
  let : (integralExceptionalCoordinates l E X).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E X).Additive
  let : (integralExceptionalCoordinates l E Y).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E Y).Additive
  have : (coordinates l E X).functor.IsTriangulated :=
    inferInstanceAs
      (integralExceptionalCoordinates l E X).asEquivalence.functor.mapDerivedCategory.IsTriangulated
  have : (coordinates l E Y).inverse.IsTriangulated :=
    inferInstanceAs
      (integralExceptionalCoordinates l E Y).asEquivalence.inverse.mapDerivedCategory.IsTriangulated
  exact inferInstanceAs (((coordinates l E X).functor ⋙ exceptionalProSupport s.properOpen ⋙
    (coordinates l E Y).inverse).IsTriangulated)

/-- The integral left operation is triangulated for its transported shift: its composite with
the inclusion is the total limit of the triangulated system word on reductions. -/
theorem integralLeft_isTriangulated (rX : Reconstruction l E X) (rY : Reconstruction l E Y)
    (s : Systems l E c) (a : SystemAdjunction l E c s) :
    letI := integralLeftShift l E c rX rY s a
    (integralLeft l E c rX rY s a).IsTriangulated := by
  let := integralLeftShift l E c rX rY s a
  let := rX.shifts.reduction_shift
  let := rY.shifts.limit_shift
  have := rX.shifts.isTriangulated_reduction
  have := rY.shifts.isTriangulated_limit
  have := s.left_isTriangulated l E c
  have := leftComposite_commShift l E c rX rY s a
  exact (Functor.isTriangulated_iff_comp_right (leftComposite l E c rX rY s a)).2 inferInstance

variable (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
  [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
  [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
  [f.IsOver (Spec (.of D.k))] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

include hl

omit [IsSeparated f] [LocallyOfFiniteType f] in
/-- The open reduction mate and the reconstruction unit of `j_! K` are invertible on
finite-Tor integral complexes. -/
theorem openRealization_isIso (o : Operations l E) (m : RealizationModel l E o)
    (K : finiteTorConstructibleIntegralCategory l E X) :
    IsIso ((calculus l E c.Z).adjunction.unit.app ((ringedOpen l E c.i).obj K.obj)) ∧
      IsIso ((m.openReduction l E c.i).app K.obj) := by
  let U : Over (Spec (.of D.k)) := Over.mk (X ↘ Spec (.of D.k))
  let V : Over (Spec (.of D.k)) := Over.mk (c.g ≫ Y ↘ Spec (.of D.k))
  let j : U ⟶ V := Over.homMk c.i (by
    change c.i ≫ c.g ≫ Y ↘ Spec (.of D.k) = X ↘ Spec (.of D.k)
    rw [← Category.assoc, ← c.comm, comp_over f (Spec (.of D.k))])
  have : LocallyOfFiniteType U.hom :=
    inferInstanceAs (LocallyOfFiniteType (X ↘ Spec (.of D.k)))
  have : QuasiCompact U.hom := inferInstanceAs (QuasiCompact (X ↘ Spec (.of D.k)))
  have : LocallyOfFiniteType V.hom :=
    inferInstanceAs (LocallyOfFiniteType (c.g ≫ Y ↘ Spec (.of D.k)))
  have : QuasiCompact V.hom :=
    inferInstanceAs (QuasiCompact (c.g ≫ Y ↘ Spec (.of D.k)))
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion c.i)
  have : QuasiCompact c.i := compactOpenQuasiCompact c inferInstance
  have : QuasiCompact j.left := inferInstanceAs (QuasiCompact c.i)
  have hK : sfIntegralConstructible l E X K.obj := K.property.1
  have hg := constructibleReduction_good l E D hl U K.obj hK
  have hj := (openSupportStep_bounds l E D hl o j _ hg K.obj hK).1
  have hX : IsUnit (l : Γ(X, ⊤)) := by
    simpa only [map_natCast] using (finiteFieldDatumPrimeUnit D l hl).map
      ((Scheme.ΓSpecIso (.of D.k)).inv ≫ (X ↘ Spec (.of D.k)).appTop).hom
  have hZ : IsUnit (l : Γ(c.Z, ⊤)) := by
    simpa only [map_natCast] using (finiteFieldDatumPrimeUnit D l hl).map
      ((Scheme.ΓSpecIso (.of D.k)).inv ≫ (c.g ≫ Y ↘ Spec (.of D.k)).appTop).hom
  exact integralOpenMateNormalization l E o m c.i hX hZ K.obj hK hg hj

/-- The integral open comparison `R lim (j_! red K) ≅ j_! K` on finite-Tor integral
complexes: the open reduction mate followed by the inverse reconstruction unit. -/
def openRealization (o : Operations l E) (m : RealizationModel l E o) :
    (finiteTorConstructibleIntegral l E X).ι ⋙ (calculus l E X).reduction ⋙
        Operations.shriek l E o c.i ⋙ coefficientSequenceLimit l E c.Z ≅
      (finiteTorConstructibleIntegral l E X).ι ⋙ ringedOpen l E c.i :=
  NatIso.ofComponents
    (fun K ↦
      haveI := (openRealization_isIso l E c D hl o m K).1
      haveI := (openRealization_isIso l E c D hl o m K).2
      (coefficientSequenceLimit l E c.Z).mapIso (asIso ((m.openReduction l E c.i).app K.obj)) ≪≫
        (asIso ((calculus l E c.Z).adjunction.unit.app ((ringedOpen l E c.i).obj K.obj))).symm)
    (fun {K K'} g ↦ by
      have := (openRealization_isIso l E c D hl o m K).1
      have := (openRealization_isIso l E c D hl o m K').1
      have h₁ := (m.openReduction l E c.i).naturality g.hom
      dsimp at h₁ ⊢
      rw [Category.assoc, inv_unit_naturality (calculus l E c.Z).adjunction
        ((ringedOpen l E c.i).map g.hom), ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
        h₁])

/-- The realization of the integral left operation by the integral proper/open word `Rg_* j_!`,
given an identification `e` of the system word `s.left` with the system operations: the
reconstruction comparison, the identification, the proper direct-image comparison of the
model and the open comparison. -/
def systemRealization (rX : Reconstruction l E X) (rY : Reconstruction l E Y)
    (s : Systems l E c) (a : SystemAdjunction l E c s) (o : Operations l E)
    (m : RealizationModel l E o)
    (e : s.left l E c ≅ Operations.shriek l E o c.i ⋙ Operations.push l E o c.g) :
    integralLeft l E c rX rY s a ⋙ (finiteTorConstructibleIntegral l E Y).ι ≅
      (finiteTorConstructibleIntegral l E X).ι ⋙
        PurCompactSupport.image (PurCompactSupport.completed l E) c :=
  leftComposite l E c rX rY s a ≪≫
    Functor.isoWhiskerLeft
      ((finiteTorConstructibleIntegral l E X).ι ⋙ (calculus l E X).reduction)
      (Functor.isoWhiskerRight e (coefficientSequenceLimit l E Y)) ≪≫
    Functor.isoWhiskerLeft
      ((finiteTorConstructibleIntegral l E X).ι ⋙ (calculus l E X).reduction ⋙
        Operations.shriek l E o c.i) (m.push l E c.g) ≪≫
    Functor.isoWhiskerRight (openRealization l E c D hl o m) (ringedPush l E c.g)

/-- The part of a `Realization` that is not determined formally: an identification of the
system word `s.left` with the system operations, normalized against the finite proper/open
projections and compatible with shifts, and compatibility of the reconstruction comparisons
and of `systemRealization` with shifts. The shift of the integral left operation is
`integralLeftShift`, and that of the integral right operation is its adjoint shift. Exactness
of the integral left operation holds for every system (`integralLeft_isTriangulated`). -/
structure RealizationCore (rX : Reconstruction l E X) (rY : Reconstruction l E Y)
    (s : Systems l E c) (a : SystemAdjunction l E c s) where
  operations : Operations l E
  model : RealizationModel l E operations
  systemLeft : s.left l E c ≅
    Operations.shriek l E operations c.i ⋙ Operations.push l E operations c.g
  systemLeft_normalization : ∀
    (A : DerivedCategory (strictEtaleCoefficientSystem X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E))) (n : ℕ)
    (h : DerivedCategory.TStructure.t.plus
      ((integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj
        ((s.ordinary.PX.evaluation n).obj A))),
    (coefficientSequenceDerivedEvaluation l E Y n).map
      (s.supportMap l E c A ≫ systemLeft.hom.app (s.etaleInput l E c A)) ≫
      (supportEvaluation l E operations c n).hom.app (s.etaleInput l E c A) =
    (s.supportProjection l E c A n h).hom
  systemLeftShift :
    letI := systemOpenShift l E operations c.i
    letI := systemPushShift l E operations c.g
    systemLeft.hom.CommShift ℤ
  rightCompositeShift :
    letI := integralLeftShift l E c rX rY s a
    letI := (integralAdjunction l E c rX rY s a).rightAdjointCommShift ℤ
    letI := rY.shifts.reduction_shift
    letI := rX.shifts.limit_shift
    (rightComposite l E c rX rY s a).hom.CommShift ℤ
  realizationShift :
    letI := integralLeftShift l E c rX rY s a
    letI := ambientShift l E c
    (systemRealization l E c D hl rX rY s a operations model systemLeft).hom.CommShift ℤ

/-- A `RealizationCore` and uniform bounds for the system operations determine a
`Realization`: the realization is `systemRealization`, and the identification with the
prescribed tower compact support is read off from it. -/
def RealizationCore.toRealization {rX : Reconstruction l E X} {rY : Reconstruction l E Y}
    {s : Systems l E c} {a : SystemAdjunction l E c s}
    (C : RealizationCore l E c D hl rX rY s a)
    (hL : UniformBounds l E (s.left l E c)) (hR : UniformBounds l E (s.exceptional l E c)) :
    Realization l E c D hl rX rY s a :=
  letI := integralLeftShift l E c rX rY s a
  haveI : (integralLeft l E c rX rY s a).IsTriangulated :=
    integralLeft_isTriangulated l E c rX rY s a
  letI := (integralAdjunction l E c rX rY s a).rightAdjointCommShift ℤ
  haveI := (integralAdjunction l E c rX rY s a).commShift_of_leftAdjoint ℤ
  letI := ambientShift l E c
  letI : (prescribed l E c D hl).CommShift ℤ :=
    Functor.CommShift.ofIso (prescribedRealization l E c D hl).symm ℤ
  haveI : NatTrans.CommShift (prescribedRealization l E c D hl).symm.hom ℤ :=
    Functor.CommShift.ofIso_compatibility (prescribedRealization l E c D hl).symm ℤ
  haveI : NatTrans.CommShift (prescribedRealization l E c D hl).hom ℤ :=
    NatTrans.CommShift.of_iso_inv (prescribedRealization l E c D hl).symm ℤ
  haveI : (finiteTorConstructibleIntegral l E Y).IsClosedUnderIsomorphisms := by
    rw [ProEtale.finiteTorConstructibleIntegral_eq_sfIntegralConstructible l E D hl Y]
    exact sfIntegralConstructible_isClosedUnderIsomorphisms l E Y
  let R := systemRealization l E c D hl rX rY s a C.operations C.model C.systemLeft
  haveI : NatTrans.CommShift R.hom ℤ := C.realizationShift
  have hstable (K : finiteTorConstructibleIntegralCategory l E X) :
      finiteTorConstructibleIntegral l E Y ((prescribed l E c D hl).obj K) :=
    (finiteTorConstructibleIntegral l E Y).prop_of_iso
      (R.app K ≪≫ ((prescribedRealization l E c D hl).app K).symm)
      ((integralLeft l E c rX rY s a).obj K).property
  let P := (finiteTorConstructibleIntegral l E Y).lift (prescribed l E c D hl) hstable
  let e : integralLeft l E c rX rY s a ⋙ (finiteTorConstructibleIntegral l E Y).ι ≅
      P ⋙ (finiteTorConstructibleIntegral l E Y).ι :=
    R ≪≫ (prescribedRealization l E c D hl).symm ≪≫
      ((finiteTorConstructibleIntegral l E Y).liftCompιIso _ hstable).symm
  let i := ((finiteTorConstructibleIntegral l E Y).fullyFaithfulι.whiskeringRight _).preimageIso e
  have hi : Functor.whiskerRight i.hom (finiteTorConstructibleIntegral l E Y).ι = e.hom :=
    ((finiteTorConstructibleIntegral l E Y).fullyFaithfulι.whiskeringRight _).map_preimage
      e.hom
  { operations := C.operations
    model := C.model
    systemLeft := C.systemLeft
    systemLeft_normalization := C.systemLeft_normalization
    systemLeftShift := C.systemLeftShift
    leftBounds := hL
    rightBounds := hR
    leftAdditive := inferInstance
    rightAdditive := (integralAdjunction l E c rX rY s a).right_adjoint_additive
    leftShift := integralLeftShift l E c rX rY s a
    rightShift := (integralAdjunction l E c rX rY s a).rightAdjointCommShift ℤ
    leftExact := integralLeft_isTriangulated l E c rX rY s a
    rightExact := (integralAdjunction l E c rX rY s a).isTriangulated_rightAdjoint
    unitShift := inferInstance
    counitShift := inferInstance
    rightShift_adjoint := rfl
    prescribedStable := hstable
    identification := i
    realization := R
    openUnit := fun K ↦ (openRealization_isIso l E c D hl C.operations C.model K).1
    primitive := fun _ ↦ rfl
    normalization := fun K ↦ by
      have := congr_app hi K
      simpa [e, ObjectProperty.liftCompιIso] using this
    leftCompositeShift := leftComposite_commShift l E c rX rY s a
    rightCompositeShift := C.rightCompositeShift
    realizationShift := C.realizationShift
    prescribedShift := inferInstance
    prescribedRealizationShift := inferInstance
    prescribedLiftShift := inferInstance
    prescribedLiftShift_inclusion := inferInstance
    identificationShift := by
      refine NatTrans.CommShift.of_comp_faithful (G := (finiteTorConstructibleIntegral l E Y).ι) ?_
      rw [hi]
      dsimp only [e, Iso.trans_hom]
      infer_instance }

omit [IsSeparated f] [LocallyOfFiniteType f] in
/-- A normalized system adjunction admits, for a suitable choice `t` of transport shifts on
the same functors, a `RealizationCore`. -/
theorem exceptionalIntegralRealizationCore (rX : Reconstruction l E X) (rY : Reconstruction l E Y)
    (s : Systems l E c) (a : SystemAdjunction l E c s) :
    ∃ t : ExceptionalSystemTransport s.right s.siteX s.siteY s.siteZ
      s.properOpen s.comparison,
      Nonempty (RealizationCore l E c D hl rX rY { s with transport := t }
        (a.withTransport l E c s t)) := by
  obtain ⟨o, -, -, -⟩ := integralSystemOperationModels l E
  obtain ⟨m⟩ := integralReductionPullbackModel l E o
  refine ⟨realizationTransport l E c s o, ⟨{
    operations := o
    model := m
    systemLeft := systemLeftBridge l E c { s with transport := realizationTransport l E c s o } o
    systemLeft_normalization := systemLeftBridge_normalization l E c _ o
    systemLeftShift := systemLeftBridge_commShift l E c s o
    rightCompositeShift := rightComposite_commShift l E c rX rY s o _ (by
      rw [supportShift_eq]
      exact exceptionalSystemOriginComparison_commShift s.comparison)
    realizationShift := by
      let := integralLeftShift l E c rX rY { s with transport := realizationTransport l E c s o }
        (a.withTransport l E c s (realizationTransport l E c s o))
      let := ambientShift l E c
      let := rX.shifts.reduction_shift
      let := rY.shifts.limit_shift
      let := systemLeftShift l E c { s with transport := realizationTransport l E c s o }
      have := leftComposite_commShift l E c rX rY
        { s with transport := realizationTransport l E c s o }
        (a.withTransport l E c s (realizationTransport l E c s o))
      have := realizationRest_commShift l E o m c (finiteTorConstructibleIntegral l E X).ι
        (Systems.left l E c { s with transport := realizationTransport l E c s o })
        (systemLeftBridge l E c { s with transport := realizationTransport l E c s o } o)
        (openRealization l E c D hl o m) rX.shifts rY.shifts (systemLeftBridge_commShift l E c s o)
        (fun K ↦ (openRealization_isIso l E c D hl o m K).1)
        (fun K ↦ by simp [openRealization])
      exact (inferInstance : NatTrans.CommShift
        ((leftComposite l E c rX rY { s with transport := realizationTransport l E c s o }
          (a.withTransport l E c s (realizationTransport l E c s o))).hom ≫
        (realizationRest l E o m c (finiteTorConstructibleIntegral l E X).ι
          (Systems.left l E c { s with transport := realizationTransport l E c s o })
          (systemLeftBridge l E c { s with transport := realizationTransport l E c s o } o)
          (openRealization l E c D hl o m)).hom) ℤ) }⟩⟩

end WeilConjectures.ExceptionalIntegralReconstruction
