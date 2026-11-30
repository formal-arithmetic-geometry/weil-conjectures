/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.TransportCoreData.ExceptionalRingTransportCoreLawsNormalization
import WeilConjectures.SixFunctors.IntegralSystemRealization.Open.OpenSupportStepBounds
import WeilConjectures.SixFunctors.IntegralSystemRealization.Proper.ProperSupportStepBounds

/-! # Transport data with the strict support functor

The system compact support `Rg_* j_!` of a compactification preserves the reconstruction
domain `sequenceProperty`. Hence it lifts to a functor between the reconstruction
categories, and every `TransportCoreData` can be rebased onto this lift. The rebased data
satisfy the support identity on the nose.

## References

* [Zheng, Constructions 4.1 and 5.25, Lemma 5.22 and Propositions 5.24, 5.26]
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralScalar
open ConstructibleExceptionalCoefficients

/-- Systems in the integral realization domain satisfy the reconstruction predicate. -/
theorem sequenceProperty_of_good (l : ℕ) [Fact l.Prime] (E : FieldStage.{u} l)
    (T : Scheme.{u}) (N : coefficientSequenceDerived l E.carrier T)
    (hN : IntegralSystemRealization.Good l E.carrier T N) : sequenceProperty l E T N := by
  obtain ⟨a, b, c, d, hab, hcd, h⟩ := hN.2.1
  refine ⟨hN.1, a, b, c, d, hab, hcd,
    fun n ↦ ⟨⟨(h n).1, c, d, (h n).2.2⟩, ?_, ?_, (h n).2.2⟩⟩
  · rw [DerivedCategory.isGE_iff]
    intro i hi
    by_contra hz
    exact absurd ((h n).2.1 hz).1 (not_le.mpr hi)
  · rw [DerivedCategory.isLE_iff]
    intro i hi
    by_contra hz
    exact absurd ((h n).2.1 hz).2 (not_le.mpr hi)

/-- A functor between conjugate categories is recovered from its conjugate. -/
def unrealizeIso {C₁ N₁ C₂ N₂ : Type*} [Category C₁] [Category N₁] [Category C₂]
    [Category N₂] (eX : C₁ ≌ N₁) (eY : C₂ ≌ N₂) (F : N₁ ⥤ N₂) :
    eX.inverse ⋙ PurReconstruction.realized eX eY F ⋙ eY.functor ≅ F :=
  Functor.isoWhiskerLeft (eX.inverse ⋙ eX.functor ⋙ F) eY.counitIso ≪≫
    Functor.rightUnitor _ ≪≫ eX.invFunIdAssoc F

/-- Functors with isomorphic conjugates are isomorphic. -/
def isoOfRealizedIso {C₁ N₁ C₂ N₂ : Type*} [Category C₁] [Category N₁] [Category C₂]
    [Category N₂] (eX : C₁ ≌ N₁) (eY : C₂ ≌ N₂) {F F' : N₁ ⥤ N₂}
    (e : PurReconstruction.realized eX eY F ≅ PurReconstruction.realized eX eY F') :
    F ≅ F' :=
  (unrealizeIso eX eY F).symm ≪≫
    Functor.isoWhiskerLeft eX.inverse (Functor.isoWhiskerRight e eY.functor) ≪≫
    unrealizeIso eX eY F'

section SupportLift

variable (l : ℕ) [Fact l.Prime] (Ω : Type u) [Field Ω] [Algebra (Padic l) Ω]
  [IsAlgClosure (Padic l) Ω] (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
  {X Y : Scheme.{u}} {f : X ⟶ Y}
  [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
  [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
  [f.IsOver (Spec (.of D.k))] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (c : Compactification f)
  (operation : ∀ s : RingStage.{u} l, Operation.{u} l Ω X Y (s.stage l))
  (left : ∀ s : RingStage.{u} l, LeftRealization.{u} l Ω c s (operation s))
  (d : TransportCoreData l Ω D hl c operation left)

/-- The system compact support `Rg_* j_!` preserves the reconstruction predicate. -/
theorem TransportCoreData.sequenceProperty_support (E : FieldStage.{u} l)
    (N : (sequenceProperty l E X).FullSubcategory) :
    sequenceProperty l E Y
      ((IntegralSystemRealization.Operations.push l E.carrier (d.operations E) c.g).obj
        ((IntegralSystemRealization.Operations.shriek l E.carrier (d.operations E) c.i).obj
          N.obj)) := by
  let U : Over (Spec (.of D.k)) := Over.mk (X ↘ Spec (.of D.k))
  let V : Over (Spec (.of D.k)) := Over.mk (c.g ≫ Y ↘ Spec (.of D.k))
  let W : Over (Spec (.of D.k)) := Over.mk (Y ↘ Spec (.of D.k))
  let j : U ⟶ V := Over.homMk c.i (by
    change c.i ≫ c.g ≫ Y ↘ Spec (.of D.k) = X ↘ Spec (.of D.k)
    rw [← Category.assoc, ← c.comm, comp_over f (Spec (.of D.k))])
  let g : V ⟶ W := Over.homMk c.g rfl
  have : LocallyOfFiniteType U.hom :=
    inferInstanceAs (LocallyOfFiniteType (X ↘ Spec (.of D.k)))
  have : QuasiCompact U.hom := inferInstanceAs (QuasiCompact (X ↘ Spec (.of D.k)))
  have : LocallyOfFiniteType V.hom :=
    inferInstanceAs (LocallyOfFiniteType (c.g ≫ Y ↘ Spec (.of D.k)))
  have : QuasiCompact V.hom :=
    inferInstanceAs (QuasiCompact (c.g ≫ Y ↘ Spec (.of D.k)))
  have : LocallyOfFiniteType W.hom :=
    inferInstanceAs (LocallyOfFiniteType (Y ↘ Spec (.of D.k)))
  have : QuasiCompact W.hom := inferInstanceAs (QuasiCompact (Y ↘ Spec (.of D.k)))
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion c.i)
  have : QuasiCompact j.left :=
    IntegralSystemRealization.compactOpenQuasiCompact c inferInstance
  have : IsProper g.left := c.isProper
  let K := (d.reconstruction E true).equivalence.inverse.obj N
  obtain ⟨hJ, hK⟩ := IntegralSystemRealization.openSupportStep_bounds l E.carrier D hl
    (d.operations E) j N.obj (sequenceProperty_good l E X N.obj N.property) K.obj K.property.1
  exact sequenceProperty_of_good l E Y _
    (IntegralSystemRealization.properSupportStep_bounds l E.carrier D hl (d.operations E) g
      _ hJ _ hK).1

/-- The system compact support `Rg_* j_!` as a functor between reconstruction categories. -/
def TransportCoreData.supportFunctor (E : FieldStage.{u} l) :
    (sequenceProperty l E X).FullSubcategory ⥤ (sequenceProperty l E Y).FullSubcategory :=
  (sequenceProperty l E Y).lift ((sequenceProperty l E X).ι ⋙
    IntegralSystemRealization.Operations.shriek l E.carrier (d.operations E) c.i ⋙
      IntegralSystemRealization.Operations.push l E.carrier (d.operations E) c.g)
    (d.sequenceProperty_support l Ω D hl c operation left E)

/-- The support functor is the system compact support on underlying systems. -/
theorem TransportCoreData.supportFunctor_comp_ι (E : FieldStage.{u} l) :
    d.supportFunctor l Ω D hl c operation left E ⋙ (sequenceProperty l E Y).ι =
      (sequenceProperty l E X).ι ⋙
        IntegralSystemRealization.Operations.shriek l E.carrier (d.operations E) c.i ⋙
          IntegralSystemRealization.Operations.push l E.carrier (d.operations E) c.g :=
  rfl

/-- The support functor is isomorphic to the transported functor `d.F`. -/
def TransportCoreData.supportIso (E : FieldStage.{u} l) :
    d.supportFunctor l Ω D hl c operation left E ≅ d.F E :=
  isoOfRealizedIso (d.reconstruction E true).equivalence (d.reconstruction E false).equivalence
    ((((finiteTorConstructibleIntegral l E.carrier Y).fullyFaithfulι.whiskeringRight
      (finiteTorConstructibleIntegralCategory l E.carrier X)).preimageIso
        (left (.integral E) ≪≫
          (d.supportRealization l Ω D hl c operation left E
            (d.supportFunctor l Ω D hl c operation left E)
            (d.supportFunctor_comp_ι l Ω D hl c operation left E)).symm)).symm ≪≫
      d.realizeF E)

/-- Replace the transported functor by an isomorphic one, transporting the adjunction,
the realization comparison and the finite evaluations along the isomorphism. -/
def TransportCoreData.rebase
    (F : ∀ E : FieldStage.{u} l, (sequenceProperty l E X).FullSubcategory ⥤
      (sequenceProperty l E Y).FullSubcategory)
    (e : ∀ E : FieldStage.{u} l, F E ≅ d.F E) :
    TransportCoreData l Ω D hl c operation left where
  leftShift := d.leftShift
  reconstruction := d.reconstruction
  operations := d.operations
  realizations := d.realizations
  F := F
  G := d.G
  adjunction E := (d.adjunction E).ofNatIsoLeft (e E).symm
  realizeF E := d.realizeF E ≪≫
    Functor.isoWhiskerLeft (d.reconstruction E true).equivalence.functor
      (Functor.isoWhiskerRight (e E).symm (d.reconstruction E false).equivalence.inverse)
  evaluationF E n := Functor.isoWhiskerRight (e E) _ ≪≫ d.evaluationF E n
  evaluationG _ _ := Adjunction.compatibleRightComparison _ _ _
  integralLeft := d.integralLeft

/-- The transport data rebased onto the strict system compact support. -/
def TransportCoreData.supportLift : TransportCoreData l Ω D hl c operation left :=
  d.rebase l Ω D hl c operation left (d.supportFunctor l Ω D hl c operation left)
    (d.supportIso l Ω D hl c operation left)

/-- The rebased transport data satisfy the support identity on the nose. -/
theorem TransportCoreData.supportLift_support (E : FieldStage.{u} l) :
    (d.supportLift l Ω D hl c operation left).F E ⋙ (sequenceProperty l E Y).ι =
      (sequenceProperty l E X).ι ⋙
        IntegralSystemRealization.Operations.shriek l E.carrier
          ((d.supportLift l Ω D hl c operation left).operations E) c.i ⋙
          IntegralSystemRealization.Operations.push l E.carrier
            ((d.supportLift l Ω D hl c operation left).operations E) c.g :=
  rfl

end SupportLift

end WeilConjectures.ExceptionalIntegralScalar
