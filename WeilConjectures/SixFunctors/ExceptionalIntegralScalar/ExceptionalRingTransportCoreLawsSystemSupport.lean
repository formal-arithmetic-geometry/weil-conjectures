/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.TransportCoreData.ExceptionalRingTransportCoreData
import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.TransportCoreData.ExceptionalRingTransportCoreLawsSystemSupportMaps

/-! # Support law for exceptional integral transport

The support part of the exceptional integral transport system laws.

## References

* [Zheng, Constructions 4.1 and 5.25, Lemma 5.22 and Propositions 5.24, 5.26]
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralScalar
open ConstructibleExceptionalCoefficients

/--
The support identity of transport data whose functor is the strict system compact
support, assembled from its object and map components. -/
theorem exists_exceptional_transport_core_system_support_law
    (l : ℕ) [Fact l.Prime] (Ω : Type u) [Field Ω] [Algebra (Padic l) Ω]
    [IsAlgClosure (Padic l) Ω] (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
    [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
    [f.IsOver (Spec (.of D.k))] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (c : Compactification f)
    (operation : ∀ s : RingStage.{u} l, Operation.{u} l Ω X Y (s.stage l))
    (left : ∀ s : RingStage.{u} l,
      LeftRealization.{u} l Ω c s (operation s))
    (d : TransportCoreData l Ω D hl c operation left)
    (hs : ∀ E : FieldStage.{u} l, d.F E ⋙ (sequenceProperty l E Y).ι =
      (sequenceProperty l E X).ι ⋙
        IntegralSystemRealization.Operations.shriek l E.carrier (d.operations E) c.i ⋙
          IntegralSystemRealization.Operations.push l E.carrier (d.operations E) c.g) :
    Nonempty (∀ E : FieldStage.{u} l,
      d.F E ⋙ (sequenceProperty l E Y).ι =
        (sequenceProperty l E X).ι ⋙
          IntegralSystemRealization.Operations.shriek l E.carrier (d.operations E) c.i ⋙
            IntegralSystemRealization.Operations.push l E.carrier (d.operations E) c.g) := by
  refine ⟨fun E => ?_⟩
  refine CategoryTheory.Functor.ext
    (F := d.F E ⋙ (sequenceProperty l E Y).ι)
    (G := (sequenceProperty l E X).ι ⋙
      IntegralSystemRealization.Operations.shriek l E.carrier (d.operations E) c.i ⋙
        IntegralSystemRealization.Operations.push l E.carrier (d.operations E) c.g) ?_ ?_
  · intro K
    exact exceptional_transport_core_system_support_obj
      l Ω D hl f c operation left d E K (hs E)
  · intro K K' u
    exact exceptional_transport_core_system_support_map
      l Ω D hl f c operation left d E (hs E) u

end WeilConjectures.ExceptionalIntegralScalar
