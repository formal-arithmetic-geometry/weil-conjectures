/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.ExceptionalIntegralLeftScalarData
import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.RegularQuotientReverseCompactSupportMate
import WeilConjectures.CategoryTheory.Adjunction.MateSymmRestrict
import WeilConjectures.CategoryTheory.Adjunction.MateRestrictionComparison

/-! # The opposite compact-support mate for a regular quotient

The opposite mate of the prescribed left scalar comparison is invertible under the reverse
regular-quotient adjunctions.

## Implementation details

Whether the mate is invertible does not depend on the choice of the left adjoints
(`isIso_mateEquiv_symm_of_isIso`), so they may be taken to be the restrictions of the ambient
reverse adjunctions `regularQuotientReverseAdjunction` (derived restriction followed by `[-1]`)
to the finite-Tor categories. The normalization `q_normalized` identifies `q` with the ambient
compact-support comparison through the left realizations and the scalar realizations, so the
mate of the restricted adjunctions is invertible as soon as the ambient mate is
(`isIso_mateEquiv_symm_restrictFullyFaithful`), which is
`isIso_mateEquiv_symm_regularQuotientReverseAdjunction`.

## References

* [Zheng, Lemma 5.22 and Proposition 5.26]
* [Stacks, Tag 07A6], [Stacks, Tag 0A70], [Stacks, Tag 0A71], [Stacks, Tag 0GL6]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralScalar
open ConstructibleExceptionalCoefficients
variable (l : ℕ) [Fact l.Prime]
variable (Ω : Type u) [Field Ω] [Algebra (Padic l) Ω] [IsAlgClosure (Padic l) Ω]

/-- The opposite mate of the prescribed left scalar comparison is invertible
under reverse regular-quotient adjunctions. No exceptional right mate appears here. -/
theorem regularQuotientOppositeCompactSupportMate
    (D : FiniteFieldDatum.{u}) (_hl : l ≠ D.p)
    {X Y : Scheme.{u}} {f : X ⟶ Y}
    [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
    [LocallyOfFiniteType (X ↘ Spec (.of D.k))]
    [QuasiCompact (X ↘ Spec (.of D.k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of D.k))]
    [QuasiCompact (Y ↘ Spec (.of D.k))]
    [f.IsOver (Spec (.of D.k))] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (c : Compactification f)
    (operation : ∀ s : RingStage.{u} l, Operation.{u} l Ω X Y (s.stage l))
    (left : ∀ s : RingStage.{u} l, LeftRealization.{u} l Ω c s (operation s))
    (d : LeftMates l Ω c operation left) (E : FieldStage.{u} l) (n : ℕ)
    (RX : C.{u} l Ω X (.finite E ⟨n + 1, Nat.succ_pos n⟩) ⥤
          C.{u} l Ω X (.integral E))
      (RY : C.{u} l Ω Y (.finite E ⟨n + 1, Nat.succ_pos n⟩) ⥤
          C.{u} l Ω Y (.integral E))
      (ax : RX ⊣ (d.scalar (s := .integral E)
        (t := .finite E ⟨n + 1, Nat.succ_pos n⟩)
        (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n))
        (Allowed.reduction E ⟨n + 1, Nat.succ_pos n⟩) true).functor)
      (ay : RY ⊣ (d.scalar (s := .integral E)
        (t := .finite E ⟨n + 1, Nat.succ_pos n⟩)
        (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n))
        (Allowed.reduction E ⟨n + 1, Nat.succ_pos n⟩) false).functor) :
      IsIso ((mateEquiv ax ay).symm
        (d.q (s := .integral E) (t := .finite E ⟨n + 1, Nat.succ_pos n⟩)
          (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n))
          (Allowed.reduction E ⟨n + 1, Nat.succ_pos n⟩)).inv) := by
  let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
  let ha := Allowed.reduction E ⟨n + 1, Nat.succ_pos n⟩
  let SX := d.scalar (s := .integral E) (t := .finite E ⟨n + 1, Nat.succ_pos n⟩) a ha true
  let SY := d.scalar (s := .integral E) (t := .finite E ⟨n + 1, Nat.succ_pos n⟩) a ha false
  let PXB := finiteTorConstructible l E.carrier (n + 1) (Nat.succ_pos n) X
  let PXA := finiteTorConstructibleIntegral l E.carrier X
  let PYB := finiteTorConstructible l E.carrier (n + 1) (Nat.succ_pos n) Y
  let PYA := finiteTorConstructibleIntegral l E.carrier Y
  let LX := PXA.lift (PXB.ι ⋙ scalarReductionDerivedRestriction.{u, u} l E.carrier X n ⋙
      shiftFunctor (DerivedCategory (scalarReductionSource.{u, u} l E.carrier X)) (-1 : ℤ))
    (fun K ↦ finiteTorConstructibleIntegral_regularQuotientReverse l E n X K.obj K.property)
  let LY := PYA.lift (PYB.ι ⋙ scalarReductionDerivedRestriction.{u, u} l E.carrier Y n ⋙
      shiftFunctor (DerivedCategory (scalarReductionSource.{u, u} l E.carrier Y)) (-1 : ℤ))
    (fun K ↦ finiteTorConstructibleIntegral_regularQuotientReverse l E n Y K.obj K.property)
  have hXB : (RingStage.inclusion.{u} l Ω X (.finite E ⟨n + 1, Nat.succ_pos n⟩)).FullyFaithful :=
    PXB.fullyFaithfulι
  have hXA : (RingStage.inclusion.{u} l Ω X (.integral E)).FullyFaithful := PXA.fullyFaithfulι
  have hYB : (RingStage.inclusion.{u} l Ω Y (.finite E ⟨n + 1, Nat.succ_pos n⟩)).FullyFaithful :=
    PYB.fullyFaithfulι
  have hYA : (RingStage.inclusion.{u} l Ω Y (.integral E)).FullyFaithful := PYA.fullyFaithfulι
  let bx := (regularQuotientReverseAdjunction l E n X).restrictFullyFaithful
    hXB hXA (L := LX) (R := SX.functor) (Iso.refl _)
    SX.realization.symm
  let bY := (regularQuotientReverseAdjunction l E n Y).restrictFullyFaithful
    hYB hYA (L := LY) (R := SY.functor) (Iso.refl _)
    SY.realization.symm
  let q := d.q (s := .integral E) (t := .finite E ⟨n + 1, Nat.succ_pos n⟩) a ha
  have := isIso_mateEquiv_symm_regularQuotientReverseAdjunction l E n c
  let Θ : PurCompactSupport.image (PurCompactSupport.completed l E.carrier) c ⋙
      pbcDerivedExtend.{u} (a.map Y) ⟶ pbcDerivedExtend.{u} (a.map X) ⋙
        PurCompactSupport.image (PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)) c :=
    PurCompactSupport.comparison a c
  have hΘ : IsIso Θ := isIso_comparison_reduction l c E n
  have hq (K : C.{u} l Ω X (.integral E)) :
      (RingStage.inclusion.{u} l Ω Y (.finite E ⟨n + 1, Nat.succ_pos n⟩)).map (q.inv.app K) =
        (left (.finite E ⟨n + 1, Nat.succ_pos n⟩)).hom.app (SX.functor.obj K) ≫
          (PurCompactSupport.image (PurCompactSupport.finite l E.carrier (n + 1)
            (Nat.succ_pos n)) c).map (SX.realization.hom.app K) ≫
          (inv Θ).app ((RingStage.inclusion.{u} l Ω X (.integral E)).obj K) ≫
          (pbcDerivedExtend.{u} (a.map Y)).map
            ((left (.integral E)).inv.app K) ≫
          SY.realization.inv.app ((operation (.integral E)).F.obj K) := by
    have hn : (RingStage.inclusion.{u} l Ω Y (.finite E ⟨n + 1, Nat.succ_pos n⟩)).map
          (q.hom.app K) ≫
        (left (.finite E ⟨n + 1, Nat.succ_pos n⟩)).hom.app (SX.functor.obj K) ≫
          (PurCompactSupport.image (PurCompactSupport.finite l E.carrier (n + 1)
            (Nat.succ_pos n)) c).map (SX.realization.hom.app K) =
        SY.realization.hom.app ((operation (.integral E)).F.obj K) ≫
          (pbcDerivedExtend.{u} (a.map Y)).map ((left (.integral E)).hom.app K) ≫
          Θ.app ((RingStage.inclusion.{u} l Ω X (.integral E)).obj K) :=
      d.q_normalized (s := .integral E) (t := .finite E ⟨n + 1, Nat.succ_pos n⟩) a ha K
    rw [← cancel_epi ((RingStage.inclusion.{u} l Ω Y (.finite E ⟨n + 1, Nat.succ_pos n⟩)).map
      (q.hom.app K)), ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      reassoc_of% hn]
    simp [Θ, ← Functor.map_comp_assoc]
    rfl
  have : IsIso ((mateEquiv bx bY).symm q.inv) := by
    have hm : IsIso ((mateEquiv (regularQuotientReverseAdjunction l E n X)
        (regularQuotientReverseAdjunction l E n Y)).symm (TwoSquare.mk _ _ _ _ (inv Θ))) :=
      isIso_mateEquiv_symm_regularQuotientReverseAdjunction l E n c
    refine isIso_mateEquiv_symm_restrictFullyFaithful (hiC := hXB) (hiD := hXA) (hiC' := hYB)
      (hiD' := hYA) (adja := regularQuotientReverseAdjunction l E n X)
      (adja' := regularQuotientReverseAdjunction l E n Y) (comm1 := Iso.refl _)
      (comm2 := SX.realization.symm) (comm1' := Iso.refl _) (comm2' := SY.realization.symm)
      (eG := left (.finite E ⟨n + 1, Nat.succ_pos n⟩)) (eH := left (.integral E))
      (β := q.inv) (βa := TwoSquare.mk _ _ _ _ (inv Θ)) (L := LX) (R := SX.functor)
      (L' := LY) (R' := SY.functor) (G := (operation (.finite E ⟨n + 1, Nat.succ_pos n⟩)).F)
      (H := (operation (.integral E)).F)
      (Ga := PurCompactSupport.image (PurCompactSupport.finite l E.carrier (n + 1)
        (Nat.succ_pos n)) c)
      (Ha := PurCompactSupport.image (PurCompactSupport.completed l E.carrier) c) ?_
    exact hq
  exact isIso_mateEquiv_symm_of_isIso ax ay bx bY _

end WeilConjectures.ExceptionalIntegralScalar
