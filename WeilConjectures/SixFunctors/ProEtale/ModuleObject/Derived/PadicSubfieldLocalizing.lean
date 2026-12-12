/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushIntegralAcyclic
import WeilConjectures.CategoryTheory.SmoothPurity.ComplexColimitHomotopyColimit

/-!
# `E` lies in the localizing closure of `Dᵇc(-, 𝒪_E)`

For a scheme `Y`, the `𝒪_{E,Y}`-module `E_Y` is the sequential colimit of the multiplications by
`ℓ` on `𝒪_{E,Y}`. In the derived category such a sequential colimit is a homotopy colimit, i.e. the
cone of `1 - shift` on `∐ₙ 𝒪_{E,Y}` (`DerivedCategory.prop_singleFunctor_of_isColimit`), so `E_Y`
lies in `Loc(Dᵇc(Y, 𝒪_E))` (`localizingBoundedConstructible_padicSubfieldCoefficient`).
-/

@[expose] public section

universe u u' v w

open CategoryTheory Limits MonoidalCategory MonObj

open scoped CategoryTheory.Obj

namespace DerivedCategory

/-- Let `A` be an abelian category with countable coproducts and exact sequential colimits. If a
localizing property `P` of `D(A)` contains every term of a sequence `G₀ ⟶ G₁ ⟶ ⋯` in `A`, placed in
degree `0`, then it contains its colimit, placed in degree `0`: the latter is the cone of
`1 - shift` on `∐ₙ Gₙ` (Stacks Project, Tag 0949). -/
theorem prop_singleFunctor_of_isColimit {A : Type u'} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] [HasCountableCoproducts A]
    [HasFilteredColimitsOfSize.{0, 0} A] [AB5OfSize.{0, 0} A]
    (P : ObjectProperty (DerivedCategory A)) [P.IsLocalizing]
    {G : ℕ ⥤ A} {c : Cocone G} (hc : IsColimit c)
    (hG : ∀ n, P ((singleFunctor A 0).obj (G.obj n))) :
    P ((singleFunctor A 0).obj c.pt) := by
  let S := G ⋙ CochainComplex.singleFunctor A 0
  let b : Cofan (fun n : ℕ ↦ S.obj n) :=
    HomologicalComplex.coconeOfHasColimitEval (Discrete.functor (fun n : ℕ ↦ S.obj n))
  have hb : IsColimit b := HomologicalComplex.isColimitCoconeOfHasColimitEval _
  let s : b.pt ⟶ b.pt := hb.desc (Cofan.mk b.pt
    (fun n : ℕ ↦ S.map (homOfLE (Nat.le_succ n)) ≫ b.inj (n + 1)))
  let L := (CochainComplex.singleFunctor A 0).mapCocone c
  obtain ⟨-, -, -, -, ⟨hQB⟩, e, -, -, hT, -⟩ :=
    complex_colimit_homotopyColimit S b hb L
      (isColimitOfPreserves (CochainComplex.singleFunctor A 0) hc) (𝟙 b.pt - s)
      (fun n ↦ by
        rw [Preadditive.comp_sub, Category.comp_id]
        exact congrArg (b.inj n - ·) (hb.fac _ ⟨n⟩))
      (hb.desc (Cofan.mk L.pt L.ι.app)) (fun n ↦ hb.fac _ ⟨n⟩)
  have hB : P (Q.obj b.pt) := P.prop_of_isColimit
    (hQB.whiskerEquivalence (Discrete.equivalence Equiv.ulift.{w, 0})) (fun j ↦ hG j.as.down)
  exact P.ext_of_isTriangulatedClosed₃ _ hT hB hB

end DerivedCategory

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ) (Y : Scheme.{u})

/-- The leg `p_Y^*(ℓ⁻ᵏ φ) : 𝒪_{E,Y} ⟶ E_Y` as a map of `𝒪_{E,Y}`-modules; it is linear by
`Mod.linear_of_isColimit` and the commutativity of `E_Y`. -/
private noncomputable def coeffLeg (k : ℕ) :
    Mod.regular (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y) ⟶
      QuotientChange.B₀ (padicIntegersRingObjToContinuousMapRingObj ℓ E) Y :=
  Mod.Hom.mk' (padicIntegersToPadicSubfieldInvPow ℓ E Y k) (by
    have hlin := Mod.linear_of_isColimit _
      (isColimitPadicIntegersToPadicSubfieldSmulSequenceCocone ℓ E Y)
      (congrArg (upperStarFromPoint Y).map
        (Profinite.padicIntegersRingObjToContinuousMapRingObjInvPow_zero ℓ E)) k
    change μ ≫ padicIntegersToPadicSubfieldInvPow ℓ E Y k =
      _ ◁ padicIntegersToPadicSubfieldInvPow ℓ E Y k ≫ padicIntegersToPadicSubfield Y ℓ E ▷ _ ≫ μ
    rw [← IsCommMonObj.mul_comm (condensedRingObj (Profinite.continuousMapRingObj E.1) Y),
      BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc, hlin, ← Category.assoc,
      IsCommMonObj.mul_comm])

private lemma nsmul_coeffLeg_succ (k : ℕ) :
    ℓ • coeffLeg ℓ E Y (k + 1) = coeffLeg ℓ E Y k :=
  (Mod.forget _).map_injective (by
    rw [Functor.map_nsmul]
    exact nsmul_padicIntegersToPadicSubfieldInvPow_succ ℓ E Y k)

/-- `E_Y = colim(𝒪_{E,Y} --ℓ--> 𝒪_{E,Y} --ℓ--> ⋯)` as `𝒪_{E,Y}`-modules: the colimit
`isColimitPadicIntegersToPadicSubfieldSmulSequenceCocone` of abelian sheaves, reflected by the
forgetful functor. -/
private noncomputable def isColimitCoeffLegCocone :
    IsColimit (Mod.smulSequenceCocone ℓ (coeffLeg ℓ E Y) (nsmul_coeffLeg_succ ℓ E Y)) := by
  let F := Mod.forget (D := Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
    (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y)
  refine isColimitOfReflects F ((IsColimit.precomposeHomEquiv
    (Mod.smulSequenceCompIso F (Mod.regular _) ℓ) _).symm
      (isColimitPadicIntegersToPadicSubfieldSmulSequenceCocone ℓ E Y) |>.ofIsoColimit ?_)
  exact Cocone.ext (Iso.refl _) fun k ↦ by
    simp [Mod.smulSequenceCompIso, F, coeffLeg]

/-- The coefficient `E_Y`, viewed as an `𝒪_{E,Y}`-module in degree `0`, lies in the localizing
closure `Loc(Dᵇc(Y, 𝒪_E))`: it is the telescope `colim(𝒪_{E,Y} --ℓ--> 𝒪_{E,Y} --ℓ--> ⋯)` of copies
of the bounded constructible unit. -/
theorem localizingBoundedConstructible_padicSubfieldCoefficient :
    localizingBoundedConstructible (Profinite.padicIntegersRingObj ℓ E.1) Y
      (QuotientChange.B (padicIntegersRingObjToContinuousMapRingObj ℓ E) Y) := by
  have := AB5OfSize_of_univLE.{0, 0} (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
    (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y))
  exact DerivedCategory.prop_singleFunctor_of_isColimit _ (isColimitCoeffLegCocone ℓ E Y)
    fun _ ↦ le_localizingBoundedConstructible _ Y _ ((boundedConstructible _).prop_of_iso
      (DerivedCategory.singleFunctorObjUnitIso _).symm (boundedConstructible_tensorUnit _ Y))

end AlgebraicGeometry.ProEtale.CondensedRing
