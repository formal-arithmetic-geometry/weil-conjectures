/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.PoincareDuality.Biduality.Integral
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalShift
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleTriangulated

/-!
# The six functors on bounded constructible `𝒪_E`-complexes commute with the shifts

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ`. This file provides, for the coefficient ring
`𝒪̲_E` (`Profinite.padicIntegersRingObj ℓ E`), the shift structures and triangulated instances
which `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerShriekShift`,
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperShriekShift`,
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleTriangulated` and
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalShift`
provide for `ℚ̲̄_ℓ`:

* `Rf_*` along a proper morphism, `Rf_!^c`, `Rf_!` and `Rf^!` commute with the shifts, as does
  the adjunction `Rf_! ⊣ Rf^!`;
* `Lf^*`, `Rf_!`, `Rf^!`, `K ⊗ᴸ -` and `- ⊗ᴸ K` are triangulated;
* `g ⊗ -`, the left unitor and the Koszul braiding commute with the shifts.

The constructions are the generic ones of those files.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

/-! ### The lower and upper shrieks -/

section Shriek

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The derived pushforward along a proper morphism on bounded constructible `𝒪_E`-complexes
commutes with the shifts. -/
noncomputable instance (f : X ⟶ Y) [IsProper f.left] :
    (boundedConstructibleLowerStarOfIsProper ℓ E f).CommShift ℤ := by
  delta boundedConstructibleLowerStarOfIsProper
  infer_instance

instance (f : X ⟶ Y) [IsProper f.left] :
    NatTrans.CommShift (boundedConstructibleLowerStarOfIsProperCompatibility ℓ E f).hom ℤ := by
  unfold boundedConstructibleLowerStarOfIsProperCompatibility
    boundedConstructibleLowerStarOfIsProper
  infer_instance

variable {f : X ⟶ Y}

/-- The lower shriek of a compactification on bounded constructible `𝒪_E`-complexes commutes with
the shifts. -/
noncomputable instance (c : Compactification f.left) :
    (boundedConstructibleLowerShriekOfCompactification ℓ E c).CommShift ℤ := by
  delta boundedConstructibleLowerShriekOfCompactification
  infer_instance

instance (c : Compactification f.left) :
    NatTrans.CommShift
      (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ E c).hom ℤ := by
  unfold boundedConstructibleLowerShriekOfCompactificationCompatibility
    boundedConstructibleLowerShriekOfCompactification
  infer_instance

variable (f)

/-- The derived lower shriek on bounded constructible `𝒪_E`-complexes commutes with the shifts. -/
noncomputable instance : (boundedConstructibleLowerShriek ℓ E f).CommShift ℤ := by
  delta boundedConstructibleLowerShriek
  infer_instance

instance : NatTrans.CommShift (boundedConstructibleLowerShriekCompatibility ℓ E f).hom ℤ := by
  unfold boundedConstructibleLowerShriekCompatibility boundedConstructibleLowerShriek
  infer_instance

/-- The exceptional inverse image on bounded constructible `𝒪_E`-complexes commutes with the
shifts: the `CommShift` structure of the right adjoint of `Rf_!`. -/
noncomputable instance : (boundedConstructibleUpperShriek ℓ E f).CommShift ℤ :=
  (boundedConstructibleUpperShriekAdjunction ℓ E f).rightAdjointCommShift ℤ

/-- The adjunction `Rf_! ⊣ Rf^!` on bounded constructible `𝒪_E`-complexes commutes with the
shifts. -/
instance : (boundedConstructibleUpperShriekAdjunction ℓ E f).CommShift ℤ :=
  (boundedConstructibleUpperShriekAdjunction ℓ E f).commShift_of_leftAdjoint ℤ

instance isTriangulated_boundedConstructibleUpperStar :
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).IsTriangulated := by
  delta boundedConstructibleUpperStar
  infer_instance

instance isTriangulated_boundedConstructibleLowerShriek :
    (boundedConstructibleLowerShriek ℓ E f).IsTriangulated := by
  delta boundedConstructibleLowerShriek boundedConstructibleLowerShriekOfCompactification
    boundedConstructibleLowerStarOfIsProper boundedConstructibleOpenImmersionLowerShriek
  infer_instance

instance isTriangulated_boundedConstructibleUpperShriek :
    (boundedConstructibleUpperShriek ℓ E f).IsTriangulated :=
  (boundedConstructibleUpperShriekAdjunction ℓ E f).isTriangulated_rightAdjoint

end Shriek

/-! ### The monoidal structure -/

section Monoidal

variable {ℓ E} {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

instance isTriangulated_boundedConstructible_tensorRight
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    ((curriedTensor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)).flip.obj
      K).IsTriangulated := by
  have := Functor.CommShift.ofIso_compatibility (ObjectProperty.tensorRightIsoLift _ K) ℤ
  exact Functor.isTriangulated_of_iso (ObjectProperty.tensorRightIsoLift _ K)

instance isTriangulated_boundedConstructible_tensorLeft
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    ((curriedTensor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj K).IsTriangulated := by
  have := Functor.CommShift.ofIso_compatibility (ObjectProperty.tensorLeftIsoLift _ K) ℤ
  exact Functor.isTriangulated_of_iso (ObjectProperty.tensorLeftIsoLift _ K)

instance commShift_boundedConstructible_curriedTensor_map
    {K K' : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧} (g : K ⟶ K') :
    NatTrans.CommShift
      ((curriedTensor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)).map g) ℤ := by
  let := commShiftTensorLeftFamily (Profinite.padicIntegersRingObj ℓ E) X.left
  let := commShiftTensorRightFamily (Profinite.padicIntegersRingObj ℓ E) X.left
  have := commShift_curriedTensor_map (Profinite.padicIntegersRingObj ℓ E) g.hom
  exact ObjectProperty.commShift_curriedTensor_map _ g

instance commShift_boundedConstructible_leftUnitorNatTrans :
    NatTrans.CommShift
      (leftUnitorNatTrans (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)) ℤ := by
  let := commShiftTensorLeftFamily (Profinite.padicIntegersRingObj ℓ E) X.left
  have : NatTrans.CommShift (leftUnitorNatTrans (DerivedCategory (Mod
      (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1}) (condensedRingObj
          (Profinite.padicIntegersRingObj ℓ E) X.left)))) ℤ :=
    ⟨fun n ↦ by
      ext K
      simpa using DerivedCategory.leftUnitor_commShift_app _ K n⟩
  exact ObjectProperty.commShift_leftUnitorNatTrans _

section Braiding

attribute [local instance] boundedConstructibleBraiding DerivedCategory.braidedCategory'

omit [Fact (ringChar k).Prime] in
/-- The Koszul braiding of `Dᵇc(X)⟦𝒪̲_E⟧` commutes with the shifts. -/
lemma boundedConstructible_braiding_hom_commShiftIso_hom_app (a : ℤ)
    (K M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (β_ K ((shiftFunctor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) a).obj M)).hom ≫
        (((curriedTensor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)).flip.obj
          K).commShiftIso a).hom.app M =
      (((curriedTensor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj
          K).commShiftIso a).hom.app M ≫
        (shiftFunctor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) a).map (β_ K M).hom :=
  ObjectProperty.braiding_hom_commShiftIso_hom_app_of_ι _ a
    (fun K M ↦ DerivedCategory.braiding_hom_commShiftIso_hom_app K M a) K M

omit [Fact (ringChar k).Prime] in
/-- The Koszul braiding of `Dᵇc(X)⟦𝒪̲_E⟧` is symmetric. -/
lemma boundedConstructible_braiding_hom_braiding_hom
    (K M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (β_ K M).hom ≫ (β_ M K).hom = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  exact DerivedCategory.braiding_hom_braiding_hom _
    (fun A B ↦ SymmetricCategory.symmetry A B) K.obj M.obj

/-- The braiding `K ⊗ M ⟶ M ⊗ K` of `Dᵇc(X)⟦𝒪̲_E⟧`, natural in its second variable `M`. -/
@[simps]
noncomputable def boundedConstructibleBraidingNatTrans₂
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (curriedTensor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj K ⟶
      (curriedTensor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)).flip.obj K where
  app M := (β_ K M).hom
  naturality _ _ f := BraidedCategory.braiding_naturality_right K f

/-- The braiding `M ⊗ K ⟶ K ⊗ M` of `Dᵇc(X)⟦𝒪̲_E⟧`, natural in its first variable `M`. -/
@[simps]
noncomputable def boundedConstructibleBraidingNatTrans₁
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (curriedTensor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)).flip.obj K ⟶
      (curriedTensor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)).obj K where
  app M := (β_ M K).hom
  naturality _ _ f := BraidedCategory.braiding_naturality_left f K

instance commShift_boundedConstructibleBraidingNatTrans₂
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    NatTrans.CommShift (boundedConstructibleBraidingNatTrans₂ K) ℤ :=
  ⟨fun a ↦ by
    refine NatTrans.ext (funext fun M ↦ ?_)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      boundedConstructibleBraidingNatTrans₂_app]
    exact (boundedConstructible_braiding_hom_commShiftIso_hom_app a K M).symm⟩

instance commShift_boundedConstructibleBraidingNatTrans₁
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    NatTrans.CommShift (boundedConstructibleBraidingNatTrans₁ K) ℤ := by
  have : IsIso (boundedConstructibleBraidingNatTrans₂ K) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro M
    rw [boundedConstructibleBraidingNatTrans₂_app]
    infer_instance
  have h : boundedConstructibleBraidingNatTrans₁ K =
      inv (boundedConstructibleBraidingNatTrans₂ K) := by
    rw [← cancel_epi (boundedConstructibleBraidingNatTrans₂ K), IsIso.hom_inv_id]
    exact NatTrans.ext (funext fun M ↦ boundedConstructible_braiding_hom_braiding_hom K M)
  rw [h]
  exact NatTrans.CommShift.of_isIso _ ℤ

end Braiding

end Monoidal

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
