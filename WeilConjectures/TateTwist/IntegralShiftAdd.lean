/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlatTensor
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalShift
public import WeilConjectures.TateTwist.IntegralAdd

/-!
# Additivity of the shifted integral Tate twists

Let `𝒪_{E,X}(d)` be the integral Tate twist of nonnegative weight `d`, placed in degree zero as a
bounded constructible complex (`ProEtale.integralTateTwistBoundedConstructible`). This file
constructs the identifications

* `𝒪_{E,X}(d) ⊗ᴸ 𝒪_{E,X}(e) ≅ 𝒪_{E,X}(d + e)`
  (`ProEtale.integralTateTwistBoundedConstructibleAddIso`): the twists are flat, so the derived
  tensor product of the twists placed in degree zero is their tensor product placed in degree zero
  (`DerivedCategory.singleFunctorObjTensorIsoOfFlat`), followed by the additivity of the
  underlying sheaves (`ProEtale.integralTateTwistNatAddIso`);
* `𝒪_{E,X}(e)[2e] ⊗ᴸ 𝒪_{E,X}(d)[2d] ≅ 𝒪_{E,X}(d + e)[2(d + e)]`
  (`ProEtale.integralTateTwistShiftAddIso`): the shifts are moved out of the tensor product, and
  the twists are added. All shifts are even, so no sign is involved.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open Scheme CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] {k : Type u} [Field k]
  [NeZero (ℓ : k)] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

/-- The additivity `𝒪_{E,X}(d) ⊗ᴸ 𝒪_{E,X}(e) ≅ 𝒪_{E,X}(d + e)` of the integral Tate twists of
nonnegative weight placed in degree zero: the derived tensor product of flat objects placed in
degree zero is their tensor product placed in degree zero, and
`ProEtale.integralTateTwistNatAddIso` adds the twists. -/
noncomputable def integralTateTwistBoundedConstructibleAddIso (d e : ℕ) :
    integralTateTwistBoundedConstructible ℓ E X.hom d ⊗
        integralTateTwistBoundedConstructible ℓ E X.hom e ≅
      integralTateTwistBoundedConstructible ℓ E X.hom (d + e) :=
  (ObjectProperty.fullyFaithfulι _).preimageIso
    (DerivedCategory.singleFunctorObjTensorIsoOfFlat _ _
        (isLocallyFree_integralTateTwistNat ℓ E X.hom e).flat ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (integralTateTwistNatAddIso X.left ℓ E d e))

/-- The additivity `𝒪_{E,X}(e)[2e] ⊗ᴸ 𝒪_{E,X}(d)[2d] ≅ 𝒪_{E,X}(d + e)[2(d + e)]` of the shifted
integral Tate twists: the shift of the second factor is moved out of the tensor product, then the
one of the first factor, the two shifts are added and the twists are added
(`integralTateTwistBoundedConstructibleAddIso`). All shifts are even, so no sign is involved. -/
noncomputable def integralTateTwistShiftAddIso (d e : ℕ) :
    (shiftFunctor _ (2 * e : ℤ)).obj (integralTateTwistBoundedConstructible ℓ E X.hom e) ⊗
        (shiftFunctor _ (2 * d : ℤ)).obj (integralTateTwistBoundedConstructible ℓ E X.hom d) ≅
      (shiftFunctor _ (2 * (d + e : ℕ) : ℤ)).obj
        (integralTateTwistBoundedConstructible ℓ E X.hom (d + e)) :=
  (((curriedTensor _).obj ((shiftFunctor _ (2 * e : ℤ)).obj
      (integralTateTwistBoundedConstructible ℓ E X.hom e))).commShiftIso (2 * d : ℤ)).app _ ≪≫
    (shiftFunctor _ (2 * d : ℤ)).mapIso
      ((((curriedTensor _).flip.obj
        (integralTateTwistBoundedConstructible ℓ E X.hom d)).commShiftIso
        (2 * e : ℤ)).app _) ≪≫
    ((shiftFunctorAdd' _ (2 * e : ℤ) (2 * d) (2 * (d + e : ℕ)) (by push_cast; ring)).app _).symm ≪≫
    (shiftFunctor _ (2 * (d + e : ℕ) : ℤ)).mapIso
      (integralTateTwistBoundedConstructibleAddIso ℓ E X e d ≪≫
        eqToIso (by rw [Nat.add_comm]))

end AlgebraicGeometry.ProEtale
