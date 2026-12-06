/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.KFlatRingedToposPullback
import all WeilConjectures.AlgebraicGeometry.KFlatRingedToposPullback
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Finite free sheaves of modules are flat

Zero module sheaves and finite products of copies of the unit module sheaf are flat on the
site.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C]
  {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})

set_option backward.isDefEq.respectTransparency false in
/-- A zero module sheaf is flat. -/
theorem isFlatOnSite_of_isZero
    {M : SheafOfModules.{w} ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).obj R)}
    (hM : IsZero M) : IsFlatOnSite (J := J) (R := R) M := by
  let := isMonoidal_W_independentCoefficients R
  let := monoidalCategory R
  let := preservesZeroMorphisms_curriedTensor_obj_independentCoefficients R
  have hz (X : SheafOfModules.{w}
      ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).obj R)) :
      IsZero ((tensorRight M).obj X) := by
    rw [IsZero.iff_id_eq_zero]
    change 𝟙 (X ⊗ M) = 0
    rw [← MonoidalCategory.whiskerLeft_id, hM.eq_of_src (𝟙 M) 0]
    exact ((curriedTensor _).obj X).map_zero M M
  have h : exactFunctor _ _ (tensorRight M) :=
    (exactFunctor_iff _).2
      ⟨⟨fun _ _ _ ↦ Functor.preservesLimitsOfShape_of_isZero _ (Functor.isZero _ hz) _⟩,
        ⟨fun _ _ _ ↦ Functor.preservesColimitsOfShape_of_isZero _ (Functor.isZero _ hz) _⟩⟩
  exact (exactFunctor _ _).prop_of_iso (siteSheafTensorRightIso R M).symm h

set_option backward.isDefEq.respectTransparency false in
/-- The unit module sheaf is flat. -/
theorem isFlatOnSite_unit :
    IsFlatOnSite (J := J) (R := R)
      (unit ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).obj R)) := by
  let := isMonoidal_W_independentCoefficients R
  let := monoidalCategory R
  let A := SheafOfModules.{w} ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).obj R)
  let U : A := unit _
  have hlim : PreservesFiniteLimits (tensorRight U) :=
    preservesFiniteLimits_of_natIso (rightUnitorNatIso A).symm
  have hcol : PreservesFiniteColimits (tensorRight U) :=
    preservesFiniteColimits_of_natIso (rightUnitorNatIso A).symm
  exact ⟨preservesFiniteLimits_of_natIso (siteSheafTensorRightIso R U).symm,
    preservesFiniteColimits_of_natIso (siteSheafTensorRightIso R U).symm⟩

/-- A finite product of copies of the unit module sheaf is flat. -/
theorem isFlatOnSite_pi_unit (r : ℕ) :
    IsFlatOnSite (J := J) (R := R) (∏ᶜ fun _ : Fin r ↦
      unit ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).obj R)) := by
  let U := unit ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).obj R)
  induction r with
  | zero =>
    exact isFlatOnSite_of_isZero R
      ((IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun i ↦ i.elim0))
  | succ r ih =>
    let f : Fin (r + 1) → _ := fun _ ↦ U
    let e : (∏ᶜ f) ≅ U ⨯ ∏ᶜ (fun _ : Fin r ↦ U) :=
      (limit.isLimit (Discrete.functor f)).conePointUniqueUpToIso
        (extendFanIsLimit f (limit.isLimit _) (prodIsProd _ _))
    exact flatOnSite_of_iso R (e ≪≫ (biprod.isoProd _ _).symm).symm
      (flatOnSite_biprod R _ _ (isFlatOnSite_unit R) ih)

/-- Flatness of module sheaves is invariant under isomorphism. -/
theorem isFlatOnSite_of_iso
    {M N : SheafOfModules.{w} ((sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).obj R)}
    (e : M ≅ N) (hM : IsFlatOnSite (J := J) (R := R) M) : IsFlatOnSite (J := J) (R := R) N :=
  flatOnSite_of_iso R e hM

end SheafOfModules
