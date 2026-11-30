/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Finite.Coefficient.FiniteCoefficientSections
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.Comparison
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Étale origin of underlying sheaves of `Λ`-modules

For a ring automorphism `σ` of the constant sheaf of rings `Λ` on the pro-étale site, twisting a
sheaf of `Λ`-modules by `σ` (`finiteSectionTwist`) preserves bounded below étale origin
(`plusEtaleOrigin_finiteSectionTwist`). Consequently, for any identification `e` of the constant
ring with the finite coefficient ring, the underlying sheaf of `Λ`-modules of a complex with an
étale origin witness has bounded below étale origin (`plusEtaleOrigin_finiteSectionFunctor`).

## Main definitions

* `AlgebraicGeometry.Scheme.finiteSectionTwist`

## Main statements

* `AlgebraicGeometry.Scheme.plusEtaleOrigin_finiteSectionTwist`
* `AlgebraicGeometry.Scheme.plusEtaleOrigin_finiteSectionFunctor`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {T : Scheme.{u}} (Λ : Type (u + 1)) [CommRing Λ]

/-- Twisting a sheaf of `Λ`-modules by a ring automorphism `σ` of the constant sheaf of rings:
the same sections, with `Λ` acting through `σ`. -/
def finiteSectionTwist (σ : etaleOriginRing T Λ ≅ etaleOriginRing T Λ) :
    Sheaf (ProEt.topology T) (ModuleCat.{u + 1} Λ) ⥤
      Sheaf (ProEt.topology T) (ModuleCat.{u + 1} Λ) :=
  etaleOriginRealization T Λ ⋙ finiteSectionFunctor Λ σ

/-- Twisting is additive. -/
instance (σ : etaleOriginRing T Λ ≅ etaleOriginRing T Λ) :
    (finiteSectionTwist Λ σ).Additive := by
  unfold finiteSectionTwist
  infer_instance

/-- Twisting is left exact. -/
instance (σ : etaleOriginRing T Λ ≅ etaleOriginRing T Λ) :
    PreservesFiniteLimits (finiteSectionTwist Λ σ) := by
  unfold finiteSectionTwist
  infer_instance

/-- Twisting is right exact. -/
instance (σ : etaleOriginRing T Λ ≅ etaleOriginRing T Λ) :
    PreservesFiniteColimits (finiteSectionTwist Λ σ) := by
  unfold finiteSectionTwist
  infer_instance

/-- Twisting by a ring automorphism of the constant sheaf of rings preserves bounded below étale
origin. -/
theorem plusEtaleOrigin_finiteSectionTwist [Finite Λ]
    (σ : etaleOriginRing T Λ ≅ etaleOriginRing T Λ)
    (N : DerivedCategory (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} Λ)))
    (hN : ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T N) :
    ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T
      ((finiteSectionTwist Λ σ).mapDerivedCategory.obj N) := by
  sorry

variable {R : Sheaf (ProEt.topology T) CommRingCat.{u + 1}}

/-- Restricting the scalars along an identification `a` of the constant ring with `R` turns the
underlying sheaf of `Λ`-modules for `e` into the twist by `e ≪≫ a.symm`, by the identity on
sections. -/
def finiteSectionFunctorRestrictIso (e a : etaleOriginRing T Λ ≅ R) :
    finiteSectionFunctor Λ e ≅
      proEtaleRingRestrictScalars a.hom ⋙ finiteSectionFunctor Λ (e ≪≫ a.symm) :=
  NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ (NatIso.ofComponents (fun U ↦ by
    let A := ((finiteSectionFunctor Λ e).obj M).obj.obj U
    let B := ((finiteSectionFunctor Λ (e ≪≫ a.symm)).obj
      ((proEtaleRingRestrictScalars a.hom).obj M)).obj.obj U
    refine (Iso.mk (ModuleCat.ofHom (X := A) (Y := B)
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := ?_ })
      (ModuleCat.ofHom (X := B) (Y := A)
      { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := ?_ }) rfl rfl : A ≅ B)
    all_goals
      intro l x
      have h : a.hom.hom.app U ((finiteSectionScalars Λ (e ≪≫ a.symm)).app U l) =
          (finiteSectionScalars Λ e).app U l := by
        change a.hom.hom.app U (a.inv.hom.app U (e.hom.hom.app U _)) = e.hom.hom.app U _
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
          ← ObjectProperty.FullSubcategory.comp_hom, a.inv_hom_id]
        rfl
    · exact congrArg (fun r : ((sheafCompose (ProEt.topology T)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.obj U ↦
          r • (show M.val.obj U from x)) h.symm
    · exact congrArg (fun r : ((sheafCompose (ProEt.topology T)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R).obj.obj U ↦
          r • (show M.val.obj U from x)) h)
    (fun _ ↦ rfl))) (fun _ ↦ rfl)

/-- The underlying sheaf of `Λ`-modules of a complex with an étale origin witness has bounded
below étale origin, for any identification of the constant ring with the finite coefficient
ring. -/
theorem plusEtaleOrigin_finiteSectionFunctor [Finite Λ]
    (e : etaleOriginRing T Λ ≅ finiteOriginFunctionRing T Λ)
    (K : DerivedCategory (proEtaleRingModules T (finiteOriginFunctionRing T Λ)))
    (W : FiniteEtaleOriginWitness T Λ K) :
    ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T
      ((finiteSectionFunctor Λ e).mapDerivedCategory.obj K) := by
  let a := finiteOriginConstantIso T Λ
  have : PreservesFiniteLimits (proEtaleRingRestrictScalars a.hom) :=
    (proEtaleRingRestrictScalars_properties a.hom).1
  have : PreservesFiniteColimits (proEtaleRingRestrictScalars a.hom) :=
    (proEtaleRingRestrictScalars_properties a.hom).2.1
  have hN := plusEtaleOrigin_finiteSectionTwist Λ (e ≪≫ a.symm) _
    (ProEtale.DerivedCategory.plusEtaleOrigin_mapDerivedCategory_obj W.complex.2)
  refine ObjectProperty.prop_of_iso _ ?_ hN
  exact (Functor.mapDerivedCategoryCompIso _ _).symm.app _ ≪≫
    (finiteSectionFunctor Λ (e ≪≫ a.symm)).mapDerivedCategory.mapIso
      ((Functor.mapDerivedCategoryCompIso _ _).app _ ≪≫ W.iso) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).app _ ≪≫
    (Functor.mapDerivedCategoryNatIso (finiteSectionFunctorRestrictIso Λ e a)).symm.app K

end AlgebraicGeometry.Scheme
