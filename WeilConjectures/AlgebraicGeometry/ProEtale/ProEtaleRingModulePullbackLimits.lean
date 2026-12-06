/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProEtaleImmersionLimitPreservation
public import WeilConjectures.AlgebraicGeometry.ProEtaleOperations
import all WeilConjectures.AlgebraicGeometry.Adic.AdicPullbackPresentationTransport

/-!
# Limits under pro-étale inverse image along a weakly étale map followed by an immersion

Inverse image of abelian sheaves along a weakly étale morphism is restriction to a slice and
along an immersion it preserves limits (Stacks, Tag 09AA). Hence inverse image along their
composite preserves limits, and so does the inverse image of module sheaves with exactly
identified inverse-image coefficients.

## References

* Stacks Project, Tag 09AA
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

/-- Inverse image of abelian sheaves along a composite is the composite of inverse images. -/
noncomputable def proEtaleSheafInverseImageAbCompIso {X Y Z : Scheme.{u}}
    (f : Z ⟶ Y) (g : Y ⟶ X) :
    proEtaleSheafInverseImage (f ≫ g) AddCommGrpCat.{u + 1} ≅
      proEtaleSheafInverseImage g AddCommGrpCat.{u + 1} ⋙
        proEtaleSheafInverseImage f AddCommGrpCat.{u + 1} :=
  (proEtaleSheafAdjunction (f ≫ g) AddCommGrpCat.{u + 1}).leftAdjointUniq
    (((proEtaleSheafAdjunction g AddCommGrpCat.{u + 1}).comp
      (proEtaleSheafAdjunction f AddCommGrpCat.{u + 1})).ofNatIsoRight
        (Functor.sheafPushforwardContinuousComp'
          (MorphismProperty.Over.pullbackComp (P := @WeaklyEtale) (Q := ⊤) f g).symm
          AddCommGrpCat.{u + 1} (ProEt.topology X) (ProEt.topology Y) (ProEt.topology Z)))

/-- Inverse image of abelian sheaves along a weakly étale morphism is restriction to the slice,
so it preserves all limits. -/
theorem proEtaleSheafInverseImageAb_preservesLimits_of_weaklyEtale {X Y : Scheme.{u}}
    (f : Y ⟶ X) [WeaklyEtale f] :
    PreservesLimitsOfSize.{u + 1, u + 1} (proEtaleSheafInverseImage f AddCommGrpCat.{u + 1}) :=
  preservesLimits_of_natIso
    ((proEtaleSheafAdjunction f AddCommGrpCat.{u + 1}).leftAdjointUniq
      ((MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ f
        (inferInstance : WeaklyEtale f) _root_.trivial).sheafPushforwardContinuous
          (E := AddCommGrpCat.{u + 1}) (ProEt.topology Y) (ProEt.topology X))).symm

/-- Inverse image of abelian sheaves along a weakly étale morphism followed by an immersion
preserves all limits. -/
theorem proEtaleSheafInverseImageAb_preservesLimits_of_weaklyEtale_comp_immersion
    {X Y Z : Scheme.{u}} (h : Z ⟶ Y) [WeaklyEtale h] (i : Y ⟶ X) [IsImmersion i] :
    PreservesLimitsOfSize.{u + 1, u + 1}
      (proEtaleSheafInverseImage (h ≫ i) AddCommGrpCat.{u + 1}) := by
  have := (proEtale_immersion_inverseImage_preservesLimits i).2.1
  have := proEtaleSheafInverseImageAb_preservesLimits_of_weaklyEtale h
  exact preservesLimits_of_natIso (proEtaleSheafInverseImageAbCompIso h i).symm

/-- The inverse image of module sheaves preserves the limits of a given shape preserved by the
inverse image of the underlying abelian sheaves. -/
theorem proEtaleRingModulePullback_preservesLimitsOfShape {X Y : Scheme.{u}} (g : X ⟶ Y)
    (R : Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
    (S : Sheaf (ProEt.topology X) CommRingCat.{u + 1})
    (c : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj R ≅ S)
    (J : Type) [SmallCategory J]
    [PreservesLimitsOfShape J (proEtaleSheafInverseImage g AddCommGrpCat.{u + 1})] :
    PreservesLimitsOfShape J (proEtaleRingModulePullback g R S c) := by
  have hT {T : Scheme.{u}} (A : Sheaf (ProEt.topology T) RingCat.{u + 1}) :
      PreservesLimitsOfShape J (SheafOfModules.toSheaf.{u + 1} A) := by
    have : PreservesLimitsOfShape J
        (SheafOfModules.toSheaf.{u + 1} A ⋙ sheafToPresheaf _ _) :=
      inferInstanceAs (PreservesLimitsOfShape J
        (SheafOfModules.forget A ⋙ PresheafOfModules.toPresheaf A.obj))
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf _ _)
  let A := (sheafCompose (ProEt.topology Y) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R
  let B := (sheafCompose (ProEt.topology X) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj S
  have := hT A
  have := hT B
  have : ReflectsLimitsOfShape J (SheafOfModules.toSheaf.{u + 1} B) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  have : PreservesLimitsOfShape J
      (proEtaleRingModulePullback g R S c ⋙ SheafOfModules.toSheaf.{u + 1} B) :=
    preservesLimitsOfShape_of_natIso (finiteUnderlying g R S c).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (SheafOfModules.toSheaf.{u + 1} B)

end AlgebraicGeometry.Scheme
