/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Closed.IhomComparisonCompIso
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsComp
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.TwoColimitMonoidal

/-!
# The internal Hom comparison for a composite of flat coefficient changes

Let `a : Λ ⟶ Λ'`, `b : Λ' ⟶ Λ''` and `c : Λ ⟶ Λ''` be morphisms of commutative condensed rings
with `a ≫ b = c`, and `X` a scheme such that the extensions of scalars along `a_X`, `b_X` and
`c_X` are exact. The derived extensions of scalars `T_a`, `T_b`, `T_c` are monoidal
(`Functor.leftDerivedFunctorMonoidal`), and the transitivity isomorphism
`T_a ⋙ T_b ≅ T_c` (`ProEtale.CondensedRing.leftDerivedExtendScalarsCompIso`) is a monoidal natural
isomorphism (`ProEtale.CondensedRing.isMonoidal_leftDerivedExtendScalarsCompIso_hom`).

Consequently, by `Functor.LaxMonoidal.ihomComparison_app_of_iso`, the internal Hom comparison
`T_c [A, B] ⟶ [T_c A, T_c B]` for `c` is the composite of the comparisons for `a` and `b`, under
the transitivity isomorphism.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

/-- The derived extension of scalars `T_a = Λ'_X ⊗ᴸ_{Λ_X} -` along a coefficient change `a` is
monoidal, with comonoidal structure the tensor comparison `Functor.leftDerivedTensorComparison`. -/
@[instance_reducible]
noncomputable def leftDerivedExtendScalarsCoefficientMapMonoidal
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] (X : Scheme.{u}) :
    L(Mod.extendScalars (coefficientMap a X)).Monoidal :=
  letI := Mod.extendScalarsMonoidal (coefficientMap a X)
  (Mod.extendScalars (coefficientMap a X)).leftDerivedFunctorMonoidal

variable {Λ Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] [MonObj Λ''] [IsCommMonObj Λ'']
  (a : Λ ⟶ Λ') [IsMonHom a] (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c]
  (X : Scheme.{u}) [PreservesFiniteLimits (Mod.extendScalars (coefficientMap a X))]
  [PreservesFiniteLimits (Mod.extendScalars (coefficientMap b X))]
  [PreservesFiniteLimits (Mod.extendScalars (coefficientMap c X))]

/-- Transitivity of the derived extension of scalars along exact coefficient changes:
`T_a ⋙ T_b ≅ T_c` for `a ≫ b = c`. The extensions of scalars being exact, the composite of their
derived functors is the derived functor of the composite, which is the extension of scalars along
`a_X ≫ b_X = c_X`. -/
noncomputable def leftDerivedExtendScalarsCompIso (hc : a ≫ b = c) :
    L(Mod.extendScalars (coefficientMap a X)) ⋙ L(Mod.extendScalars (coefficientMap b X)) ≅
      L(Mod.extendScalars (coefficientMap c X)) :=
  have : PreservesFiniteLimits (Mod.extendScalars (coefficientMap a X ≫ coefficientMap b X)) :=
    preservesFiniteLimits_of_natIso
      (Mod.extendScalarsIsoOfEq (coefficientMap_comp_eq a b c hc X)).symm
  (Functor.leftDerivedFunctorCompIso _ _).symm ≪≫
    Functor.leftDerivedFunctorNatIso _
      ((Mod.extendScalarsComp _ _).symm ≪≫
        Mod.extendScalarsIsoOfEq (coefficientMap_comp_eq a b c hc X))

/-- The transitivity isomorphism `T_a ⋙ T_b ≅ T_c` of the derived extensions of scalars along
exact coefficient changes is a monoidal natural isomorphism. -/
lemma isMonoidal_leftDerivedExtendScalarsCompIso_hom (hc : a ≫ b = c) :
    letI := leftDerivedExtendScalarsCoefficientMapMonoidal a X
    letI := leftDerivedExtendScalarsCoefficientMapMonoidal b X
    letI := leftDerivedExtendScalarsCoefficientMapMonoidal c X
    NatTrans.IsMonoidal (leftDerivedExtendScalarsCompIso a b c X hc).hom := by
  let := Mod.extendScalarsMonoidal (coefficientMap a X)
  let := Mod.extendScalarsMonoidal (coefficientMap b X)
  let := Mod.extendScalarsMonoidal (coefficientMap c X)
  let := Mod.extendScalarsMonoidal (coefficientMap a X ≫ coefficientMap b X)
  have : PreservesFiniteLimits (Mod.extendScalars (coefficientMap a X ≫ coefficientMap b X)) :=
    preservesFiniteLimits_of_natIso
      (Mod.extendScalarsIsoOfEq (coefficientMap_comp_eq a b c hc X)).symm
  let : (Mod.extendScalars (coefficientMap a X) ⋙
      Mod.extendScalars (coefficientMap b X)).LaxMonoidal :=
    Functor.LaxMonoidal.comp _ _
  have : NatTrans.IsMonoidal
      (Mod.extendScalarsComp (coefficientMap a X) (coefficientMap b X)).hom :=
    Mod.isMonoidal_extendScalarsComp_hom _ _
  have := Mod.isMonoidal_extendScalarsIsoOfEq_hom (coefficientMap_comp_eq a b c hc X)
  have : NatTrans.IsMonoidal ((Mod.extendScalarsComp (coefficientMap a X)
      (coefficientMap b X)).symm ≪≫
        Mod.extendScalarsIsoOfEq (coefficientMap_comp_eq a b c hc X)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((Mod.extendScalarsComp (coefficientMap a X)
      (coefficientMap b X)).inv ≫
        (Mod.extendScalarsIsoOfEq (coefficientMap_comp_eq a b c hc X)).hom))
  exact Functor.isMonoidal_leftDerivedFunctorCompIso_symm_trans_natIso_hom _ _ _

end AlgebraicGeometry.ProEtale.CondensedRing
