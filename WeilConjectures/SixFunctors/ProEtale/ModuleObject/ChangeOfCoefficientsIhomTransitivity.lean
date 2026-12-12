/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsCompMonoidal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsComp

/-!
# Transitivity of the internal Hom comparison in the coefficients

Let `a : Λ ⟶ Λ'`, `b : Λ' ⟶ Λ''` and `c : Λ ⟶ Λ''` be morphisms of commutative condensed rings
with `a ≫ b = c`, not necessarily flat, and `X` a scheme. For the derived extensions of scalars
`T_a`, `T_b`, `T_c` of module objects over `Λ_X`, `Λ'_X`, monoidal through
`Functor.leftDerivedFunctorMonoidal`, the internal Hom comparison
`T_c RHom(A, B) ⟶ RHom(T_c A, T_c B)` is the composite of the comparisons for `a` and `b`, under
the transitivity isomorphism `T_a ⋙ T_b ≅ T_c`
(`ProEtale.CondensedRing.ihomComparison_coefficientMap_comp`). This is the instance of
`CategoryTheory.Mod.ihomComparison_derivedExtendScalarsCompIso` for the coefficient maps
`a_X`, `b_X`, `c_X`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable {Λ Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] [MonObj Λ''] [IsCommMonObj Λ'']
  (a : Λ ⟶ Λ') [IsMonHom a] (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c]
  (X : Scheme.{u})

/-- **The internal Hom comparison is transitive in the coefficients**: for coefficient changes
`a ≫ b = c`, not necessarily flat, the comparison `T_c RHom(A, B) ⟶ RHom(T_c A, T_c B)` is the
comparison for `a` followed by the comparison for `b`, under the transitivity isomorphism
`τ : T_a ⋙ T_b ≅ T_c` (`Mod.derivedExtendScalarsCompIso`):
```
τ ≫ v_c ≫ RHom(τ, -) = T_b(v_a) ≫ v_b ≫ RHom(-, τ).
```
-/
theorem ihomComparison_coefficientMap_comp (hc : a ≫ b = c)
    (A B : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))) :
    letI := Mod.extendScalarsMonoidal (coefficientMap a X)
    letI := Mod.extendScalarsMonoidal (coefficientMap b X)
    letI := Mod.extendScalarsMonoidal (coefficientMap c X)
    letI := (Mod.extendScalars (coefficientMap a X)).leftDerivedFunctorMonoidal
    letI := (Mod.extendScalars (coefficientMap b X)).leftDerivedFunctorMonoidal
    letI := (Mod.extendScalars (coefficientMap c X)).leftDerivedFunctorMonoidal
    (Mod.derivedExtendScalarsCompIso (coefficientMap a X) (coefficientMap b X)
        (coefficientMap c X) (coefficientMap_comp_eq a b c hc X)).inv.app ((ihom A).obj B) ≫
        (Functor.LaxMonoidal.ihomComparison L(Mod.extendScalars (coefficientMap c X)) A).app B ≫
        (pre ((Mod.derivedExtendScalarsCompIso (coefficientMap a X) (coefficientMap b X)
          (coefficientMap c X) (coefficientMap_comp_eq a b c hc X)).inv.app A)).app
          (L(Mod.extendScalars (coefficientMap c X)).obj B) =
      L(Mod.extendScalars (coefficientMap b X)).map
          ((Functor.LaxMonoidal.ihomComparison L(Mod.extendScalars (coefficientMap a X)) A).app
            B) ≫
        (Functor.LaxMonoidal.ihomComparison L(Mod.extendScalars (coefficientMap b X))
          (L(Mod.extendScalars (coefficientMap a X)).obj A)).app
            (L(Mod.extendScalars (coefficientMap a X)).obj B) ≫
        (ihom (L(Mod.extendScalars (coefficientMap b X)).obj
          (L(Mod.extendScalars (coefficientMap a X)).obj A))).map
            ((Mod.derivedExtendScalarsCompIso (coefficientMap a X) (coefficientMap b X)
              (coefficientMap c X) (coefficientMap_comp_eq a b c hc X)).inv.app B) := by
  -- The two sides agree up to instances reducibly; `exact` would unfold `condensedRingObj`.
  have h := Mod.ihomComparison_derivedExtendScalarsCompIso (coefficientMap a X)
    (coefficientMap b X) (coefficientMap c X) (coefficientMap_comp_eq a b c hc X) A B
  convert h using 0

end AlgebraicGeometry.ProEtale.CondensedRing
