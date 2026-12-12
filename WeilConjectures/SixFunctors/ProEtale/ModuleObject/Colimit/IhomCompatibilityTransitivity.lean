/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Closed.IhomComparisonCompIso
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IhomCompatibilityFinite

/-!
# Transitivity of the internal Hom comparison for `E ⟶ F ⟶ ℚ̄_ℓ`

Let `X` be a separated scheme of finite type over a field `k` with `char k ≠ ℓ`, and `E ≤ F` finite
subextensions of `ℚ̄_ℓ / ℚ_ℓ`. On bounded constructible complexes, the internal Hom comparison of
the extension of scalars `E ⟶ ℚ̄_ℓ` is the comparison for `E ⟶ F` followed by the comparison for
`F ⟶ ℚ̄_ℓ`, under the monoidal transitivity isomorphism `T_{E,F} ⋙ T_{F,Ω} ≅ T_{E,Ω}`
(`ProEtale.CondensedRing.ihomComparison_constructibleToPadicAlgClCompIso`). For arbitrary, not
necessarily flat, coefficient changes on the ambient derived categories, see
`CategoryTheory.Mod.ihomComparison_derivedExtendScalarsCompIso`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- **The internal Hom comparison is transitive for `E ⟶ F ⟶ ℚ̄_ℓ`** on bounded constructible
complexes: for finite subextensions `E ≤ F` of `ℚ̄_ℓ`, the comparison for `E ⟶ ℚ̄_ℓ` is the
comparison for `E ⟶ F` followed by the comparison for `F ⟶ ℚ̄_ℓ`, under the transitivity
isomorphism `τ : T_{E,F} ⋙ T_{F,Ω} ≅ T_{E,Ω}` (`ProEtale.constructibleToPadicAlgClCompIso`). -/
theorem ihomComparison_constructibleToPadicAlgClCompIso
    {E F : PadicAlgCl.FiniteIntermediateField ℓ} (h : E ≤ F)
    (A B : PadicSubfieldConstructible X.left ℓ E) :
    (constructibleToPadicAlgClCompIso X.left ℓ h).hom.app ((ihom A).obj B) ≫
        (Functor.LaxMonoidal.ihomComparison (constructibleToPadicAlgCl X.left ℓ E) A).app B ≫
        (pre ((constructibleToPadicAlgClCompIso X.left ℓ h).hom.app A)).app
          ((constructibleToPadicAlgCl X.left ℓ E).obj B) =
      (constructibleToPadicAlgCl X.left ℓ F).map
          ((Functor.LaxMonoidal.ihomComparison (constructibleExtendScalars X.left ℓ h) A).app B) ≫
        (Functor.LaxMonoidal.ihomComparison (constructibleToPadicAlgCl X.left ℓ F)
          ((constructibleExtendScalars X.left ℓ h).obj A)).app
            ((constructibleExtendScalars X.left ℓ h).obj B) ≫
        (ihom ((constructibleToPadicAlgCl X.left ℓ F).obj
          ((constructibleExtendScalars X.left ℓ h).obj A))).map
            ((constructibleToPadicAlgClCompIso X.left ℓ h).hom.app B) :=
  Functor.LaxMonoidal.ihomComparison_app_of_iso _ _ _ _ A B

end AlgebraicGeometry.ProEtale.CondensedRing
