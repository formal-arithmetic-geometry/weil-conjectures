/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleComparisonSquare
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerived
public import WeilConjectures.WeilSheaf.SmoothPuritySingleExactNormalization

/-!
# The commutation of the derived extension of scalars with the derived pullback in degree zero

Let `φ : R →+* S` be a morphism of commutative rings and `g : Z ⟶ Y` a morphism of schemes. On a
sheaf `F` placed in degree zero, the commutation `Lg^*(F ⊗ᴸ_R S) ≅ (Lg^* F) ⊗ᴸ_R S`
(`AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso`) is the isomorphism
`g^*(S ⊗_R F) ≅ S ⊗_R g^* F` of sheaves
(`AlgebraicGeometry.Etale.sheafExtendScalarsCompUpperStarIso`) placed in degree zero, through the
comparisons `L(G)(F[0]) ⟶ (G F)[0]` (`CategoryTheory.Functor.puritySingleComparison`) and
`Lg^*(F[0]) ≅ (g^* F)[0]` (`AlgebraicGeometry.Etale.singleFunctorCompLeftDerivedUpperStarIso`)
(`AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_singleFunctor`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

-- `AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso` is built on the
-- braidings below and on Mathlib's `instIsGrothendieckAbelianModuleCat` rather than the shortcut
-- `ModuleCat.isGrothendieckAbelian_of_commRing`. Using the same instances here keeps both sides of
-- the statements below syntactically equal, so that the kernel does not unfold derived functors.
attribute [local instance 10000] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] sheafBraidedCategory
attribute [local instance 0] ModuleCat.isGrothendieckAbelian_of_commRing

variable {R S : Type (u + 1)} [CommRing R] [CommRing S] (φ : R →+* S) {Z Y : Scheme.{u}}
  (g : Z ⟶ Y)

/-- The comparison `Lg^*(F[0]) ≅ (g^* F)[0]` is the comparison
`CategoryTheory.Functor.puritySingleComparison` of the exact functor `g^*`. -/
lemma singleFunctorCompLeftDerivedUpperStarIso_hom_app (A : Type (u + 1)) [CommRing A]
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)) :
    (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} A) g).hom.app F =
      (g)^*[ModuleCat.{u + 1} A].puritySingleComparison.app F := by
  rw [Functor.puritySingleComparison_app_eq_exact]
  rfl

/-- **The commutation of `Ψ` with `Lg^*` in degree zero.** On a sheaf `F` placed in degree zero,
`Lg^*(F ⊗ᴸ_R S) ≅ (Lg^* F) ⊗ᴸ_R S` is `g^*(S ⊗_R F) ≅ S ⊗_R g^* F` placed in degree zero. -/
lemma leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_singleFunctor
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) :
    (leftDerivedUpperStarEtaleSheafExtendScalarsIso φ g).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj F) ≫
      L(sheafExtendScalars φ Z).map
        ((singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} R) g).hom.app F) ≫
        (sheafExtendScalars φ Z).puritySingleComparison.app ((g)^*[ModuleCat.{u + 1} R].obj F) =
    L((g)^*[ModuleCat.{u + 1} S]).map ((sheafExtendScalars φ Y).puritySingleComparison.app F) ≫
      (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} S) g).hom.app
        ((sheafExtendScalars φ Y).obj F) ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((sheafExtendScalarsCompUpperStarIso φ g).hom.app F) := by
  rw [singleFunctorCompLeftDerivedUpperStarIso_hom_app,
    singleFunctorCompLeftDerivedUpperStarIso_hom_app]
  refine Functor.app_singleFunctor_comp_puritySingleComparison _ _ _ _ _ _ (fun K ↦ ?_) F
  have h := leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_comp_counit φ g K
  dsimp only [leftDerivedUpperStarEtaleSheafExtendScalarsCounit,
    leftDerivedEtaleSheafExtendScalarsUpperStarCounit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
  rw [Category.assoc] at h
  exact h

end AlgebraicGeometry.Etale
