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

## Implementation details

`AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso` is built on other
braidings of `ModuleCat`. Restating it once with the instances found here
(`leftDerivedUpperStarEtaleSheafExtendScalarsHom`) keeps the kernel from comparing the two
monoidal structures inside the derived functors.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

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

/-- `(leftDerivedUpperStarEtaleSheafExtendScalarsIso φ g).hom`, with its source and target
elaborated with the instances found here. -/
private noncomputable def leftDerivedUpperStarEtaleSheafExtendScalarsHom :
    L(sheafExtendScalars φ Y) ⋙ L((g)^*[ModuleCat.{u + 1} S]) ⟶
      L((g)^*[ModuleCat.{u + 1} R]) ⋙ L(sheafExtendScalars φ Z) :=
  (leftDerivedUpperStarEtaleSheafExtendScalarsIso φ g).hom

/-- `AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_comp_counit`,
with the counits unfolded. -/
private lemma leftDerivedUpperStarEtaleSheafExtendScalarsHom_app_comp_counit
    (K : HomotopyCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) (.up ℤ)) :
    (leftDerivedUpperStarEtaleSheafExtendScalarsHom φ g).app (DerivedCategory.Qh.obj K) ≫
        L(sheafExtendScalars φ Z).map
          ((g)^*[ModuleCat.{u + 1} R].leftDerivedFunctorCounit.app K) ≫
        (sheafExtendScalars φ Z).leftDerivedFunctorCounit.app
          (((g)^*[ModuleCat.{u + 1} R].mapHomotopyCategory _).obj K) =
      L((g)^*[ModuleCat.{u + 1} S]).map
          ((sheafExtendScalars φ Y).leftDerivedFunctorCounit.app K) ≫
        (g)^*[ModuleCat.{u + 1} S].leftDerivedFunctorCounit.app
          (((sheafExtendScalars φ Y).mapHomotopyCategory _).obj K) ≫
        DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategorySquare
          (sheafExtendScalarsCompUpperStarIso φ g).hom _).app K) := by
  have h := leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_comp_counit φ g K
  dsimp only [leftDerivedUpperStarEtaleSheafExtendScalarsCounit,
    leftDerivedEtaleSheafExtendScalarsUpperStarCounit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
  rw [Category.assoc] at h
  exact h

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
  exact Functor.app_singleFunctor_comp_puritySingleComparison _ _ _ _
    (leftDerivedUpperStarEtaleSheafExtendScalarsHom φ g)
    (sheafExtendScalarsCompUpperStarIso φ g).hom
    (leftDerivedUpperStarEtaleSheafExtendScalarsHom_app_comp_counit φ g) F

end AlgebraicGeometry.Etale
