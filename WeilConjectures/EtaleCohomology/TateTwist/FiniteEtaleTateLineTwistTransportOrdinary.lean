/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineTwistTransport

/-!
# The pullback of the Tate object, for the cached derived categories

The compatibility of the identification `Lf^* Λ_Y(1) ≅ Λ_X(1)` of the Tate twist datum with
`Λ(1) ≅ (μₙ ⊗ Λ)[0]`, with the identifications moved to the other sides, elaborated with the
instances recorded in `AlgebraicGeometry.Etale.DerivedCategoryModule`
(`AlgebraicGeometry.Etale.leftDerivedUpperStar_map_tateObjectOneIso_inv_comp_ordinary`), so that
its single-degree embeddings agree with those of the cached constructions of
`AlgebraicGeometry.Etale.ordinaryFinitePullback`; this keeps the kernel checks of the statements
using it small.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

-- Match the category-instance proofs captured in the recorded derived module category.
attribute [local instance 100000] DerivedCategoryModule.hasSheafify
  DerivedCategoryModule.isGrothendieckAbelian

variable (Λ : Type (u + 1)) [CommRing Λ] [NeZero (ringChar Λ)]

/-- `AlgebraicGeometry.Etale.comp_tateObjectOneIso_hom_eq_of_functors` with the identifications
`Λ(1) ≅ (μₙ ⊗ Λ)[0]` moved to the other sides, for a morphism `T₀` equal to `T`. -/
theorem map_tateObjectOneIso_inv_comp_eq_of_functors {X Y : Scheme.{u}}
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y]
    (SY : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤
      DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (SX : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤
      DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (U : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) ⥤
      DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (c : SY ⋙ L ⟶ U ⋙ SX)
    (σY : tateTwistObject Λ Y 1 ≅
      SY.obj ((extendScalars Λ Y).obj (Y.rootsOfUnitySheaf (ringChar Λ))))
    (σX : tateTwistObject Λ X 1 ≅
      SX.obj ((extendScalars Λ X).obj (X.rootsOfUnitySheaf (ringChar Λ))))
    (τY : tateObject Λ Y 1 ≅ SY.obj (Y.finiteEtaleTateLine (ringChar Λ) Λ
      (CharP.cast_eq_zero Λ (ringChar Λ))))
    (τX : tateObject Λ X 1 ≅ SX.obj (X.finiteEtaleTateLine (ringChar Λ) Λ
      (CharP.cast_eq_zero Λ (ringChar Λ))))
    (hY : σY.inv ≫ τY.hom = SY.map (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ Y).hom)
    (hX : σX.inv ≫ τX.hom = SX.map (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ X).hom)
    (T : L.obj (tateTwistObject Λ Y 1) ⟶ tateTwistObject Λ X 1)
    (φ : (extendScalars Λ Y ⋙ U).obj (Y.rootsOfUnitySheaf (ringChar Λ)) ⟶
      (extendScalars Λ X).obj (X.rootsOfUnitySheaf (ringChar Λ)))
    (hB : L.map σY.hom ≫ c.app _ ≫ SX.map φ = T ≫ σX.hom)
    (ψ : U.obj (Y.finiteEtaleTateLine (ringChar Λ) Λ ringChar.Nat.cast_ringChar) ⟶
      X.finiteEtaleTateLine (ringChar Λ) Λ ringChar.Nat.cast_ringChar)
    (hψ : ψ = U.map (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ Y).inv ≫ φ ≫
      (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ X).hom)
    (T₀ : L.obj (tateObject Λ Y 1) ⟶ tateObject Λ X 1) (hT : T₀ = T) :
    L.map τY.inv ≫ T₀ = c.app _ ≫ SX.map ψ ≫ τX.inv := by
  subst hT
  exact Iso.map_inv_comp_eq_of_comp_hom_eq L τY τX T₀ _ _
    (comp_tateObjectOneIso_hom_eq_of_functors Λ SY SX U L c σY σX τY τX hY hX T₀ φ hB ψ hψ)

/-- The compatibility of `Lf^* Λ_Y(1) ≅ Λ_X(1)` with `Λ(1) ≅ (μₙ ⊗ Λ)[0]`, with the latter
moved to the other sides, elaborated with the instances of
`AlgebraicGeometry.Etale.DerivedCategoryModule`. -/
theorem leftDerivedUpperStar_map_tateObjectOneIso_inv_comp_ordinary [Finite Λ]
    {X Y : Scheme.{u}} [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] (f : X ⟶ Y)
    [IsIso (upperStarTateSheafToTateSheaf Λ f)] :
    (upperStar (ModuleCat.{u + 1} Λ) f).leftDerivedFunctor.map
          (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv ≫
        (leftDerivedUpperStarTateObjectIso f 1).hom =
      (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ) f).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map (upperStarFiniteEtaleTateLineIso Λ f).hom ≫
          (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv :=
  map_tateObjectOneIso_inv_comp_eq_of_functors Λ _ _ _ _ _ _ _ _ _
    (tateTwistObjectOneIso_inv_comp_tateObjectOneIsoFiniteEtaleTateLine_hom Λ)
    (tateTwistObjectOneIso_inv_comp_tateObjectOneIsoFiniteEtaleTateLine_hom Λ)
    _ _ (leftDerivedUpperStar_map_tateTwistObjectOneIso Λ f) _
    (upperStarFiniteEtaleTateLineIso_hom_eq Λ f) _ rfl

end AlgebraicGeometry.Etale
