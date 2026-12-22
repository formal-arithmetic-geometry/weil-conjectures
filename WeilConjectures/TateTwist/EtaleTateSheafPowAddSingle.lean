/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlatTensor
public import WeilConjectures.TateTwist.EtaleTateSheafPowAdd

/-!
# The additivity of the étale Tate twists through `F[0] ⊗ᴸ G[0] ≅ (F ⊗ G)[0]`

The identification `L[0] ⊗ᴸ F[0] ≅ (L ⊗ F)[0]` of étale sheaves placed in degree zero
(`Etale.singleFunctorObjTensorIso`, flat `L`) is the general one
(`DerivedCategory.singleFunctorObjTensorIsoOfFlat`, flat `F`)
(`Etale.singleFunctorObjTensorIso_eq_singleFunctorObjTensorIsoOfFlat`). Consequently the
additivity of the Tate twists is that of the tensor powers of the Tate sheaf placed in degree
zero, through the latter identification
(`Etale.singleFunctorObjTensorIsoOfFlat_hom_comp_map_tateSheafPowAddIso_hom_comp`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Etale

open Scheme

variable {A : Type*} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] {X : Scheme.{u}}

/-- The two descriptions of `L[0] ⊗ᴸ F[0] ≅ (L ⊗ F)[0]` for flat sheaves agree. -/
lemma singleFunctorObjTensorIso_eq_singleFunctorObjTensorIsoOfFlat
    (L F : Sheaf X.smallEtaleTopology A) (hL : ObjectProperty.flat L)
    (hF : ObjectProperty.flat F) :
    singleFunctorObjTensorIso L F hL = DerivedCategory.singleFunctorObjTensorIsoOfFlat L F hF := by
  unfold DerivedCategory.singleFunctorObjTensorIsoOfFlat CochainComplex.singleTensorSingleIso
  rfl


variable (Λ : Type (u + 1)) [CommRing Λ] [NeZero (ringChar Λ)] (X : Scheme.{u})
  [HasInvertibleExponent Λ X]

/-- The additivity of the tensor powers of the Tate sheaf, placed in degree zero and read through
`Λ_X(d) ≅ (Λ_X(1)^{⊗ d})[0]`, is the additivity of the Tate twists. -/
lemma singleFunctorObjTensorIsoOfFlat_hom_comp_map_tateSheafPowAddIso_hom_comp (d e : ℕ) :
    (DerivedCategory.singleFunctorObjTensorIsoOfFlat _ _ (flat_tateSheafPow Λ X e)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map (tateSheafPowAddIso Λ X d e).hom ≫
        (tateObjectNatIsoSingleFunctor Λ X (d + e)).inv =
      ((tateObjectNatIsoSingleFunctor Λ X d).inv ⊗ₘ (tateObjectNatIsoSingleFunctor Λ X e).inv) ≫
        (HasTateTwist.twistObjectAddIso (Λ := Λ) X d e).hom ≫
        eqToHom (congrArg (tateObject Λ X) (Nat.cast_add d e).symm) := by
  have h := twistObjectAddIso_hom_comp_tateObjectNatIsoSingleFunctor_hom Λ X d e
  rw [singleFunctorObjTensorIso_eq_singleFunctorObjTensorIsoOfFlat _ _ _
    (flat_tateSheafPow Λ X e)] at h
  rw [← cancel_epi ((tateObjectNatIsoSingleFunctor Λ X d).hom ⊗ₘ
    (tateObjectNatIsoSingleFunctor Λ X e).hom), tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
    Iso.hom_inv_id, id_tensorHom_id, Category.id_comp, ← reassoc_of% h, Iso.hom_inv_id,
    Category.comp_id]

end AlgebraicGeometry.Etale
