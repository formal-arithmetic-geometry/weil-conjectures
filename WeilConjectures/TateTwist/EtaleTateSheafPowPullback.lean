/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistPullback
public import WeilConjectures.SixFunctors.Etale.Derived.LeftDerivedUpperStarSingle
public import WeilConjectures.TateTwist.EtaleTateSheafPow

/-!
# The pullback of the étale Tate twists of nonnegative weight

Let `Λ` be a commutative ring of positive characteristic `n` and `g : X ⟶ Y` a morphism of
schemes on which `n` is invertible. The Tate twist datum identifies `Lg^* Λ_Y(d) ≅ Λ_X(d)`
(`AlgebraicGeometry.Etale.leftDerivedUpperStarTateObjectIso`) through the composition isomorphism
of the derived pullbacks from `Spec ℤ[1/n]`. This file shows that for `d ∈ ℕ`, through the
identifications `Λ_X(d) ≅ (Λ_X(1)^{⊗ d})[0]`
(`AlgebraicGeometry.Etale.tateObjectNatIsoSingleFunctor`), it is the pullback map
`g^* Λ_Y(1)^{⊗ d} ⟶ Λ_X(1)^{⊗ d}` of the tensor powers of the Tate sheaves
(`AlgebraicGeometry.Etale.upperStarTateSheafPowMap`), built from the comparisons
`g^* (μₙ ⊗ Λ) ⟶ μₙ ⊗ Λ` (`AlgebraicGeometry.Etale.upperStarTateSheafToTateSheaf`):
`Etale.leftDerivedUpperStarTateObjectIso_hom_comp_tateObjectNatIsoSingleFunctor_hom`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The pullback `g^*` of étale sheaves of `Λ`-modules is compatible with the braidings: its
comparison maps `δ` are the mates of the comparison maps `μ` of the lax braided pushforward `g_*`
(`AlgebraicGeometry.Etale.upperStar_δ`). -/
lemma upperStar_map_braiding_comp_δ {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (g)^*[ModuleCat.{u + 1} Λ].map (β_ F G).hom ≫ δ (g)^*[ModuleCat.{u + 1} Λ] G F =
      δ (g)^*[ModuleCat.{u + 1} Λ] F G ≫ (β_ _ _).hom := by
  have hn := (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).counit.naturality
    (β_ ((g)^*[ModuleCat.{u + 1} Λ].obj F) ((g)^*[ModuleCat.{u + 1} Λ].obj G)).hom
  simp only [Functor.comp_map, Functor.id_map] at hn
  rw [upperStar_δ, upperStar_δ, Category.assoc, ← hn, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, Category.assoc, Functor.LaxBraided.braided]
  congr 2
  exact (BraidedCategory.braiding_naturality_assoc _ _ _).symm

/-- The pullback maps `g^* Λ_Y(1)^{⊗ d} ⟶ Λ_X(1)^{⊗ d}` of the tensor powers of the Tate sheaves,
built from the comparisons `g^* Λ_Y(1) ⟶ Λ_X(1)` (`upperStarTateSheafToTateSheaf`) and the
comparison maps of the oplax monoidal pullback. -/
noncomputable def upperStarTateSheafPowMap {X Y : Scheme.{u}} (g : X ⟶ Y) :
    (d : ℕ) → (g)^*[ModuleCat.{u + 1} Λ].obj (tateSheafPow Λ Y d) ⟶ tateSheafPow Λ X d
  | 0 => η (g)^*[ModuleCat.{u + 1} Λ]
  | d + 1 => δ (g)^*[ModuleCat.{u + 1} Λ] _ _ ≫
      (upperStarTateSheafPowMap g d ⊗ₘ upperStarTateSheafToTateSheaf Λ g)

section

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

private lemma app_unit_comp_η : τ.app (𝟙_ C) ≫ η G = η F := by
  rw [← cancel_epi (Functor.LaxMonoidal.ε F), Functor.Monoidal.ε_η,
    NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η]

private lemma app_tensor_comp_δ (A B : C) :
    τ.app (A ⊗ B) ≫ δ G A B = δ F A B ≫ (τ.app A ⊗ₘ τ.app B) := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F A B), NatTrans.IsMonoidal.tensor_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, Functor.Monoidal.μ_δ_assoc]

end

variable [NeZero (ringChar Λ)]

/-- Through the identifications `Λ_X(d) ≅ Λ_X(1)^{⊗ d}` of the sheaves underlying the Tate twists
(`tateTwistSheafNatIso`), the composition isomorphism of the pullbacks along `X ⟶ Y ⟶ Spec ℤ[1/n]`
is the pullback map of the tensor powers of the Tate sheaves (`upperStarTateSheafPowMap`). -/
lemma upperStarComp_inv_app_comp_tateTwistSheafNatIso_hom {X Y : Scheme.{u}} (g : X ⟶ Y)
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] (d : ℕ) :
    (upperStarComp (ModuleCat.{u + 1} Λ) g (toInvertibleExponentBase (Λ := Λ) Y) _
        (comp_toInvertibleExponentBase g).symm).inv.app ((tateSheafTensorInverse Λ).zpow d) ≫
      (tateTwistSheafNatIso Λ X d).hom =
    (g)^*[ModuleCat.{u + 1} Λ].map (tateTwistSheafNatIso Λ Y d).hom ≫
      upperStarTateSheafPowMap Λ g d := by
  let c := upperStarComp (ModuleCat.{u + 1} Λ) g (toInvertibleExponentBase (Λ := Λ) Y) _
    (comp_toInvertibleExponentBase g).symm
  induction d with
  | zero =>
    have h := app_unit_comp_η c.inv
    simpa [tateTwistSheafNatIso, upperStarTateSheafPowMap, c] using h
  | succ d ih =>
    have h := app_tensor_comp_δ c.inv (tateSheaf Λ (invertibleExponentBase.{u} Λ))
      ((tateSheafTensorInverse Λ).zpow d)
    have hT : c.inv.app (tateSheaf Λ (invertibleExponentBase.{u} Λ)) ≫
        upperStarTateSheafToTateSheaf Λ (toInvertibleExponentBase (Λ := Λ) X) =
        (g)^*[ModuleCat.{u + 1} Λ].map
          (upperStarTateSheafToTateSheaf Λ (toInvertibleExponentBase (Λ := Λ) Y)) ≫
        upperStarTateSheafToTateSheaf Λ g := by
      rw [← upperStarTateSheafToTateSheaf_comp Λ g (toInvertibleExponentBase (Λ := Λ) Y) _
        (comp_toInvertibleExponentBase g).symm, Iso.inv_hom_id_app_assoc]
    have hb := upperStar_map_braiding_comp_δ Λ g (tateSheaf Λ Y) (tateSheafPow Λ Y d)
    simp only [tateTwistSheafNatIso, upperStarTateSheafPowMap, Iso.trans_hom, Iso.symm_hom,
      tensorIso_hom, Functor.Monoidal.μIso_inv, Functor.map_comp, Category.assoc,
      upperStarTateSheafIso, asIso_hom]
    erw [reassoc_of% h]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    erw [hT, ih]
    rw [reassoc_of% hb, Functor.OplaxMonoidal.comp_δ, Category.assoc,
      ← Functor.OplaxMonoidal.δ_natural_assoc, ← BraidedCategory.braiding_naturality,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    rfl

/-- **The pullback of the Tate twists of nonnegative weight**: through the identifications
`Λ_X(d) ≅ (Λ_X(1)^{⊗ d})[0]` (`tateObjectNatIsoSingleFunctor`), the identification
`Lg^* Λ_Y(d) ≅ Λ_X(d)` of the Tate twist datum (`leftDerivedUpperStarTateObjectIso`) is the
pullback map of the tensor powers of the Tate sheaves (`upperStarTateSheafPowMap`), placed in
degree zero. -/
lemma leftDerivedUpperStarTateObjectIso_hom_comp_tateObjectNatIsoSingleFunctor_hom
    {X Y : Scheme.{u}} (g : X ⟶ Y) [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y]
    (d : ℕ) :
    (leftDerivedUpperStarTateObjectIso (Λ := Λ) g d).hom ≫
        (tateObjectNatIsoSingleFunctor Λ X d).hom =
      (L((g)^*[ModuleCat.{u + 1} Λ])).map (tateObjectNatIsoSingleFunctor Λ Y d).hom ≫
        (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ) g).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map (upperStarTateSheafPowMap Λ g d) := by
  have hπ := (comp_toInvertibleExponentBase (Λ := Λ) g).symm
  let c := leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g (toInvertibleExponentBase (Λ := Λ) Y)
    _ hπ
  let Z := (tateSheafTensorInverse Λ).zpow d
  have key := leftDerivedUpperStarComp_hom_app_singleFunctor (ModuleCat.{u + 1} Λ) g
    (toInvertibleExponentBase (Λ := Λ) Y) _ hπ Z
  have key' : c.inv.app ((DerivedCategory.singleFunctor _ 0).obj Z) ≫
      (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ)
        (toInvertibleExponentBase (Λ := Λ) X)).hom.app Z =
      (L((g)^*[ModuleCat.{u + 1} Λ])).map ((singleFunctorCompLeftDerivedUpperStarIso
          (ModuleCat.{u + 1} Λ) (toInvertibleExponentBase (Λ := Λ) Y)).hom.app Z) ≫
        (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ) g).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((upperStarComp (ModuleCat.{u + 1} Λ) g (toInvertibleExponentBase (Λ := Λ) Y) _
            hπ).inv.app Z) := by
    rw [← cancel_epi (c.hom.app _), Iso.hom_inv_id_app_assoc, reassoc_of% key,
      ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  have hs := upperStarComp_inv_app_comp_tateTwistSheafNatIso_hom Λ g d
  have hn := (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ) g).hom.naturality
    (tateTwistSheafNatIso Λ Y d).hom
  have hc := c.inv.naturality
    ((tateSheafTensorInverse Λ).zpowSingleFunctorIso (d : ℤ)).hom
  simp only [Functor.comp_obj, Functor.comp_map] at hn hc
  simp only [leftDerivedUpperStarTateObjectIso, HasTateTwist.leftDerivedUpperStarTwistObjectIso,
    leftDerivedUpperStarTateTwistObjectIso, pullbackIntTensorFamilyCopyIso,
    pullbackIntTensorFamilyIso, tateObjectNatIsoSingleFunctor, tateTwistObjectIsoSingleFunctor,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, Iso.app_inv, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.map_comp]
  congr 1
  erw [← reassoc_of% hc]
  simp only [Iso.app_hom]
  erw [reassoc_of% key']
  rw [← Functor.map_comp, hs, Functor.map_comp, reassoc_of% hn]
  rfl

end AlgebraicGeometry.Etale
