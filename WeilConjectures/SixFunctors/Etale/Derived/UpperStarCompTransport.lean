/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarIdCoherence

/-!
# Transport of the composition isomorphisms of derived étale pullbacks

The composition isomorphisms `L(g₁₂)^* ≅ Lg₂^* ⋙ Lg₁^*` of derived pullbacks on étale sheaves
(`AlgebraicGeometry.Etale.leftDerivedUpperStarComp`) are compatible with rewriting the morphisms
along equalities (`AlgebraicGeometry.Etale.eqToHom_comp_leftDerivedUpperStarComp_hom_app`,
`AlgebraicGeometry.Etale.leftDerivedUpperStarComp_hom_app_congr`), and
the composition isomorphism for `𝟙 ≫ 𝟙` is given by the identity isomorphism
(`AlgebraicGeometry.Etale.leftDerivedUpperStarComp_id_id_hom_app`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

/-- The composition isomorphisms of derived pullbacks are compatible with rewriting the
morphisms along equalities. -/
lemma eqToHom_comp_leftDerivedUpperStarComp_hom_app
    {Λ : Type (u + 1)} [CommRing Λ] {T S R : Scheme.{u}} (g₁ : T ⟶ S)
    {g₂ g₂' : S ⟶ R} {g₁₂ g₁₂' : T ⟶ R} (e₂ : g₂ = g₂') (e₁₂ : g₁₂ = g₁₂')
    (h : g₁₂ = g₁ ≫ g₂) (h' : g₁₂' = g₁ ≫ g₂')
    (K : DerivedCategory (Sheaf R.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    eqToHom (by rw [e₁₂]) ≫ (leftDerivedUpperStarComp _ g₁ g₂ g₁₂ h).hom.app K ≫
        L(upperStar (ModuleCat.{u + 1} Λ) g₁).map (eqToHom (by rw [e₂])) =
      (leftDerivedUpperStarComp _ g₁ g₂' g₁₂' h').hom.app K := by
  subst e₂ e₁₂
  simp

/-- The composition isomorphisms of derived pullbacks for two representatives of the same
composite differ by the transport along their equality. -/
lemma leftDerivedUpperStarComp_hom_app_congr
    (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
    [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
    [Abelian.HasFunctorialFlatResolution A] {T S R : Scheme.{u}} (g₁ : T ⟶ S) (g₂ : S ⟶ R)
    {g₁₂ g₁₂' : T ⟶ R} (e : g₁₂ = g₁₂') (h : g₁₂ = g₁ ≫ g₂) (h' : g₁₂' = g₁ ≫ g₂)
    (K : DerivedCategory (Sheaf R.smallEtaleTopology A)) :
    (leftDerivedUpperStarComp A g₁ g₂ g₁₂ h).hom.app K =
      eqToHom (by rw [e]) ≫ (leftDerivedUpperStarComp A g₁ g₂ g₁₂' h').hom.app K := by
  subst e
  simp

/-- The composition isomorphism `L(𝟙 ≫ 𝟙)^* ≅ L(𝟙)^* ⋙ L(𝟙)^*` of derived étale pullbacks is
`L(𝟙)^*` applied to the inverse of the identity isomorphism `L(𝟙)^* ≅ 𝟭`. -/
lemma leftDerivedUpperStarComp_id_id_hom_app
    (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
    [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
    [Abelian.HasFunctorialFlatResolution A] {T : Scheme.{u}}
    (K : DerivedCategory (Sheaf T.smallEtaleTopology A)) :
    (leftDerivedUpperStarComp A (𝟙 T) (𝟙 T)).hom.app K =
      eqToHom (by rw [Category.comp_id]; rfl) ≫
        L(upperStar A (𝟙 T)).map ((leftDerivedUpperStarId A T).inv.app K) := by
  have hE := leftDerivedUpperStarComp_id_right_hom_app A (𝟙 T) K
  have hEq : (leftDerivedUpperStarComp A (𝟙 T) (𝟙 T) (𝟙 T) (Category.comp_id _).symm).inv.app
      K = (leftDerivedUpperStarComp A (𝟙 T) (𝟙 T)).inv.app K ≫
        eqToHom (by rw [Category.comp_id]) := by
    have (g₁₂ : T ⟶ T) (h : g₁₂ = 𝟙 T ≫ 𝟙 T) :
        (leftDerivedUpperStarComp A (𝟙 T) (𝟙 T) g₁₂ h).inv.app K =
          (leftDerivedUpperStarComp A (𝟙 T) (𝟙 T)).inv.app K ≫ eqToHom (by rw [h]) := by
      subst h
      simp
    exact this _ _
  rw [← cancel_mono (L(upperStar A (𝟙 T)).map ((leftDerivedUpperStarId A T).hom.app K)),
    Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.comp_id (eqToHom _),
    ← cancel_epi ((leftDerivedUpperStarComp A (𝟙 T) (𝟙 T)).inv.app K),
    Iso.inv_hom_id_app_assoc, ← hEq,
    ← cancel_epi ((leftDerivedUpperStarComp A (𝟙 T) (𝟙 T) (𝟙 T)
      (Category.comp_id _).symm).hom.app K),
    hE, Iso.hom_inv_id_app]

end AlgebraicGeometry.Etale
