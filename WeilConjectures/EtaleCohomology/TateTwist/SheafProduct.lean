/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.TensorInverseZPowMap
public import WeilConjectures.EtaleCohomology.TateTwist.Basic
public import WeilConjectures.SixFunctors.Etale.Derived.InvertibleSheafPowersProduct
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Surjective

/-!
# Products of the Tate sheaves

Let `Λ` be a commutative ring of positive characteristic `n` and `X` a scheme on which `n` is
invertible. The Tate sheaves `Λ_X(m) = (μₙ ⊗ Λ)^{⊗ m}` (`AlgebraicGeometry.Etale.tateTwistSheaf`)
are the pullbacks of the integer tensor powers of the Tate sheaf of `S = Spec ℤ[1/n]`, whence the
products `Λ_X(a) ⊗ Λ_X(b) ≅ Λ_X(a + b)` (`AlgebraicGeometry.Etale.tateTwistSheafAddIso`).

The tensor inverse of the Tate sheaf of `S` is coherent
(`AlgebraicGeometry.Etale.coherent_tateSheafTensorInverse`): its two identifications
`Λ_S(1) ⊗ Λ_S(-1) ≅ Λ_S` and `Λ_S(-1) ⊗ Λ_S(1) ≅ Λ_S` differ by the braiding, and the Tate sheaf
becomes the unit on the étale cover adjoining a primitive `n`-th root of unity, along which the
pullback is faithful.

## Implementation details

The private lemma `copy_addIso_hom_comp` is stated for a generic coherent family, so that the
kernel does not unfold the specific families.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

variable (Λ : Type (u + 1)) [CommRing Λ] [NeZero (ringChar Λ)]

/-- **The tensor inverse of the Tate sheaf of `Spec ℤ[1/n]` is coherent**: the identification
`Λ_S(-1) ⊗ Λ_S(1) ≅ Λ_S` is the braiding followed by `Λ_S(1) ⊗ Λ_S(-1) ≅ Λ_S`, and the Tate
sheaf is the unit on the cover `V`, along which the pullback is faithful. -/
lemma coherent_tateSheafTensorInverse : (tateSheafTensorInverse Λ).Coherent := by
  have := Etale.faithful_upperStar_of_surjective Λ (tateCover Λ) (surjective_tateCover Λ)
  have : ((tateCover Λ)^*[ModuleCat.{u + 1} Λ]).Braided := { }
  exact TensorInverse.Coherent.of_braided rfl _ (upperStarTateCoverTateSheafIso Λ)

/-- The products `Λ_X(a) ⊗ Λ_X(b) ≅ Λ_X(a + b)` of the Tate sheaves: the pullbacks of the products
of the integer tensor powers of the Tate sheaf of `S = Spec ℤ[1/n]`. -/
noncomputable def tateTwistSheafAddIso (X : Scheme.{u}) [HasInvertibleExponent Λ X] (a b : ℤ) :
    tateTwistSheaf Λ X a ⊗ tateTwistSheaf Λ X b ≅ tateTwistSheaf Λ X (a + b) :=
  Functor.Monoidal.μIso _ _ _ ≪≫
    (toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ].mapIso
      ((tateSheafTensorInverse Λ).addIso a b (a + b) rfl)

/-- The products of a copy of a coherent family `P` are carried by isomorphisms
`ψ m = eqToHom ≫ φ m` to a morphism `g` as soon as the products of `P` are carried by `φ` to `g`. -/
private lemma copy_addIso_hom_comp {C : Type*} [Category C] [MonoidalCategory C]
    {P : IntTensorFamily C} {F : ℤ → C} (hF : F = P.obj) {G : ℤ → C} (ψ : ∀ m, F m ≅ G m)
    (φ : ∀ m, P.obj m ⟶ G m) (hψ : ∀ m, (ψ m).hom = eqToHom (congrFun hF m) ≫ φ m) (a b : ℤ)
    (g : G a ⊗ G b ⟶ G (a + b)) (h : (P.addIso a b).hom ≫ φ (a + b) = (φ a ⊗ₘ φ b) ≫ g) :
    ((P.copy F hF).addIso a b).hom ≫ (ψ (a + b)).hom = ((ψ a).hom ⊗ₘ (ψ b).hom) ≫ g := by
  subst hF
  simpa [hψ, IntTensorFamily.copy_addIso] using h

variable (X : Scheme.{u}) [HasInvertibleExponent Λ X] in
/-- **The Tate twists are the Tate sheaves placed in degree zero, compatibly with the products**:
`Λ_X(m) ≅ Λ_X(m)[0]` (`AlgebraicGeometry.Etale.tateTwistObjectIsoSingleFunctor`) carries
`Λ_X(a) ⊗ᴸ Λ_X(b) ≅ Λ_X(a + b)` to
`Λ_X(a)[0] ⊗ᴸ Λ_X(b)[0] ≅ (Λ_X(a) ⊗ Λ_X(b))[0] ≅ Λ_X(a + b)[0]`. -/
theorem tateTwistObjectAddIso_hom_comp_tateTwistObjectIsoSingleFunctor_hom (a b : ℤ) :
    (tateTwistObjectAddIso Λ X a b).hom ≫ (tateTwistObjectIsoSingleFunctor Λ X (a + b)).hom =
      ((tateTwistObjectIsoSingleFunctor Λ X a).hom ⊗ₘ
          (tateTwistObjectIsoSingleFunctor Λ X b).hom) ≫
        (singleFunctorObjTensorIso _ _ (flat_tateTwistSheaf Λ X a)).hom ≫
          (DerivedCategory.singleFunctor _ 0).map (tateTwistSheafAddIso Λ X a b).hom :=
  copy_addIso_hom_comp (tateTwistObject_eq Λ X) (tateTwistObjectIsoSingleFunctor Λ X) _
    (fun _ ↦ rfl) a b _
    (pullbackIntTensorFamily_addIso_hom_comp (tateSheafTensorInverse Λ)
      (toInvertibleExponentBase (Λ := Λ) X) a b)

end AlgebraicGeometry.Etale
