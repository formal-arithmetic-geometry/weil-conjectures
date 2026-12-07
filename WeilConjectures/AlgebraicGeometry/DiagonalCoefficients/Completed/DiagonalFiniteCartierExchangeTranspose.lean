/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedSourceBoundaryTranspose
public import WeilConjectures.AlgebraicGeometry.Geo.GeoCartierCycleClassDefsSupplement

/-! # The adjoint transpose of the finite Cartier closed exchange

Let `A` be a commutative ring and let `i : D ⟶ Z`, `i' : D' ⟶ Z'`, `g : Z' ⟶ Z`, `gD : D' ⟶ D`
form a commutative square. The adjoint transpose along `g` of the closed exchange
`geoCartierExchange` on constant `A`-modules is the direct image along `i` of the constant
direct-image map along `gD`, followed by the composition comparisons of direct images.

## Implementation details

As for `integralExchange_homEquiv`, the statement uses the objects `geoCartierConstant` in which
`geoCartierExchange` is defined, through `geoCartierConstantDirectImageMap`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

variable (A : Type (u + 1)) [CommRing A]

/-- The inverse of the congruence isomorphism of direct images of sheaves of `A`-modules is the
congruence isomorphism of the reversed equation. -/
theorem lowerStarCongr_inv_eq_module {Z Y : Scheme.{u}} {g g' : Z ⟶ Y} (p : g = g') :
    (lowerStarCongr (ModuleCat.{u + 1} A) p).inv =
      (lowerStarCongr (ModuleCat.{u + 1} A) p.symm).hom := by
  subst p
  rfl

/-- The conjugate of the composition comparison of a commutative square of inverse images of
sheaves of `A`-modules is the corresponding comparison of direct images. -/
theorem conjugateEquiv_upperStarSquare_app_module
    {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {hX : X' ⟶ X} {hS : S' ⟶ S}
    (h : f' ≫ hS = hX ≫ f) (M : Sheaf (Scheme.ProEt.topology X') (ModuleCat.{u + 1} A)) :
    (conjugateEquiv ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) f).comp
          (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) hX))
        ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) hS).comp
          (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) f'))
        ((upperStarComp (ModuleCat.{u + 1} A) f' hS).symm ≪≫
          upperStarCongr (ModuleCat.{u + 1} A) h ≪≫
          upperStarComp (ModuleCat.{u + 1} A) hX f).hom).app M =
      (lowerStarComp (ModuleCat.{u + 1} A) hX f).hom.app M ≫
        (lowerStarCongr (ModuleCat.{u + 1} A) h.symm).hom.app M ≫
        (lowerStarComp (ModuleCat.{u + 1} A) f' hS).inv.app M := by
  have h₁ : conjugateEquiv ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) f).comp
        (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) hX))
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) (hX ≫ f))
      (upperStarComp (ModuleCat.{u + 1} A) hX f).hom =
        (lowerStarComp (ModuleCat.{u + 1} A) hX f).hom :=
    congrArg Iso.hom (conjugateIsoEquiv_upperStarComp (ModuleCat.{u + 1} A) hX f)
  have h₂ : conjugateEquiv (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) (hX ≫ f))
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) (f' ≫ hS))
      (upperStarCongr (ModuleCat.{u + 1} A) h).hom =
        (lowerStarCongr (ModuleCat.{u + 1} A) h.symm).hom :=
    (congrArg Iso.hom (conjugateIsoEquiv_upperStarCongr (ModuleCat.{u + 1} A) h)).trans
      (lowerStarCongr_inv_eq_module A h)
  have h₃ : conjugateEquiv (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) (f' ≫ hS))
      ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) hS).comp
        (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) f'))
      (upperStarComp (ModuleCat.{u + 1} A) f' hS).inv =
        (lowerStarComp (ModuleCat.{u + 1} A) f' hS).inv :=
    congrArg Iso.inv (conjugateIsoEquiv_upperStarComp (ModuleCat.{u + 1} A) f' hS)
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    ← conjugateEquiv_comp _ (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) (f' ≫ hS)),
    ← conjugateEquiv_comp _ (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) (hX ≫ f)),
    h₁, h₂, h₃]
  rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc]

/-- The inverse-image commutation isomorphism of the finite Cartier exchange is the composite of
the composition comparisons of inverse images. -/
theorem geoCartierPullbackSquare_eq {D D' Z Z' : Scheme.{u}}
    (i : D ⟶ Z) (i' : D' ⟶ Z') (g : Z' ⟶ Z) (gD : D' ⟶ D) (sq : CommSq gD i' i g) :
    geoCartierPullbackSquare A i i' g gD sq =
      (upperStarComp (ModuleCat.{u + 1} A) i' g).symm ≪≫
        upperStarCongr (ModuleCat.{u + 1} A) sq.w.symm ≪≫
        upperStarComp (ModuleCat.{u + 1} A) gD i := by
  unfold geoCartierPullbackSquare
  rfl

/-- The conjugate of the inverse-image commutation isomorphism of the finite Cartier exchange is
the composite of the composition comparisons of direct images. -/
theorem conjugateEquiv_geoCartierPullbackSquare_app {D D' Z Z' : Scheme.{u}}
    (i : D ⟶ Z) (i' : D' ⟶ Z') (g : Z' ⟶ Z) (gD : D' ⟶ D) (sq : CommSq gD i' i g)
    (M : Sheaf (Scheme.ProEt.topology D') (ModuleCat.{u + 1} A)) :
    (conjugateEquiv ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) i).comp
        (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) gD))
        ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) g).comp
          (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) i'))
        (geoCartierPullbackSquare A i i' g gD sq).hom).app M =
      (lowerStarComp (ModuleCat.{u + 1} A) gD i).hom.app M ≫
        (lowerStarCongr (ModuleCat.{u + 1} A) sq.w.symm.symm).hom.app M ≫
        (lowerStarComp (ModuleCat.{u + 1} A) i' g).inv.app M := by
  rw [geoCartierPullbackSquare_eq]
  exact conjugateEquiv_upperStarSquare_app_module A sq.w.symm M

/-- The finite Cartier closed exchange, unfolded. -/
theorem geoCartierExchange_eq {D D' Z Z' : Scheme.{u}}
    (i : D ⟶ Z) (i' : D' ⟶ Z') (g : Z' ⟶ Z) (gD : D' ⟶ D) (sq : CommSq gD i' i g) :
    geoCartierExchange A i i' g gD sq =
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) i').homEquiv
          ((upperStar (ModuleCat.{u + 1} A) g).obj
            ((lowerStar (ModuleCat.{u + 1} A) i).obj (geoCartierConstant A D)))
          (geoCartierConstant A D')
        ((geoCartierPullbackSquare A i i' g gD sq).hom.app
            ((lowerStar (ModuleCat.{u + 1} A) i).obj (geoCartierConstant A D)) ≫
          (upperStar (ModuleCat.{u + 1} A) gD).map
            ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) i).counit.app
              (geoCartierConstant A D)) ≫
          Scheme.proEtaleConstantInverseImageMap gD (ModuleCat.{u + 1} A) (ModuleCat.of A A)) := by
  unfold geoCartierExchange
  rfl

/-- The constant direct-image map of the constant `A`-modules along `w`. -/
def geoCartierConstantDirectImageMap {D D' : Scheme.{u}} (w : D' ⟶ D) :
    geoCartierConstant A D ⟶ (lowerStar (ModuleCat.{u + 1} A) w).obj (geoCartierConstant A D') :=
  Scheme.proEtaleConstantDirectImageMap w (ModuleCat.{u + 1} A) (ModuleCat.of A A)

/-- The adjoint transpose of the constant inverse-image map of the constant `A`-modules is the
constant direct-image map. -/
theorem constantInverseImageMap_homEquiv_module {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) f).homEquiv (geoCartierConstant A Y)
        (geoCartierConstant A X)
      (Scheme.proEtaleConstantInverseImageMap f (ModuleCat.{u + 1} A) (ModuleCat.of A A)) =
      geoCartierConstantDirectImageMap A f := by
  rw [← Equiv.eq_symm_apply, Adjunction.homEquiv_counit]
  rfl

/-- The adjoint transpose along `g` of the finite Cartier closed exchange is the direct image of
the constant direct-image map along `gD`, followed by the composition comparisons of direct
images. -/
theorem geoCartierExchange_homEquiv {D D' Z Z' : Scheme.{u}}
    (i : D ⟶ Z) (i' : D' ⟶ Z') (g : Z' ⟶ Z) (gD : D' ⟶ D) (sq : CommSq gD i' i g) :
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) g).homEquiv
        ((lowerStar (ModuleCat.{u + 1} A) i).obj (geoCartierConstant A D))
        ((lowerStar (ModuleCat.{u + 1} A) i').obj (geoCartierConstant A D'))
        (geoCartierExchange A i i' g gD sq) =
      (lowerStar (ModuleCat.{u + 1} A) i).map (geoCartierConstantDirectImageMap A gD) ≫
        (lowerStarComp (ModuleCat.{u + 1} A) gD i).hom.app (geoCartierConstant A D') ≫
        (lowerStarCongr (ModuleCat.{u + 1} A) sq.w.symm.symm).hom.app
          (geoCartierConstant A D') ≫
        (lowerStarComp (ModuleCat.{u + 1} A) i' g).inv.app (geoCartierConstant A D') := by
  have h1 := homEquiv_homEquiv_square
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) g)
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) i')
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) i)
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) gD)
    (geoCartierPullbackSquare A i i' g gD sq)
    (M := geoCartierConstant A D) (N := geoCartierConstant A D')
    (Scheme.proEtaleConstantInverseImageMap gD (ModuleCat.{u + 1} A) (ModuleCat.of A A))
  rw [constantInverseImageMap_homEquiv_module A, conjugateEquiv_geoCartierPullbackSquare_app] at h1
  rw [geoCartierExchange_eq]
  exact h1

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
