/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.IntegralSourceExchange.DiagonalIntegralSourceExchange
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.CoherenceLegacy

/-! # The adjoint transpose of the integral boundary source

Let `i : D ⟶ Z`, `i' : D' ⟶ Z'`, `g : Z' ⟶ Z` and `w : D' ⟶ D` form a commutative square. The
adjoint transpose along `g` of the abelian closed exchange `integralExchange` on integral
constants is the direct image along `i` of the constant direct-image map along `w`, followed by
the composition comparisons of direct images. For the diagonal of the projective line, the
constant direct-image map is the unit of the lax monoidal structure of the direct image.

## Implementation details

`integralExchange_homEquiv` is stated with the objects `integralConstant` and the direct images
`lowerStar` in which `integralExchange` is defined, through `integralConstantDirectImageMap`;
stating it with the unfolded objects of `Scheme.proEtaleConstantDirectImageMap` makes the kernel
check of its proof very expensive.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients
open IntegralSourceExchange

/-- The adjoint transpose of a map out of the source of a conjugated isomorphism of left
adjoints is the transpose for the other adjunction followed by the conjugate. -/
theorem homEquiv_comp_conjugateEquiv {C D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (θ : L₂ ⟶ L₁)
    {X : C} {Y : D} (φ : L₁.obj X ⟶ Y) :
    adj₂.homEquiv _ _ (θ.app X ≫ φ) =
      adj₁.homEquiv _ _ φ ≫ (conjugateEquiv adj₁ adj₂ θ).app Y := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv adj₁ adj₂ θ X, Category.assoc, Category.assoc]
  congr 1
  exact ((conjugateEquiv adj₁ adj₂ θ).naturality φ).symm

/-- The adjoint transpose of the counit followed by a map is the direct image of the map. -/
theorem homEquiv_counit_comp {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X Y : D} (φ : X ⟶ Y) :
    adj.homEquiv _ _ (adj.counit.app X ≫ φ) = R.map φ := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    Adjunction.right_triangle_components, Category.id_comp]

/-- The double adjoint transpose of the exchange of a square of adjunctions, applied to a map
out of the image of a counit, is the direct image of the transpose of the map followed by the
conjugate of the square. -/
theorem homEquiv_homEquiv_square {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D] {Lg : A ⥤ B} {Rg : B ⥤ A} {Li' : B ⥤ D} {Ri' : D ⥤ B} {Li : A ⥤ C}
    {Ri : C ⥤ A} {Lw : C ⥤ D} {Rw : D ⥤ C} (adjg : Lg ⊣ Rg) (adji' : Li' ⊣ Ri')
    (adji : Li ⊣ Ri) (adjw : Lw ⊣ Rw) (θ : Lg ⋙ Li' ≅ Li ⋙ Lw) {M : C} {N : D}
    (ψ : Lw.obj M ⟶ N) :
    adjg.homEquiv _ _ (adji'.homEquiv _ _
        (θ.hom.app (Ri.obj M) ≫ Lw.map (adji.counit.app M) ≫ ψ)) =
      Ri.map (adjw.homEquiv _ _ ψ) ≫
        (conjugateEquiv (adji.comp adjw) (adjg.comp adji') θ.hom).app N := by
  have e : adjg.homEquiv _ _ (adji'.homEquiv _ _
      (θ.hom.app (Ri.obj M) ≫ Lw.map (adji.counit.app M) ≫ ψ)) =
      (adjg.comp adji').homEquiv _ _
        (θ.hom.app (Ri.obj M) ≫ Lw.map (adji.counit.app M) ≫ ψ) := by
    simp [Adjunction.comp_homEquiv]
  have h2 : (adji.comp adjw).homEquiv _ _ (Lw.map (adji.counit.app M) ≫ ψ) =
      Ri.map (adjw.homEquiv _ _ ψ) := by
    simp only [Adjunction.comp_homEquiv]
    erw [Equiv.trans_apply]
    erw [adjw.homEquiv_naturality_left]
    rw [homEquiv_counit_comp]
    rfl
  rw [e, homEquiv_comp_conjugateEquiv, h2]

/-- The inverse of the congruence isomorphism of direct images is the congruence isomorphism of
the reversed equation. -/
theorem lowerStarCongr_inv_eq {Z Y : Scheme.{u}} {g g' : Z ⟶ Y} (p : g = g') :
    (lowerStarCongr Ab.{u + 1} p).inv = (lowerStarCongr Ab.{u + 1} p.symm).hom := by
  subst p
  rfl


/-- The conjugate of the composition comparison of a commutative square of inverse images of
abelian sheaves is the corresponding comparison of direct images. -/
theorem conjugateEquiv_upperStarSquare_app_ab
    {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {hX : X' ⟶ X} {hS : S' ⟶ S}
    (h : f' ≫ hS = hX ≫ f) (M : Sheaf (Scheme.ProEt.topology X') Ab.{u + 1}) :
    (conjugateEquiv ((upperStarLowerStarAdjunction Ab.{u + 1} f).comp
          (upperStarLowerStarAdjunction Ab.{u + 1} hX))
        ((upperStarLowerStarAdjunction Ab.{u + 1} hS).comp
          (upperStarLowerStarAdjunction Ab.{u + 1} f'))
        ((upperStarComp Ab.{u + 1} f' hS).symm ≪≫ upperStarCongr Ab.{u + 1} h ≪≫
          upperStarComp Ab.{u + 1} hX f).hom).app M =
      (lowerStarComp Ab.{u + 1} hX f).hom.app M ≫
        (lowerStarCongr Ab.{u + 1} h.symm).hom.app M ≫
        (lowerStarComp Ab.{u + 1} f' hS).inv.app M := by
  have h₁ : conjugateEquiv ((upperStarLowerStarAdjunction Ab.{u + 1} f).comp
        (upperStarLowerStarAdjunction Ab.{u + 1} hX))
      (upperStarLowerStarAdjunction Ab.{u + 1} (hX ≫ f))
      (upperStarComp Ab.{u + 1} hX f).hom = (lowerStarComp Ab.{u + 1} hX f).hom :=
    congrArg Iso.hom (conjugateIsoEquiv_upperStarComp Ab.{u + 1} hX f)
  have h₂ : conjugateEquiv (upperStarLowerStarAdjunction Ab.{u + 1} (hX ≫ f))
      (upperStarLowerStarAdjunction Ab.{u + 1} (f' ≫ hS))
      (upperStarCongr Ab.{u + 1} h).hom = (lowerStarCongr Ab.{u + 1} h.symm).hom :=
    (congrArg Iso.hom (conjugateIsoEquiv_upperStarCongr Ab.{u + 1} h)).trans
      (lowerStarCongr_inv_eq h)
  have h₃ : conjugateEquiv (upperStarLowerStarAdjunction Ab.{u + 1} (f' ≫ hS))
      ((upperStarLowerStarAdjunction Ab.{u + 1} hS).comp
        (upperStarLowerStarAdjunction Ab.{u + 1} f'))
      (upperStarComp Ab.{u + 1} f' hS).inv = (lowerStarComp Ab.{u + 1} f' hS).inv :=
    congrArg Iso.inv (conjugateIsoEquiv_upperStarComp Ab.{u + 1} f' hS)
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    ← conjugateEquiv_comp _ (upperStarLowerStarAdjunction Ab.{u + 1} (f' ≫ hS)),
    ← conjugateEquiv_comp _ (upperStarLowerStarAdjunction Ab.{u + 1} (hX ≫ f)),
    h₁, h₂, h₃]
  rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc]

/-- The canonical inverse-image square of integral constants is the composite of the
composition comparisons of inverse images. -/
theorem integralSquare_eq {D D' Z Z' : Scheme.{u}}
    (i : D ⟶ Z) (i' : D' ⟶ Z') (g : Z' ⟶ Z) (w : D' ⟶ D) (sq : CommSq w i' i g) :
    integralSquare i i' g w sq = (upperStarComp Ab.{u + 1} i' g).symm ≪≫
      upperStarCongr Ab.{u + 1} sq.w.symm ≪≫ upperStarComp Ab.{u + 1} w i := rfl

/-- The constant direct-image map of the integral constants along `w`. -/
def integralConstantDirectImageMap {D D' : Scheme.{u}} (w : D' ⟶ D) :
    integralConstant D ⟶ (lowerStar Ab.{u + 1} w).obj (integralConstant D') :=
  Scheme.proEtaleConstantDirectImageMap w Ab.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ))

/-- The adjoint transpose of the constant inverse-image map is the constant direct-image map. -/
theorem constantInverseImageMap_homEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (upperStarLowerStarAdjunction Ab.{u + 1} f).homEquiv _ _
      (Scheme.proEtaleConstantInverseImageMap f Ab.{u + 1}
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))) =
      Scheme.proEtaleConstantDirectImageMap f Ab.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ)) := by
  have hs : Scheme.proEtaleConstantInverseImageMap f Ab.{u + 1}
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)) =
      ((upperStarLowerStarAdjunction Ab.{u + 1} f).homEquiv _ _).symm
        (Scheme.proEtaleConstantDirectImageMap f Ab.{u + 1}
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) := by
    rw [Adjunction.homEquiv_counit]
    rfl
  rw [hs, Equiv.apply_symm_apply]

/-- The abelian closed exchange on integral constants, unfolded. -/
theorem integralExchange_eq {D D' Z Z' : Scheme.{u}}
    (i : D ⟶ Z) (i' : D' ⟶ Z') (g : Z' ⟶ Z) (w : D' ⟶ D) (sq : CommSq w i' i g) :
    integralExchange i i' g w sq = (upperStarLowerStarAdjunction Ab.{u + 1} i').homEquiv _ _
        ((integralSquare i i' g w sq).hom.app ((lowerStar Ab.{u + 1} i).obj (integralConstant D)) ≫
          (upperStar Ab.{u + 1} w).map
            ((upperStarLowerStarAdjunction Ab.{u + 1} i).counit.app (integralConstant D)) ≫
          Scheme.proEtaleConstantInverseImageMap w Ab.{u + 1}
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))) := rfl


/-- The double adjoint transpose of the unfolded abelian closed exchange. -/
theorem integralExchange_homEquiv_conjugate {D D' Z Z' : Scheme.{u}}
    (i : D ⟶ Z) (i' : D' ⟶ Z') (g : Z' ⟶ Z) (w : D' ⟶ D) (sq : CommSq w i' i g) :
    (upperStarLowerStarAdjunction Ab.{u + 1} g).homEquiv _ _
      ((upperStarLowerStarAdjunction Ab.{u + 1} i').homEquiv _ _
        ((integralSquare i i' g w sq).hom.app ((lowerStar Ab.{u + 1} i).obj (integralConstant D)) ≫
          (upperStar Ab.{u + 1} w).map
            ((upperStarLowerStarAdjunction Ab.{u + 1} i).counit.app (integralConstant D)) ≫
          Scheme.proEtaleConstantInverseImageMap w Ab.{u + 1}
            (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) =
      (lowerStar Ab.{u + 1} i).map ((upperStarLowerStarAdjunction Ab.{u + 1} w).homEquiv _ _
          (Scheme.proEtaleConstantInverseImageMap w Ab.{u + 1}
            (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) ≫
        (conjugateEquiv ((upperStarLowerStarAdjunction Ab.{u + 1} i).comp
          (upperStarLowerStarAdjunction Ab.{u + 1} w))
          ((upperStarLowerStarAdjunction Ab.{u + 1} g).comp
            (upperStarLowerStarAdjunction Ab.{u + 1} i'))
          (integralSquare i i' g w sq).hom).app (integralConstant D') :=
  homEquiv_homEquiv_square (upperStarLowerStarAdjunction Ab.{u + 1} g)
    (upperStarLowerStarAdjunction Ab.{u + 1} i') (upperStarLowerStarAdjunction Ab.{u + 1} i)
    (upperStarLowerStarAdjunction Ab.{u + 1} w) (integralSquare i i' g w sq)
    (M := integralConstant D) (N := integralConstant D')
    (Scheme.proEtaleConstantInverseImageMap w Ab.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ)))


/-- The conjugate of the canonical inverse-image square of integral constants is the composite of
the composition comparisons of direct images. -/
theorem conjugateEquiv_integralSquare_app {D D' Z Z' : Scheme.{u}}
    (i : D ⟶ Z) (i' : D' ⟶ Z') (g : Z' ⟶ Z) (w : D' ⟶ D) (sq : CommSq w i' i g)
    (M : Sheaf (Scheme.ProEt.topology D') Ab.{u + 1}) :
    (conjugateEquiv ((upperStarLowerStarAdjunction Ab.{u + 1} i).comp
        (upperStarLowerStarAdjunction Ab.{u + 1} w))
        ((upperStarLowerStarAdjunction Ab.{u + 1} g).comp
          (upperStarLowerStarAdjunction Ab.{u + 1} i'))
        (integralSquare i i' g w sq).hom).app M =
      (lowerStarComp Ab.{u + 1} w i).hom.app M ≫
        (lowerStarCongr Ab.{u + 1} sq.w.symm.symm).hom.app M ≫
        (lowerStarComp Ab.{u + 1} i' g).inv.app M := by
  rw [integralSquare_eq]
  exact conjugateEquiv_upperStarSquare_app_ab sq.w.symm M

/-- The adjoint transpose along `g` of the abelian closed exchange on integral constants is the
direct image of the constant direct-image map along `w`, followed by the composition comparisons
of direct images. -/
theorem integralExchange_homEquiv {D D' Z Z' : Scheme.{u}}
    (i : D ⟶ Z) (i' : D' ⟶ Z') (g : Z' ⟶ Z) (w : D' ⟶ D) (sq : CommSq w i' i g) :
    (upperStarLowerStarAdjunction Ab.{u + 1} g).homEquiv ((lowerStar Ab.{u + 1} i).obj
        (integralConstant D)) ((lowerStar Ab.{u + 1} i').obj (integralConstant D'))
        (integralExchange i i' g w sq) =
      (lowerStar Ab.{u + 1} i).map (integralConstantDirectImageMap w) ≫
        (lowerStarComp Ab.{u + 1} w i).hom.app (integralConstant D') ≫
        (lowerStarCongr Ab.{u + 1} sq.w.symm.symm).hom.app (integralConstant D') ≫
        (lowerStarComp Ab.{u + 1} i' g).inv.app (integralConstant D') := by
  rw [integralExchange_eq, integralExchange_homEquiv_conjugate, constantInverseImageMap_homEquiv,
    conjugateEquiv_integralSquare_app]
  rfl

/-- The congruence isomorphism of direct images does not depend on the proof. -/
theorem lowerStarCongr_hom_eq {Z Y : Scheme.{u}} {g g' : Z ⟶ Y} (p q : g = g') :
    (lowerStarCongr Ab.{u + 1} p).hom = (lowerStarCongr Ab.{u + 1} q).hom :=
  rfl

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
