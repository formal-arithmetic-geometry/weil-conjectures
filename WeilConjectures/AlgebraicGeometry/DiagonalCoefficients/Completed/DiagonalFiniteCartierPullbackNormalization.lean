/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.DiagonalIntegralBoundaryPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientSourcePullback
public import WeilConjectures.AlgebraicGeometry.Cartier.CartierReductionPullback
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalFiniteCartierExchangeTranspose
import all WeilConjectures.AlgebraicGeometry.Supported.SupportedIntegralGeneratorSections

/-! # The finite Cartier closed exchange preserves the integral generators

Let `A` be a commutative ring. The closed exchange `geoCartierExchange` of the diagonal square
preserves the integral generators of the supported constants, compared through the integral
source pullback `diagonalBoundarySource` (`geoCartierExchange_diagonal_generator`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u

open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

/-- The constant direct-image map, after the sheafification map of the constant presheaf, is the
sheafification map of the constant presheaf on the source, read through base change. -/
theorem toSheafify_comp_constantDirectImageMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (D : Type (u + 2)) [Category.{u + 1} D]
    [HasWeakSheafify (Scheme.ProEt.topology Y) D] [HasWeakSheafify (Scheme.ProEt.topology X) D]
    (M : D) :
    toSheafify (Scheme.ProEt.topology Y) ((Functor.const Y.ProEtᵒᵖ).obj M) ≫
        (Scheme.proEtaleConstantDirectImageMap f D M).hom =
      Functor.whiskerLeft (Scheme.proEtaleBaseChange f).op
        (toSheafify (Scheme.ProEt.topology X) ((Functor.const X.ProEtᵒᵖ).obj M)) := by
  have h := Equiv.apply_symm_apply ((sheafificationAdjunction (Scheme.ProEt.topology Y) D).homEquiv
    ((Functor.const Y.ProEtᵒᵖ).obj M)
      ((Scheme.proEtaleSheafDirectImage f D).obj
        ((constantSheaf (Scheme.ProEt.topology X) D).obj M)))
    (Functor.whiskerLeft (Scheme.proEtaleBaseChange f).op
      (toSheafify (Scheme.ProEt.topology X) ((Functor.const X.ProEtᵒᵖ).obj M)))
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- A chase through three natural transformations `α : Fw ⋙ I ⟶ G₁`, `β : G₁ ⟶ G₂` and
`δ : G₂ ⟶ J ⋙ Ff`. -/
theorem naturality_chase {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂] [Category D₁]
    [Category D₂] {I : C₁ ⥤ D₁} {Fw : C₂ ⥤ C₁} {J : C₂ ⥤ D₂} {Ff : D₂ ⥤ D₁} {G₁ G₂ : C₂ ⥤ D₁}
    (α : Fw ⋙ I ⟶ G₁) (β : G₁ ⟶ G₂) (δ : G₂ ⟶ J ⋙ Ff) {U : D₁} {O N : C₂}
    (x : U ⟶ I.obj (Fw.obj O)) (c : O ⟶ N) :
    x ≫ I.map (Fw.map c) ≫ α.app N ≫ β.app N ≫ δ.app N =
      x ≫ α.app O ≫ β.app O ≫ δ.app O ≫ Ff.map (J.map c) := by
  have hα := α.naturality c
  have hδ := δ.naturality c
  simp only [Functor.comp_map] at hα hδ
  rw [reassoc_of% hα, β.naturality_assoc, hδ]

variable (A : Type (u + 1)) [CommRing A]

/-- Forgetting the scalars commutes with direct images of maps. -/
theorem cartierForget_map_lowerStar_map {Z Y : Scheme.{u}} (f : Z ⟶ Y)
    {M N : Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} A)} (φ : M ⟶ N) :
    (cartierForget A Y).map ((lowerStar (ModuleCat.{u + 1} A) f).map φ) =
      (lowerStar Ab.{u + 1} f).map ((cartierForget A Z).map φ) :=
  rfl

/-- Forgetting the scalars of the composition isomorphism of direct images of sheaves of
`A`-modules gives the composition isomorphism of direct images of abelian sheaves. -/
theorem cartierForget_map_lowerStarComp_hom_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (f' : Y ⟶ Z)
    (M : Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} A)) :
    (cartierForget A Z).map ((lowerStarComp (ModuleCat.{u + 1} A) f f').hom.app M) =
      (lowerStarComp Ab.{u + 1} f f').hom.app ((cartierForget A X).obj M) :=
  rfl

/-- Forgetting the scalars of the inverse composition isomorphism of direct images of sheaves of
`A`-modules gives the inverse composition isomorphism of direct images of abelian sheaves. -/
theorem cartierForget_map_lowerStarComp_inv_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (f' : Y ⟶ Z)
    (M : Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} A)) :
    (cartierForget A Z).map ((lowerStarComp (ModuleCat.{u + 1} A) f f').inv.app M) =
      (lowerStarComp Ab.{u + 1} f f').inv.app ((cartierForget A X).obj M) :=
  rfl

/-- Forgetting the scalars of the congruence isomorphism of direct images of sheaves of
`A`-modules gives the congruence isomorphism of direct images of abelian sheaves. -/
theorem cartierForget_map_lowerStarCongr_hom_app {Z Y : Scheme.{u}} {f f' : Z ⟶ Y} (p : f = f')
    (M : Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} A)) :
    (cartierForget A Y).map ((lowerStarCongr (ModuleCat.{u + 1} A) p).hom.app M) =
      (lowerStarCongr Ab.{u + 1} p).hom.app ((cartierForget A Z).obj M) := by
  subst p
  rfl

/-- The constant generator `1 ↦ 1` of the constant `A`-modules, out of the integral constants. -/
private def integralConstantGenerator (X : Scheme.{u}) :
    IntegralSourceExchange.integralConstant X ⟶ (cartierForget A X).obj (geoCartierConstant A X) :=
  constantGenerator A X

/-- The supported integral generator is the direct image of the constant generator. -/
private theorem cartierProIntegralGenerator_eq {X Z : Scheme.{u}} (i : X ⟶ Z)
    [IsClosedImmersion i] :
    cartierProIntegralGenerator A i =
      (lowerStar Ab.{u + 1} i).map (integralConstantGenerator A X) :=
  supportedGenerator_eq A i

/-- The constant generator `1 ↦ 1` commutes with the constant direct-image maps. -/
private theorem integralConstantGenerator_directImage {D D' : Scheme.{u}} (w : D' ⟶ D) :
    integralConstantGenerator A D ≫
        (cartierForget A D).map (geoCartierConstantDirectImageMap A w) =
      integralConstantDirectImageMap w ≫
        (lowerStar Ab.{u + 1} w).map (integralConstantGenerator A D') := by
  apply ((sheafificationAdjunction (Scheme.ProEt.topology D) Ab.{u + 1}).homEquiv
    ((Functor.const D.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext V n
  obtain ⟨m⟩ := n
  have hL := constantGenerator_spec A D V m
  have hR := constantGenerator_spec A D' (op ((Scheme.proEtaleBaseChange w).obj V.unop)) m
  have h₁ := ConcreteCategory.congr_hom (congr_app (toSheafify_comp_constantDirectImageMap w
    Ab.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ))) V) (ULift.up m)
  have h₂ := ConcreteCategory.congr_hom (congr_app (toSheafify_comp_constantDirectImageMap w
    (ModuleCat.{u + 1} A) (ModuleCat.of A A)) V) (m : A)
  refine Eq.trans (b := (toSheafify (Scheme.ProEt.topology D')
    ((Functor.const D'.ProEtᵒᵖ).obj (ModuleCat.of A A))).app
      (op ((Scheme.proEtaleBaseChange w).obj V.unop)) (m : A)) ?_ ?_
  · exact (congrArg (fun x ↦ ((geoCartierConstantDirectImageMap A w).hom.app V) x) hL).trans h₂
  · exact hR.symm.trans (congrArg (fun x ↦ (integralConstantGenerator A D').hom.app _ x) h₁).symm

/-- The closed exchange of the diagonal square preserves the integral generators: its adjoint
transpose, after the generator on `W`, is the adjoint transpose of the integral source pullback
followed by the generator on `W'`. -/
theorem geoCartierExchange_diagonal_generator (A : Type (u + 1)) [CommRing A]
    {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (geometry : BaseSquares g) :
    cartierProIntegralGenerator A (diagonalImmersion Y) ≫
        (cartierForget A (diagonalSurface Y)).map
          (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) (baseW g)).homEquiv _ _)
            (geoCartierExchange A (diagonalImmersion Y) (diagonalImmersion Y') (baseW g)
              (baseP g) ⟨geometry.diagonal_square.symm⟩)) =
      ((upperStarLowerStarAdjunction Ab.{u + 1} (baseW g)).homEquiv _ _)
          (diagonalBoundarySource (baseW g) (baseP g) ⟨geometry.diagonal_square.symm⟩) ≫
        (lowerStar Ab.{u + 1} (baseW g)).map
          (cartierProIntegralGenerator A (diagonalImmersion Y')) := by
  rw [cartierProIntegralGenerator_eq, cartierProIntegralGenerator_eq,
    IntegralSourceExchange.diagonalBoundarySource_exchange, integralExchange_homEquiv,
    geoCartierExchange_homEquiv]
  simp only [Functor.map_comp, Category.assoc]
  rw [cartierForget_map_lowerStar_map, cartierForget_map_lowerStarComp_hom_app,
    cartierForget_map_lowerStarCongr_hom_app, cartierForget_map_lowerStarComp_inv_app,
    ← Functor.map_comp_assoc,
    integralConstantGenerator_directImage, Functor.map_comp_assoc]
  exact naturality_chase _ _ _ _ _

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
