/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Supported.SupportedIntegralGeneratorSections
public import WeilConjectures.SixFunctors.Regular.RegularQuotientDirectImageScalar
import all WeilConjectures.AlgebraicGeometry.Supported.SupportedIntegralGeneratorSections
import all WeilConjectures.AlgebraicGeometry.SupportedDerivedUnitForget

/-!
# The pro-etale supported integral unit

For a closed immersion `i : D ⟶ Z`, the etale supported integral unit `ℤ_Z ⟶ i_* ℤ_D`,
transported to the pro-etale site through the comparison `ν^*` and the canonical
identifications of `ν^*` of constant sheaves, is the pro-etale direct-image map of the
constant sheaf `ℤ`.

## Main statements

* `AlgebraicGeometry.ProEtale.supportedIntegralUnit_comparison`: the transported supported
  integral unit is `Scheme.proEtaleConstantDirectImageMap i`.

## References

* [Stacks, Tag 0H7J](https://stacks.math.columbia.edu/tag/0H7J)
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale

/-- On the constant section `n` over any etale object, the comparison unit followed by the
integral constant comparison gives the constant section `n` of the pro-etale sheaf. -/
private theorem integralComparison_constant_app (X : Scheme.{u}) (V : X.Etale) (n : ℤ) :
    ((comparisonAdjunction AddCommGrpCat.{u + 1} X).unit.app
        (Etale.supportedIntegralConstant X) ≫
      (comparisonLowerStar AddCommGrpCat.{u + 1} X).map
        (cartierIntegralConstantComparisonIso X).hom).hom.app (op V)
      ((toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app (op V) (ULift.up n)) =
    (toSheafify (Scheme.ProEt.topology X) ((Functor.const X.ProEtᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app (op ((Scheme.toProEt X).obj V))
        (ULift.up n) := by
  let t := (Scheme.Etale.isTerminalMkId X).from V
  have h1 := ConcreteCategory.congr_hom ((toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).naturality t.op)
      (ULift.up n)
  have h2 := ConcreteCategory.congr_hom ((toSheafify (Scheme.ProEt.topology X)
    ((Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).naturality
      ((Scheme.toProEt X).map t).op) (ULift.up n)
  simp only [ConcreteCategory.comp_apply, Functor.const_obj_map] at h1 h2
  have h3 := ConcreteCategory.congr_hom
    (((comparisonAdjunction AddCommGrpCat.{u + 1} X).unit.app
        (Etale.supportedIntegralConstant X) ≫
      (comparisonLowerStar AddCommGrpCat.{u + 1} X).map
        (cartierIntegralConstantComparisonIso X).hom).hom.naturality t.op)
    ((toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app (op (Scheme.Etale.mk (𝟙 X))) (ULift.up n))
  simp only [ConcreteCategory.comp_apply] at h3
  exact (congrArg _ h1).trans (h3.trans
    ((congrArg _ (integralComparison_constant X n)).trans h2.symm))

/-- The supported integral unit of a closed immersion, transported to the pro-etale site,
is the direct-image map of the constant sheaf `ℤ`. -/
theorem supportedIntegralUnit_comparison {D Z : Scheme.{u}} (i : D ⟶ Z)
    [IsClosedImmersion i] :
    (cartierIntegralConstantComparisonIso Z).inv ≫
      (comparisonUpperStar AddCommGrpCat.{u + 1} Z).map (Etale.supportedIntegralUnit i) ≫
      (cartierIntegralSourceIso i).hom =
    Scheme.proEtaleConstantDirectImageMap i AddCommGrpCat.{u + 1}
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)) := by
  rw [← cancel_epi (cartierIntegralConstantComparisonIso Z).hom, Iso.hom_inv_id_assoc]
  apply ((comparisonAdjunction AddCommGrpCat.{u + 1} Z).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
  have hs : (cartierIntegralSourceIso i).hom = cartierIntegralSourceComparison i := rfl
  rw [hs, integralSource_comparison_unit]
  apply ((constantSheafAdj Z.smallEtaleTopology AddCommGrpCat.{u + 1}
    (Scheme.Etale.isTerminalMkId Z)).homEquiv _ _).injective
  rw [constantSheafAdj_homEquiv_apply, constantSheafAdj_homEquiv_apply]
  ext ⟨n⟩
  have hint : Etale.supportedIntegralUnit i = Etale.integralUnitAux i := by
    unfold Etale.supportedIntegralUnit Etale.integralUnitAux
    rw [Adjunction.homEquiv_unit]
    rfl
  have hu := Etale.integral_unit_apply i (Scheme.Etale.mk (𝟙 Z)) (ULift.up n)
  rw [← hint] at hu
  have hR := ConcreteCategory.congr_hom
    (WeilConjectures.toSheafify_comp_proEtaleConstantDirectImageMap_app i AddCommGrpCat.{u + 1}
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)) (op (Scheme.ProEt.mk (𝟙 Z)))) (ULift.up n)
  have hinv : ((lowerStarCompComparisonLowerStarIso i AddCommGrpCat.{u + 1}).inv.app
      ((constantSheaf (Scheme.ProEt.topology D) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).hom.app (op (Scheme.Etale.mk (𝟙 Z))) =
      𝟙 _ := by
    change (𝟙 _ ≫ ((constantSheaf (Scheme.ProEt.topology D) AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))).obj.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  have hφ := integralComparison_constant_app D
    ((MorphismProperty.Over.pullback @Etale ⊤ i).obj (Scheme.Etale.mk (𝟙 Z))) n
  have hZ := integralComparison_constant Z n
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.map_comp,
    AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply, hinv] at hφ ⊢
  simp only [ConcreteCategory.comp_apply] at hR
  erw [hu, hφ, hZ, hR]
  rfl

end AlgebraicGeometry.ProEtale
