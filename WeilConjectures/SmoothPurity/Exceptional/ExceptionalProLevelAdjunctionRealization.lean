/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProSupportRealization
public import WeilConjectures.Algebra.Homology.OpenTensorNormalization.ExactDerivedAdjunctionSupplement
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalProSupportRealization

/-!
# Realization of the level inverse images and of the level adjunctions

For a morphism `g : T ⟶ S` and a pro-étale ordinary image of `g`, the level-`n` derived inverse
image of a coefficient derived image is compared, through the finite pro-étale realizations `ρ`,
with the exact derived inverse image `D(g^*)` of pro-étale sheaves of
`ULift (𝒪_E/ϖⁿ⁺¹)`-modules. For a pro-étale compact-support construction `P` over a
compactification `c = (X ⟶[i] Z ⟶[g] Y)`, the level realizations of the open extension and of
the proper direct image are compatible with the level adjunctions of `P` and the adjunctions
`D(i_!) ⊣ D(i^*)` and `D(g^*) ⊣ Rg_*`.

## Main definitions

* `integralExceptionalProLevelInverse`: the derived inverse-image realization
  `D.inverse ⋙ Dρ_T ≅ Dρ_S ⋙ D(g^*)`, fixed on every cochain representative by
  `integralExceptionalProInverse`.

## Main statements

* `integralExceptionalProLevelProper_counit`: `integralExceptionalProLevelProper` is compatible
  with the counits.
* `integralExceptionalProLevelOpen_unit`: `integralExceptionalProLevelOpen` is compatible with
  the units.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SheafOfModules
namespace WeilConjectures
open ProSupportRealization

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- The derived inverse-image realization `D.inverse ⋙ Dρ_T ≅ Dρ_S ⋙ D(g^*)` exists and is
unique subject to being induced by `integralExceptionalProInverse` on every cochain
representative. -/
theorem integralExceptionalProLevelInverse_existsUnique {T S : Scheme.{u}} (g : T ⟶ S)
    (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g) (n : ℕ)
    (D : CoefficientDerivedImage ((P.lift n).modules) (P.right n) (P.levelAdj n)) :
    ∃! e : D.inverse ⋙ (integralExceptionalProRealization l E T n).mapDerivedCategory ≅
      (integralExceptionalProRealization l E S n).mapDerivedCategory ⋙
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory,
      ∀ J, e.hom.app (DerivedCategory.Q.obj J) ≫
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
          ((integralExceptionalProRealization l E S n).mapDerivedCategoryFactors.hom.app J) ≫
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g
          ).mapDerivedCategoryFactors.hom.app
          (((integralExceptionalProRealization l E S n).mapHomologicalComplex (.up ℤ)).obj J) =
      (integralExceptionalProRealization l E T n).mapDerivedCategory.map
          (D.inverseFactors.hom.app J) ≫
        (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.app
          ((((P.lift n).modules).mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (integralExceptionalProInverse l E g P n).inv (.up ℤ)).app J) :=
  exactSquare ((P.lift n).modules) (integralExceptionalProRealization l E S n)
    (integralExceptionalProRealization l E T n)
    (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g)
    D.inverse (integralExceptionalProRealization l E S n).mapDerivedCategory
    (integralExceptionalProRealization l E T n).mapDerivedCategory
    (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory
    (integralExceptionalProRealization l E S n).mapDerivedCategoryFactors
    (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors
    (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategoryFactors
    D.inverseFactors (integralExceptionalProInverse l E g P n).symm

/-- The derived inverse-image realization `D.inverse ⋙ Dρ_T ≅ Dρ_S ⋙ D(g^*)`, fixed on every
cochain representative by `integralExceptionalProInverse`. -/
def integralExceptionalProLevelInverse {T S : Scheme.{u}} (g : T ⟶ S)
    (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g) (n : ℕ)
    (D : CoefficientDerivedImage ((P.lift n).modules) (P.right n) (P.levelAdj n)) :
    D.inverse ⋙ (integralExceptionalProRealization l E T n).mapDerivedCategory ≅
      (integralExceptionalProRealization l E S n).mapDerivedCategory ⋙
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory :=
  (integralExceptionalProLevelInverse_existsUnique l E g P n D).exists.choose

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)
  {PX : ExceptionalProEvaluation X (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PY : ExceptionalProEvaluation Y (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PZ : ExceptionalProEvaluation c.Z (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  (P : ExceptionalProCompactSupport (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) c PX PY PZ)

/-- The derived proper direct-image realization is compatible with the counits: the inverse-image
realization at `(P.properDerived.level n).direct V`, followed by `D(g^*)` of
`integralExceptionalProLevelProper` and the counit of `D(g^*) ⊣ Rg_*`, is the realization of the
level counit at `V`. -/
theorem integralExceptionalProLevelProper_counit (n : ℕ)
    (V : DerivedCategory (coefficientLevelModules (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n)) :
    (integralExceptionalProLevelInverse l E c.g P.val.properImage n
        (P.val.properDerived.level n)).hom.app ((P.val.properDerived.level n).direct.obj V) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategory.map
        ((integralExceptionalProLevelProper l E c P n).hom.app V) ≫
      (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g
        ).mapDerivedCategoryRightDerivedAdjunction.counit.app
        ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.obj V) =
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
      ((P.val.properDerived.level n).adjunction.counit.app V) := by
  sorry

/-- The derived open-extension realization is compatible with the units: the unit of
`D(i_!) ⊣ D(i^*)` at the realization of `V`, followed by `D(i^*)` of the inverse of
`integralExceptionalProLevelOpen`, is the realization of the level open unit at `V` followed by
the inverse-image realization. -/
theorem integralExceptionalProLevelOpen_unit (n : ℕ)
    (V : DerivedCategory (coefficientLevelModules (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n)) :
    (SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit.app
        ((integralExceptionalProRealization l E X n).mapDerivedCategory.obj V) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
        ((integralExceptionalProLevelOpen l E c P n).inv.app V) =
    (integralExceptionalProRealization l E X n).mapDerivedCategory.map
        ((P.val.levelDerivedOpenAdjunction n).unit.app V) ≫
      (integralExceptionalProLevelInverse l E c.i P.val.openImage n
        (P.val.openDerived.level n)).hom.app ((P.val.levelDerivedOpen n).obj V) := by
  sorry

end WeilConjectures
