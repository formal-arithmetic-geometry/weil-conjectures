/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProSupportRealization
public import WeilConjectures.Algebra.Homology.OpenTensorNormalization.ExactDerivedAdjunctionSupplement
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalProSupportRealization
import WeilConjectures.CategoryTheory.ExactDerivedAdjunction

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

/-- The unit of the localized adjunction of exact functors on the image of a cochain complex. -/
private theorem exactDerivedAdjunction_unit_Q.{v, h}
    {C D : Type v} [Category.{h} C] [Category.{h} D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R] (a : L ⊣ R)
    (K : CochainComplex C ℤ) :
    (OpenTensorNormalization.exactDerivedAdjunction (F := L) (G := R) a).unit.app
        (DerivedCategory.Q.obj K) ≫
        R.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app K) ≫
        R.mapDerivedCategoryFactors.hom.app ((L.mapHomologicalComplex (.up ℤ)).obj K) =
      DerivedCategory.Q.map ((a.mapHomologicalComplex (.up ℤ)).unit.app K) := by
  unfold OpenTensorNormalization.exactDerivedAdjunction Adjunction.mapExactDerivedCategory
  rw [Adjunction.localization_unit_app]
  simp only [Iso.symm_hom, CatCommSq.iso, Category.assoc]
  rw [← R.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app]
  simp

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

/-- `integralExceptionalProLevelOpen` on the image of a cochain complex. -/
theorem integralExceptionalProLevelOpen_hom_app_Q (n : ℕ)
    (J : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (integralExceptionalProLevelOpen l E c P n).hom.app (DerivedCategory.Q.obj J) ≫
        (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
          ((integralExceptionalProRealization l E X n).mapDerivedCategoryFactors.hom.app J) ≫
        (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i
          ).mapDerivedCategoryFactors.hom.app
          (((integralExceptionalProRealization l E X n).mapHomologicalComplex (.up ℤ)).obj J) =
      (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
          ((P.val.levelOpenFactors n).hom.app J) ≫
        (integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app
          (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (integralExceptionalProOpen l E c P n).inv (.up ℤ)).app J) :=
  (integralExceptionalProLevelOpen_existsUnique l E c P n).exists.choose_spec J

/-- The diagram chase for the realization side of `integralExceptionalProLevelOpen_unit_Q`. -/
private theorem unitLeft_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ o₄ o₅ o₆ q₁ q₂ q₃ : C}
    {e : o₀ ⟶ o₁} {a : o₁ ⟶ o₂} {i : o₂ ⟶ o₃} {m : o₃ ⟶ o₄} {t₁ : o₄ ⟶ o₅} {t₂ : o₅ ⟶ o₆}
    {p : o₂ ⟶ q₁} {i' : q₁ ⟶ o₄} {q : o₁ ⟶ q₂} {r : q₂ ⟶ q₁} {s : q₁ ⟶ q₂} {w : q₂ ⟶ q₃}
    {z : q₃ ⟶ o₆} {y : o₀ ⟶ q₃}
    (n₁ : i ≫ m = p ≫ i') (n₂ : a ≫ p = q ≫ r) (n₃ : i' ≫ t₁ ≫ t₂ = s ≫ w ≫ z)
    (n₄ : r ≫ s = 𝟙 _) (n₅ : e ≫ q ≫ w = y) :
    e ≫ a ≫ i ≫ m ≫ t₁ ≫ t₂ = y ≫ z := by
  rw [reassoc_of% n₁, reassoc_of% n₂, n₃, reassoc_of% n₄, reassoc_of% n₅]

/-- The diagram chase for the open side of `integralExceptionalProLevelOpen_unit_Q`. -/
private theorem unitRight_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ o₄ o₅ o₆ q₁ q₂ q₃ : C}
    {e : o₀ ⟶ o₁} {η : o₁ ⟶ o₂} {a : o₂ ⟶ o₃} {b : o₃ ⟶ o₄} {c : o₄ ⟶ o₅} {d : o₅ ⟶ o₆}
    {η' : o₀ ⟶ q₁} {x : q₁ ⟶ o₂} {y : q₁ ⟶ q₂} {w : q₂ ⟶ o₅} {u : o₀ ⟶ q₃} {v : q₃ ⟶ q₂}
    {z : q₃ ⟶ o₆}
    (r₁ : e ≫ η = η' ≫ x) (r₂ : x ≫ a ≫ b ≫ c = y ≫ w) (r₃ : η' ≫ y = u ≫ v)
    (r₄ : v ≫ w ≫ d = z) :
    e ≫ η ≫ a ≫ b ≫ c ≫ d = u ≫ z := by
  rw [reassoc_of% r₁, reassoc_of% r₂, reassoc_of% r₃, r₄]

/-- The diagram chase extending `integralExceptionalProLevelOpen_unit_Q` along an isomorphism. -/
private theorem unitIso_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ q₁ q₂ q₃ q₄ : C}
    {x : o₀ ⟶ o₁} {s₁ : o₁ ⟶ o₂} {i₁ : o₂ ⟶ o₃} {s₀ : o₀ ⟶ q₁} {y : q₁ ⟶ o₂} {i₀ : q₁ ⟶ q₂}
    {z : q₂ ⟶ o₃} {l₀ : o₀ ⟶ q₃} {o₀' : q₃ ⟶ q₂} {w : q₃ ⟶ q₄} {o₁' : q₄ ⟶ o₃} {l₁ : o₁ ⟶ q₄}
    (a₁ : x ≫ s₁ = s₀ ≫ y) (a₂ : y ≫ i₁ = i₀ ≫ z) (h : s₀ ≫ i₀ = l₀ ≫ o₀')
    (b₂ : w ≫ o₁' = o₀' ≫ z) (b₁ : x ≫ l₁ = l₀ ≫ w) :
    x ≫ s₁ ≫ i₁ = x ≫ l₁ ≫ o₁' := by
  rw [reassoc_of% a₁, a₂, reassoc_of% h, ← b₂, reassoc_of% b₁]

/-- The level open realization on the image of a cochain complex, solved for its inverse. -/
private theorem integralExceptionalProLevelOpen_inv_Q (n : ℕ)
    (J : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (ProEtale.openImmersionLowerShriek
      (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
          ((integralExceptionalProRealization l E X n).mapDerivedCategoryFactors.inv.app J) ≫
            (integralExceptionalProLevelOpen l E c P n).inv.app (DerivedCategory.Q.obj J) ≫
      (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
        ((P.val.levelOpenFactors n).hom.app J) ≫
          (integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app
            (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J) =
    (ProEtale.openImmersionLowerShriek
      (ModuleCat.{u + 1}
        (ULift.{u + 1}
          (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategoryFactors.hom.app
            (((integralExceptionalProRealization l E X n).mapHomologicalComplex (.up ℤ)).obj J) ≫
              DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex (integralExceptionalProOpen l E c P n).hom
        (.up ℤ)).app J) := by
  have : Mono (DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex (integralExceptionalProOpen l E c P n).inv
        (.up ℤ)).app J)) :=
    inferInstanceAs (Mono (DerivedCategory.Q.mapIso
      ((NatIso.mapHomologicalComplex (integralExceptionalProOpen l E c P n)
        (.up ℤ)).app J).symm).hom)
  rw [← cancel_mono (DerivedCategory.Q.map
    ((NatTrans.mapHomologicalComplex (integralExceptionalProOpen l E c P n).inv (.up ℤ)).app J))]
  simp only [Category.assoc]
  rw [← integralExceptionalProLevelOpen_hom_app_Q l E c P n J, Iso.inv_hom_id_app_assoc,
    ←
      (ProEtale.openImmersionLowerShriek
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E
              (n + 1)))) c.i).mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app,
                CategoryTheory.Functor.map_id, Category.id_comp,
    ← Functor.map_comp, ← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, Iso.hom_inv_id,
    NatTrans.mapHomologicalComplex_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

/-- The open side of `integralExceptionalProLevelOpen_unit_Q`. -/
private theorem integralExceptionalProLevelOpen_unit_Q_open (n : ℕ)
    (J : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (integralExceptionalProRealization l E X n).mapDerivedCategoryFactors.inv.app J ≫
      (OpenTensorNormalization.exactDerivedAdjunction
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction
          (ModuleCat.{u + 1}
            (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit.app
              ((integralExceptionalProRealization l E X n).mapDerivedCategory.obj
                (DerivedCategory.Q.obj J)) ≫
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
              ((integralExceptionalProLevelOpen l E c P n).inv.app (DerivedCategory.Q.obj J)) ≫
                (ProEtale.upperStar
                  (ModuleCat.{u + 1}
                    (ULift.{u + 1}
                      (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
                        ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
                          ((P.val.levelOpenFactors n).hom.app J)) ≫
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
              ((integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app
                (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)) ≫
                  (ProEtale.upperStar
                    (ModuleCat.{u + 1}
                      (ULift.{u + 1}
                        (Padic.coefficientExtensionRing l E
                          (n + 1)))) c.i).mapDerivedCategoryFactors.hom.app
                            (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex
                              (.up ℤ)).obj
                                (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)) =
    DerivedCategory.Q.map
      (((ProEtale.openImmersionLowerShriekUpperStarAdjunction
        (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapHomologicalComplex
            (.up ℤ)).unit.app
              (((integralExceptionalProRealization l E X n).mapHomologicalComplex
                (.up ℤ)).obj J)) ≫
                  DerivedCategory.Q.map
                    (((ProEtale.upperStar
                      (ModuleCat.{u + 1}
                        (ULift.{u + 1}
                          (Padic.coefficientExtensionRing l E
                            (n + 1)))) c.i).mapHomologicalComplex (.up ℤ)).map
      ((NatTrans.mapHomologicalComplex (integralExceptionalProOpen l E c P n).hom
        (.up ℤ)).app J)) := by
  have r₁ : (integralExceptionalProRealization l E X n).mapDerivedCategoryFactors.inv.app J ≫
      (OpenTensorNormalization.exactDerivedAdjunction
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction
          (ModuleCat.{u + 1}
            (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit.app
              ((integralExceptionalProRealization l E X n).mapDerivedCategory.obj
                (DerivedCategory.Q.obj J)) =
      (OpenTensorNormalization.exactDerivedAdjunction
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction
          (ModuleCat.{u + 1}
            (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit.app
              (DerivedCategory.Q.obj
                (((integralExceptionalProRealization l E X n).mapHomologicalComplex
                  (.up ℤ)).obj J)) ≫
                    (ProEtale.upperStar
                      (ModuleCat.{u + 1}
                        (ULift.{u + 1}
                          (Padic.coefficientExtensionRing l E
                            (n + 1)))) c.i).mapDerivedCategory.map
                              ((ProEtale.openImmersionLowerShriek
                                (ModuleCat.{u + 1}
                                  (ULift.{u + 1}
                                    (Padic.coefficientExtensionRing l E
                                      (n + 1)))) c.i).mapDerivedCategory.map
                                        ((integralExceptionalProRealization l E X
                                          n).mapDerivedCategoryFactors.inv.app J)) :=
    (OpenTensorNormalization.exactDerivedAdjunction
      (ProEtale.openImmersionLowerShriekUpperStarAdjunction
        (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit.naturality _
  have r₂ :=
      congrArg
        (ProEtale.upperStar
          (ModuleCat.{u + 1}
            (ULift.{u + 1}
              (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
                (integralExceptionalProLevelOpen_inv_Q l E c P n J)
  simp only [Functor.map_comp] at r₂
  have hη :=
      exactDerivedAdjunction_unit_Q
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction
          (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)
            (((integralExceptionalProRealization l E X n).mapHomologicalComplex (.up ℤ)).obj J)
  have r₃ :
      (OpenTensorNormalization.exactDerivedAdjunction
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction
          (ModuleCat.{u + 1}
            (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit.app
              (DerivedCategory.Q.obj
                (((integralExceptionalProRealization l E X n).mapHomologicalComplex
                  (.up ℤ)).obj J)) ≫
                    (ProEtale.upperStar
                      (ModuleCat.{u + 1}
                        (ULift.{u + 1}
                          (Padic.coefficientExtensionRing l E
                            (n + 1)))) c.i).mapDerivedCategory.map
                              ((ProEtale.openImmersionLowerShriek
                                (ModuleCat.{u + 1}
                                  (ULift.{u + 1}
                                    (Padic.coefficientExtensionRing l E
                                      (n + 1)))) c.i).mapDerivedCategoryFactors.hom.app
                                        (((integralExceptionalProRealization l E X
                                          n).mapHomologicalComplex (.up ℤ)).obj J)) =
      DerivedCategory.Q.map
        (((ProEtale.openImmersionLowerShriekUpperStarAdjunction
          (ModuleCat.{u + 1}
            (ULift.{u + 1}
              (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapHomologicalComplex
                (.up ℤ)).unit.app
                  (((integralExceptionalProRealization l E X n).mapHomologicalComplex
                    (.up ℤ)).obj J)) ≫
                      (ProEtale.upperStar
                        (ModuleCat.{u + 1}
                          (ULift.{u + 1}
                            (Padic.coefficientExtensionRing l E
                              (n + 1)))) c.i).mapDerivedCategoryFactors.inv.app
                                (((ProEtale.openImmersionLowerShriek
                                  (ModuleCat.{u + 1}
                                    (ULift.{u + 1}
                                      (Padic.coefficientExtensionRing l E
                                        (n + 1)))) c.i).mapHomologicalComplex (.up ℤ)).obj
                                          (((integralExceptionalProRealization l E X
                                            n).mapHomologicalComplex (.up ℤ)).obj J)) :=
    (Iso.eq_comp_inv
      ((ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E
              (n + 1)))) c.i).mapDerivedCategoryFactors.app _)).2 ((Category.assoc _ _ _).trans hη)
  have r₄ :=
      (Iso.inv_comp_eq
        ((ProEtale.upperStar
          (ModuleCat.{u + 1}
            (ULift.{u + 1}
              (Padic.coefficientExtensionRing l E
                (n + 1)))) c.i).mapDerivedCategoryFactors.app _)).2
                  ((ProEtale.upperStar
                    (ModuleCat.{u + 1}
                      (ULift.{u + 1}
                        (Padic.coefficientExtensionRing l E
                          (n + 1)))) c.i).mapDerivedCategoryFactors.hom.naturality
      ((NatTrans.mapHomologicalComplex (integralExceptionalProOpen l E c P n).hom (.up ℤ)).app J))
  exact unitRight_chase r₁ r₂ r₃ r₄

/-- `integralExceptionalProLevelInverse` on the image of a cochain complex. -/
theorem integralExceptionalProLevelInverse_hom_app_Q {T S : Scheme.{u}} (g : T ⟶ S)
    (Q' : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g) (n : ℕ)
    (D : CoefficientDerivedImage ((Q'.lift n).modules) (Q'.right n) (Q'.levelAdj n))
    (K : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (integralExceptionalProLevelInverse l E g Q' n D).hom.app (DerivedCategory.Q.obj K) ≫
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
        ((integralExceptionalProRealization l E S n).mapDerivedCategoryFactors.hom.app K) ≫
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategoryFactors.hom.app
        (((integralExceptionalProRealization l E S n).mapHomologicalComplex (.up ℤ)).obj K) =
    (integralExceptionalProRealization l E T n).mapDerivedCategory.map
      (D.inverseFactors.hom.app K) ≫
      (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.app
        (((Q'.lift n).modules.mapHomologicalComplex (.up ℤ)).obj K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (integralExceptionalProInverse l E g Q' n).inv (.up ℤ)).app K) :=
  (integralExceptionalProLevelInverse_existsUnique l E g Q' n D).exists.choose_spec K

/-- The realization side of `integralExceptionalProLevelOpen_unit_Q`. -/
private theorem integralExceptionalProLevelOpen_unit_Q_level (n : ℕ)
    (J : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (integralExceptionalProRealization l E X n).mapDerivedCategoryFactors.inv.app J ≫
      (integralExceptionalProRealization l E X n).mapDerivedCategory.map
        ((P.val.levelDerivedOpenAdjunction n).unit.app (DerivedCategory.Q.obj J)) ≫
      (integralExceptionalProLevelInverse l E c.i P.val.openImage n
        (P.val.openDerived.level n)).hom.app
          ((P.val.levelDerivedOpen n).obj (DerivedCategory.Q.obj J)) ≫
            (ProEtale.upperStar
              (ModuleCat.{u + 1}
                (ULift.{u + 1}
                  (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
                    ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
                      ((P.val.levelOpenFactors n).hom.app J)) ≫
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
              ((integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app
                (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)) ≫
                  (ProEtale.upperStar
                    (ModuleCat.{u + 1}
                      (ULift.{u + 1}
                        (Padic.coefficientExtensionRing l E
                          (n + 1)))) c.i).mapDerivedCategoryFactors.hom.app
                            (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex
                              (.up ℤ)).obj
                                (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)) =
    DerivedCategory.Q.map
      (((integralExceptionalProRealization l E X n).mapHomologicalComplex (.up ℤ)).map
        (((P.val.levelOpenAdjunction n).mapHomologicalComplex (.up ℤ)).unit.app J)) ≫
          DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex
        (integralExceptionalProInverse l E c.i P.val.openImage n).inv (.up ℤ)).app
          (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)) := by
  obtain ⟨-, -, -, hldT, -⟩ := P.property
  have e3 : (P.val.levelDerivedOpenAdjunction n).unit.app (DerivedCategory.Q.obj J) ≫
      (P.val.openDerived.level n).inverse.map ((P.val.levelOpenFactors n).hom.app J) =
      DerivedCategory.Q.map
        (((P.val.levelOpenAdjunction n).mapHomologicalComplex (.up ℤ)).unit.app J) ≫
          (P.val.openDerived.level n).inverseFactors.inv.app
            (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J) := by
    simpa [Adjunction.homEquiv_unit] using hldT n J _ (𝟙 _)
  have n₁ :
      (integralExceptionalProLevelInverse l E c.i P.val.openImage n
        (P.val.openDerived.level n)).hom.app
          ((P.val.levelDerivedOpen n).obj (DerivedCategory.Q.obj J)) ≫
            (ProEtale.upperStar
              (ModuleCat.{u + 1}
                (ULift.{u + 1}
                  (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
                    ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
                      ((P.val.levelOpenFactors n).hom.app J)) =
      (integralExceptionalProRealization l E X n).mapDerivedCategory.map
        ((P.val.openDerived.level n).inverse.map ((P.val.levelOpenFactors n).hom.app J)) ≫
          (integralExceptionalProLevelInverse l E c.i P.val.openImage n
            (P.val.openDerived.level n)).hom.app
              (DerivedCategory.Q.obj (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)) :=
    ((integralExceptionalProLevelInverse l E c.i P.val.openImage n
      (P.val.openDerived.level n)).hom.naturality _).symm
  have n₂ : (integralExceptionalProRealization l E X n).mapDerivedCategory.map
      ((P.val.levelDerivedOpenAdjunction n).unit.app (DerivedCategory.Q.obj J)) ≫
        (integralExceptionalProRealization l E X n).mapDerivedCategory.map
          ((P.val.openDerived.level n).inverse.map ((P.val.levelOpenFactors n).hom.app J)) =
      (integralExceptionalProRealization l E X n).mapDerivedCategory.map
        (DerivedCategory.Q.map
          (((P.val.levelOpenAdjunction n).mapHomologicalComplex (.up ℤ)).unit.app J)) ≫
            (integralExceptionalProRealization l E X n).mapDerivedCategory.map
              ((P.val.openDerived.level n).inverseFactors.inv.app
                (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)) := by
    simpa only [Functor.map_comp] using congrArg
      (integralExceptionalProRealization l E X n).mapDerivedCategory.map e3
  have n₄ : (integralExceptionalProRealization l E X n).mapDerivedCategory.map
      ((P.val.openDerived.level n).inverseFactors.inv.app
        (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)) ≫
          (integralExceptionalProRealization l E X n).mapDerivedCategory.map
            ((P.val.openDerived.level n).inverseFactors.hom.app
              (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)) = 𝟙 _ :=
    ((integralExceptionalProRealization l E X n).mapDerivedCategory.map_comp _ _).symm.trans
      ((congrArg (integralExceptionalProRealization l E X n).mapDerivedCategory.map
        ((P.val.openDerived.level n).inverseFactors.inv_hom_id_app
          (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J))).trans
            ((integralExceptionalProRealization l E X n).mapDerivedCategory.map_id _))
  have n₅ : (integralExceptionalProRealization l E X n).mapDerivedCategoryFactors.inv.app J ≫
      (integralExceptionalProRealization l E X n).mapDerivedCategory.map
        (DerivedCategory.Q.map
          (((P.val.levelOpenAdjunction n).mapHomologicalComplex (.up ℤ)).unit.app J)) ≫
      (integralExceptionalProRealization l E X n).mapDerivedCategoryFactors.hom.app _ =
        DerivedCategory.Q.map
          (((integralExceptionalProRealization l E X n).mapHomologicalComplex (.up ℤ)).map
            (((P.val.levelOpenAdjunction n).mapHomologicalComplex (.up ℤ)).unit.app J)) :=
    (Iso.inv_comp_eq
      ((integralExceptionalProRealization l E X n).mapDerivedCategoryFactors.app _)).2
        ((integralExceptionalProRealization l E X n).mapDerivedCategoryFactors.hom.naturality
          (((P.val.levelOpenAdjunction n).mapHomologicalComplex (.up ℤ)).unit.app J))
  exact unitLeft_chase n₁ n₂ (integralExceptionalProLevelInverse_hom_app_Q l E c.i P.val.openImage n
    (P.val.openDerived.level n) (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)) n₄ n₅

/-- `integralExceptionalProLevelOpen_unit` on the image of a cochain complex. -/
private theorem integralExceptionalProLevelOpen_unit_Q (n : ℕ)
    (J : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (OpenTensorNormalization.exactDerivedAdjunction
      (ProEtale.openImmersionLowerShriekUpperStarAdjunction
        (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit.app
            ((integralExceptionalProRealization l E X n).mapDerivedCategory.obj
              (DerivedCategory.Q.obj J)) ≫
                (ProEtale.upperStar
                  (ModuleCat.{u + 1}
                    (ULift.{u + 1}
                      (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
                        ((integralExceptionalProLevelOpen l E c P n).inv.app
                          (DerivedCategory.Q.obj J)) =
    (integralExceptionalProRealization l E X n).mapDerivedCategory.map
      ((P.val.levelDerivedOpenAdjunction n).unit.app (DerivedCategory.Q.obj J)) ≫
        (integralExceptionalProLevelInverse l E c.i P.val.openImage n
          (P.val.openDerived.level n)).hom.app
            ((P.val.levelDerivedOpen n).obj (DerivedCategory.Q.obj J)) := by
  have hE := congrArg DerivedCategory.Q.map (HomologicalComplex.Hom.ext (funext fun i ↦
    (unit_mateEquiv_symm (P.val.levelOpenAdjunction n)
      (ProEtale.openImmersionLowerShriekUpperStarAdjunction
        (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)
      (TwoSquare.mk _ _ _ _ (integralExceptionalProInverse l E c.i P.val.openImage n).inv)
        (J.X i))) :
          ((integralExceptionalProRealization l E X n).mapHomologicalComplex (.up ℤ)).map
            (((P.val.levelOpenAdjunction n).mapHomologicalComplex (.up ℤ)).unit.app J) ≫
              (NatTrans.mapHomologicalComplex
          (integralExceptionalProInverse l E c.i P.val.openImage n).inv (.up ℤ)).app
            (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J) =
      ((ProEtale.openImmersionLowerShriekUpperStarAdjunction
        (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapHomologicalComplex
            (.up ℤ)).unit.app
              (((integralExceptionalProRealization l E X n).mapHomologicalComplex
                (.up ℤ)).obj J) ≫
                  ((ProEtale.upperStar
                    (ModuleCat.{u + 1}
                      (ULift.{u + 1}
                        (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapHomologicalComplex
                          (.up ℤ)).map ((NatTrans.mapHomologicalComplex
        (integralExceptionalProOpen l E c P n).hom (.up ℤ)).app J))
  simp only [Functor.map_comp] at hE
  apply
      (cancel_epi
        ((integralExceptionalProRealization l E X n).mapDerivedCategoryFactors.inv.app J)).1
  apply
      (cancel_mono
        ((ProEtale.upperStar
          (ModuleCat.{u + 1}
            (ULift.{u + 1}
              (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
                ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
                  ((P.val.levelOpenFactors n).hom.app J)) ≫
                    (ProEtale.upperStar
                      (ModuleCat.{u + 1}
                        (ULift.{u + 1}
                          (Padic.coefficientExtensionRing l E
                            (n + 1)))) c.i).mapDerivedCategory.map
                              ((integralExceptionalProRealization l E c.Z
                                n).mapDerivedCategoryFactors.hom.app
                                  (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)) ≫
    (ProEtale.upperStar
      (ModuleCat.{u + 1}
        (ULift.{u + 1}
          (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategoryFactors.hom.app
            (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex (.up ℤ)).obj
              (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J)))).1
  simp only [Category.assoc]
  exact (integralExceptionalProLevelOpen_unit_Q_open l E c P n J).trans
    (hE.symm.trans (integralExceptionalProLevelOpen_unit_Q_level l E c P n J).symm)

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
  let K := DerivedCategory.Q.objPreimage V
  let e := DerivedCategory.Q.objObjPreimageIso V
  have h := integralExceptionalProLevelOpen_unit_Q l E c P n K
  have a₁ : (integralExceptionalProRealization l E X n).mapDerivedCategory.map e.hom ≫
      (OpenTensorNormalization.exactDerivedAdjunction
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction
          (ModuleCat.{u + 1}
            (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit.app
              ((integralExceptionalProRealization l E X n).mapDerivedCategory.obj V) =
      (OpenTensorNormalization.exactDerivedAdjunction
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction
          (ModuleCat.{u + 1}
            (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit.app
              ((integralExceptionalProRealization l E X n).mapDerivedCategory.obj
                (DerivedCategory.Q.obj K)) ≫
                  (ProEtale.upperStar
                    (ModuleCat.{u + 1}
                      (ULift.{u + 1}
                        (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
                          ((ProEtale.openImmersionLowerShriek
                            (ModuleCat.{u + 1}
                              (ULift.{u + 1}
                                (Padic.coefficientExtensionRing l E
                                  (n + 1)))) c.i).mapDerivedCategory.map
                                    ((integralExceptionalProRealization l E X
                                      n).mapDerivedCategory.map e.hom)) :=
    (OpenTensorNormalization.exactDerivedAdjunction
      (ProEtale.openImmersionLowerShriekUpperStarAdjunction
        (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).unit.naturality _
  have a₂ :
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
              ((ProEtale.openImmersionLowerShriek
                (ModuleCat.{u + 1}
                  (ULift.{u + 1}
                    (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
                      ((integralExceptionalProRealization l E X n).mapDerivedCategory.map e.hom))
                        ≫
                          (ProEtale.upperStar
                            (ModuleCat.{u + 1}
                              (ULift.{u + 1}
                                (Padic.coefficientExtensionRing l E
                                  (n + 1)))) c.i).mapDerivedCategory.map
                                    ((integralExceptionalProLevelOpen l E c P n).inv.app V) =
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
              ((integralExceptionalProLevelOpen l E c P n).inv.app (DerivedCategory.Q.obj K)) ≫
                (ProEtale.upperStar
                  (ModuleCat.{u + 1}
                    (ULift.{u + 1}
                      (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
                        ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
                          ((P.val.levelDerivedOpen n).map e.hom)) := by
    simpa only [Functor.map_comp, Functor.comp_map] using congrArg
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
              ((integralExceptionalProLevelOpen l E c P n).inv.naturality e.hom)
  have b₂ : (integralExceptionalProRealization l E X n).mapDerivedCategory.map
      ((P.val.openDerived.level n).inverse.map ((P.val.levelDerivedOpen n).map e.hom)) ≫
        (integralExceptionalProLevelInverse l E c.i P.val.openImage n
          (P.val.openDerived.level n)).hom.app ((P.val.levelDerivedOpen n).obj V) =
      (integralExceptionalProLevelInverse l E c.i P.val.openImage n
        (P.val.openDerived.level n)).hom.app
          ((P.val.levelDerivedOpen n).obj (DerivedCategory.Q.obj K)) ≫
            (ProEtale.upperStar
              (ModuleCat.{u + 1}
                (ULift.{u + 1}
                  (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
                    ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
                      ((P.val.levelDerivedOpen n).map e.hom)) :=
    (integralExceptionalProLevelInverse l E c.i P.val.openImage n
      (P.val.openDerived.level n)).hom.naturality ((P.val.levelDerivedOpen n).map e.hom)
  have b₁ : (integralExceptionalProRealization l E X n).mapDerivedCategory.map e.hom ≫
      (integralExceptionalProRealization l E X n).mapDerivedCategory.map
        ((P.val.levelDerivedOpenAdjunction n).unit.app V) =
      (integralExceptionalProRealization l E X n).mapDerivedCategory.map
        ((P.val.levelDerivedOpenAdjunction n).unit.app (DerivedCategory.Q.obj K)) ≫
          (integralExceptionalProRealization l E X n).mapDerivedCategory.map
            ((P.val.openDerived.level n).inverse.map ((P.val.levelDerivedOpen n).map e.hom)) := by
    simpa only [Functor.map_comp, Functor.comp_map, Functor.id_map] using
      congrArg (integralExceptionalProRealization l E X n).mapDerivedCategory.map
        ((P.val.levelDerivedOpenAdjunction n).unit.naturality e.hom)
  rw [← cancel_epi ((integralExceptionalProRealization l E X n).mapDerivedCategory.map e.hom)]
  exact unitIso_chase a₁ a₂ h b₂ b₁

end WeilConjectures
