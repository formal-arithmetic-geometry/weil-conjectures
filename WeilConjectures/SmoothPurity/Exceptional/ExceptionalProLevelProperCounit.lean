/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelInverseRepresentative
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelProperRepresentative
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.ShortExactPullback

/-!
# The level proper realization and the direct-image adjunction counits

For a compactification `c = (X ⟶[i] Z ⟶[g] Y)` and a pro-étale compact-support construction `P`,
the level realization `integralExceptionalProLevelProper` of the proper direct image is compatible
with the counits of the level proper adjunction of `P` and of `D(g^*) ⊣ Rg_*`, through the level
inverse-image realization `integralExceptionalProLevelInverse`.

## Main statements

* `integralExceptionalProLevelProper_counit`: `integralExceptionalProLevelProper` is compatible
  with the counits.

## Implementation details

Both sides are compared on images of K-injective cochain complexes, where the right-derived
units are invertible, the level counit is fixed by the transpose equation of the level derived
image, and the ordinary inverse-image realization is the mate of the ordinary direct-image
realization. The realization functors and the pro-étale inverse and direct images are locally
irreducible, so that the composite and iterated functors on complexes are compared without
unfolding them.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SheafOfModules
namespace WeilConjectures

attribute [local irreducible] integralExceptionalProRealization ProEtale.upperStar
  ProEtale.lowerStar
attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option backward.defeqAttrib.useBackward true in
private theorem exact_const_unit
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [Abelian.HasKInjectiveResolutions B]
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (adj : F ⊣ G) (I : CochainComplex B ℤ) :
    F.mapDerivedCategory.map (G.rightDerivedFunctorUnitQ I) ≫
        adj.mapDerivedCategoryRightDerivedAdjunction.counit.app (DerivedCategory.Q.obj I) =
      F.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj I) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex adj.counit (.up ℤ)).app I) := by
  let J := (HomotopyCategory.quotient B (.up ℤ)).obj I
  have hfac := (adj.mapHomotopyCategory (.up ℤ)).derivedε_fac_app
    (HomotopyCategory.quasiIso B (.up ℤ)) F.mapDerivedCategoryFactorsh.hom
    G.rightDerivedFunctorUnit J
  let d := adj.mapDerivedCategoryRightDerivedAdjunction
  let e := (DerivedCategory.quotientCompQhIso B).app I
  have ht :
      F.mapDerivedCategoryFactorsh.hom.app ((G.mapHomotopyCategory (.up ℤ)).obj J) ≫
        DerivedCategory.Qh.map ((adj.mapHomotopyCategory (.up ℤ)).counit.app J) ≫
        e.hom =
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso A).hom.app
        ((G.mapHomologicalComplex (.up ℤ)).obj I)) ≫
      F.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj I) ≫
      DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex adj.counit (.up ℤ)).app I) := by
    have hf := F.mapDerivedCategoryFactorsh_hom_app
      ((G.mapHomologicalComplex (.up ℤ)).obj I)
    change F.mapDerivedCategoryFactorsh.hom.app
      ((G.mapHomotopyCategory (.up ℤ)).obj J) = _ at hf
    rw [hf]
    dsimp [J]
    rw [Adjunction.mapHomotopyCategory_counit_app_quotient]
    simp only [Functor.mapHomotopyCategoryFactors, Quotient.lift.isLift_inv,
      Category.assoc]
    erw [DerivedCategory.quotientCompQhIso_hom_naturality]
    dsimp only [Functor.comp_obj]
    erw [CategoryTheory.Functor.map_id]
    simp only [Category.id_comp, Iso.inv_hom_id_app_assoc]
    rfl
  calc
    _ = F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso A).inv.app
          ((G.mapHomologicalComplex (.up ℤ)).obj I)) ≫
        (F.mapDerivedCategory.map (G.rightDerivedFunctorUnit.app J) ≫
          d.counit.app (DerivedCategory.Qh.obj J)) ≫ e.hom := by
      dsimp only [Functor.rightDerivedFunctorUnitQ]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      erw [d.counit.naturality e.hom]
      rfl
    _ = F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso A).inv.app
          ((G.mapHomologicalComplex (.up ℤ)).obj I)) ≫
        (F.mapDerivedCategoryFactorsh.hom.app ((G.mapHomotopyCategory (.up ℤ)).obj J) ≫
          DerivedCategory.Qh.map ((adj.mapHomotopyCategory (.up ℤ)).counit.app J)) ≫
        e.hom := by erw [hfac]
    _ = _ := by
      rw [Category.assoc, ht]
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp,
        Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)
  {PX : ExceptionalProEvaluation X (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PY : ExceptionalProEvaluation Y (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PZ : ExceptionalProEvaluation c.Z (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  (P : ExceptionalProCompactSupport (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) c PX PY PZ)

/-- Naturality of a transformation between composite functors, in iterated form. -/
private theorem comp_naturality {C D D' T : Type*} [Category C] [Category D] [Category D']
    [Category T] {F₁ : C ⥤ D} {G₁ : D ⥤ T} {F₂ : C ⥤ D'} {G₂ : D' ⥤ T}
    (α : F₁ ⋙ G₁ ⟶ F₂ ⋙ G₂) {X Y : C} (f : X ⟶ Y) :
    G₁.map (F₁.map f) ≫ α.app Y = α.app X ≫ G₂.map (F₂.map f) :=
  α.naturality f

/-- The diagram chase for `integralExceptionalProLevelProper_counit_Q_left`. -/
private theorem counitLeft_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ o₄ o₅ q₁ q₂ q₃ q₄ q₅ q₆ : C}
    {a : o₀ ⟶ o₁} {b : o₁ ⟶ o₂} {c : o₂ ⟶ o₃} {d : o₃ ⟶ o₄} {f : o₄ ⟶ o₅}
    {b' : o₀ ⟶ q₁} {x : q₁ ⟶ o₂} {y : o₃ ⟶ q₂} {e : q₂ ⟶ o₅} {p : q₁ ⟶ q₃} {q : q₃ ⟶ q₄}
    {r : q₄ ⟶ q₂} {s : q₄ ⟶ q₅} {t : q₅ ⟶ o₅} {s' : q₃ ⟶ q₆} {q' : q₆ ⟶ q₅}
    (m₁ : a ≫ b = b' ≫ x) (m₂ : x ≫ c ≫ y = p ≫ q ≫ r) (m₃ : y ≫ e = d ≫ f)
    (m₄ : r ≫ e = s ≫ t) (m₅ : q ≫ s = s' ≫ q') :
    a ≫ b ≫ c ≫ d ≫ f = b' ≫ p ≫ s' ≫ q' ≫ t := by
  rw [← m₃, reassoc_of% m₁, reassoc_of% m₂, m₄, reassoc_of% m₅]

/-- The diagram chase for `integralExceptionalProLevelProper_counit_Q_middle`. -/
private theorem counitMiddle_chase {C : Type*} [Category C]
    {o₀ o₅ q₁ q₃ q₅ q₆ q₇ q₈ : C}
    {b' : o₀ ⟶ q₁} {p : q₁ ⟶ q₃} {s' : q₃ ⟶ q₆} {q' : q₆ ⟶ q₅} {t : q₅ ⟶ o₅}
    {k₁ : o₀ ⟶ q₇} {k₂ : q₇ ⟶ q₈} {k₃ : q₈ ⟶ q₆} {w : q₈ ⟶ o₅}
    (m₆ : b' ≫ p ≫ s' = k₁ ≫ k₂ ≫ k₃) (m₇ : k₃ ≫ q' ≫ t = w) :
    b' ≫ p ≫ s' ≫ q' ≫ t = k₁ ≫ k₂ ≫ w := by
  rw [reassoc_of% m₆, m₇]

/-- The diagram chase for `integralExceptionalProLevelProper_counit_Q_right`. -/
private theorem counitRight_chase {C : Type*} [Category C]
    {o₀ o₁ o₄ o₅ q₇ q₈ : C}
    {a : o₀ ⟶ o₁} {r₀ : o₁ ⟶ o₄} {f : o₄ ⟶ o₅} {k₁ : o₀ ⟶ q₇} {k₂ : q₇ ⟶ q₈} {w : q₈ ⟶ o₅}
    {g : q₇ ⟶ o₄} (m₈ : a ≫ r₀ = k₁ ≫ g) (m₉ : g ≫ f = k₂ ≫ w) :
    a ≫ r₀ ≫ f = k₁ ≫ k₂ ≫ w := by
  rw [reassoc_of% m₈, m₉]

/-- The ordinary counit compatibility of the direct-image realization, on a cochain complex. -/
private theorem integralExceptionalProLevelProper_counit_ord (n : ℕ)
    (I : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex
        (integralExceptionalProInverse l E c.g P.val.properImage n).inv (.up ℤ)).app
          (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I)) ≫
      DerivedCategory.Q.map
        (((ProEtale.upperStar
          (ModuleCat.{u + 1}
            (ULift.{u + 1}
              (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapHomologicalComplex
                (.up ℤ)).map
                  ((NatTrans.mapHomologicalComplex
                    (integralExceptionalProRight l E c.g P.val.properImage n).hom (.up ℤ)).app I)) ≫
      DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex
          (ProEtale.upperStarLowerStarAdjunction
            (ModuleCat.{u + 1}
              (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).counit
                (.up ℤ)).app
                  (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex
                    (.up ℤ)).obj I)) =
    DerivedCategory.Q.map
      (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex (.up ℤ)).map
        (((P.val.properImage.levelAdj n).mapHomologicalComplex (.up ℤ)).counit.app I)) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  refine HomologicalComplex.Hom.ext (funext fun i ↦ ?_)
  simp only [HomologicalComplex.comp_f]
  exact (Iso.inv_comp_eq ((integralExceptionalProInverse l E c.g P.val.properImage n).app
    ((P.val.properImage.right n).obj (I.X i)))).2
      (mateEquiv_counit_symm (P.val.properImage.levelAdj n)
        (ProEtale.upperStarLowerStarAdjunction
          (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g)
    (TwoSquare.mk _ _ _ _ (integralExceptionalProRight l E c.g P.val.properImage n).hom) (I.X i))

/-- The level counit of the proper derived image on the image of a cochain complex. -/
private theorem integralExceptionalProLevelProper_counit_transpose (n : ℕ)
    (I : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (P.val.properDerived.level n).inverse.map ((P.val.properDerived.level n).directUnit.app I) ≫
      (P.val.properDerived.level n).adjunction.counit.app (DerivedCategory.Q.obj I) =
      (P.val.properDerived.level n).inverseFactors.hom.app
        (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I) ≫
          DerivedCategory.Q.map
            (((P.val.properImage.levelAdj n).mapHomologicalComplex (.up ℤ)).counit.app I) := by
  have ht :=
      (P.val.properDerived.level n).transpose
        (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I) I
          (((P.val.properImage.levelAdj n).mapHomologicalComplex (.up ℤ)).counit.app I)
  have := congrArg ((P.val.properDerived.level n).adjunction.homEquiv _ _).symm ht
  simpa [Adjunction.homEquiv_counit, Adjunction.homEquiv_unit] using this.symm

/-- The left side of `integralExceptionalProLevelProper_counit_Q`, rewritten through the
representative equations of the level proper realization and of the derived counit. -/
private theorem integralExceptionalProLevelProper_counit_Q_left (n : ℕ)
    (I : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
      ((P.val.properDerived.level n).inverse.map
        ((P.val.properDerived.level n).directUnit.app I)) ≫
          (integralExceptionalProLevelInverse l E c.g P.val.properImage n
            (P.val.properDerived.level n)).hom.app
              ((P.val.properDerived.level n).direct.obj (DerivedCategory.Q.obj I)) ≫
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategory.map
              ((integralExceptionalProLevelProper l E c P n).hom.app (DerivedCategory.Q.obj I)) ≫
                (ProEtale.upperStarLowerStarAdjunction
                  (ModuleCat.{u + 1}
                    (ULift.{u + 1}
                      (Padic.coefficientExtensionRing l E
                        (n + 1)))) c.g).mapDerivedCategoryRightDerivedAdjunction.counit.app
                          ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.obj
                            (DerivedCategory.Q.obj I)) ≫
      (integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app I =
    (integralExceptionalProLevelInverse l E c.g P.val.properImage n
      (P.val.properDerived.level n)).hom.app
        (DerivedCategory.Q.obj
          (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I)) ≫
            (ProEtale.upperStar
              (ModuleCat.{u + 1}
                (ULift.{u + 1}
                  (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategory.map
                    ((integralExceptionalProRealization l E Y n).mapDerivedCategoryFactors.hom.app
                      (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I)) ≫
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategoryFactors.hom.app
              (((P.val.properImage.right n ⋙
                (integralExceptionalProRealization l E Y n)).mapHomologicalComplex (.up ℤ)).obj I) ≫
      DerivedCategory.Q.map
        (((ProEtale.upperStar
          (ModuleCat.{u + 1}
            (ULift.{u + 1}
              (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapHomologicalComplex
                (.up ℤ)).map
                  ((NatTrans.mapHomologicalComplex
                    (integralExceptionalProRight l E c.g P.val.properImage n).hom (.up ℤ)).app I)) ≫
      DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex
          (ProEtale.upperStarLowerStarAdjunction
            (ModuleCat.{u + 1}
              (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).counit
                (.up ℤ)).app
                  (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex
                    (.up ℤ)).obj I)) := by
  have m₁ :=
      comp_naturality
        (integralExceptionalProLevelInverse l E c.g P.val.properImage n
          (P.val.properDerived.level n)).hom ((P.val.properDerived.level n).directUnit.app I)
  have m₂ :=
      congrArg
        (ProEtale.upperStar
          (ModuleCat.{u + 1}
            (ULift.{u + 1}
              (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategory.map
                (integralExceptionalProLevelProper_hom_app_Q l E c P n I)
  have hu :
      (Functor.rightDerivedFunctorUnitComplexes
        (ProEtale.lowerStar
          (ModuleCat.{u + 1}
            (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g)).app
              (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex
                (.up ℤ)).obj I) =
                  (ProEtale.lowerStar
                    (ModuleCat.{u + 1}
                      (ULift.{u + 1}
                        (Padic.coefficientExtensionRing l E
                          (n + 1)))) c.g).rightDerivedFunctorUnitQ
                            (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex
                              (.up ℤ)).obj I) := rfl
  rw [hu] at m₂
  simp only [Functor.map_comp] at m₂
  have m₃ :=
      (ProEtale.upperStarLowerStarAdjunction
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E
              (n + 1)))) c.g).mapDerivedCategoryRightDerivedAdjunction.counit_naturality
                ((integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app I)
  have m₄ :=
      exact_const_unit
        (ProEtale.upperStarLowerStarAdjunction
          (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g)
            (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex (.up ℤ)).obj I)
  have m₅ :=
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E
              (n + 1)))) c.g).mapDerivedCategoryFactors_hom_naturality
                ((NatTrans.mapHomologicalComplex
                  (integralExceptionalProRight l E c.g P.val.properImage n).hom (.up ℤ)).app I)
  exact counitLeft_chase m₁ m₂ m₃ m₄ m₅

/-- The middle step of `integralExceptionalProLevelProper_counit_Q`: the representative equation
of the level inverse realization and the ordinary counit compatibility. -/
private theorem integralExceptionalProLevelProper_counit_Q_middle (n : ℕ)
    (I : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (integralExceptionalProLevelInverse l E c.g P.val.properImage n
      (P.val.properDerived.level n)).hom.app
        (DerivedCategory.Q.obj
          (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I)) ≫
            (ProEtale.upperStar
              (ModuleCat.{u + 1}
                (ULift.{u + 1}
                  (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategory.map
                    ((integralExceptionalProRealization l E Y n).mapDerivedCategoryFactors.hom.app
                      (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I)) ≫
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategoryFactors.hom.app
              (((P.val.properImage.right n ⋙
                (integralExceptionalProRealization l E Y n)).mapHomologicalComplex (.up ℤ)).obj I) ≫
      DerivedCategory.Q.map
        (((ProEtale.upperStar
          (ModuleCat.{u + 1}
            (ULift.{u + 1}
              (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapHomologicalComplex
                (.up ℤ)).map
                  ((NatTrans.mapHomologicalComplex
                    (integralExceptionalProRight l E c.g P.val.properImage n).hom (.up ℤ)).app I)) ≫
      DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex
          (ProEtale.upperStarLowerStarAdjunction
            (ModuleCat.{u + 1}
              (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).counit
                (.up ℤ)).app
                  (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex
                    (.up ℤ)).obj I)) =
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
      ((P.val.properDerived.level n).inverseFactors.hom.app
        (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I)) ≫
          (integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app
            (((P.val.properImage.lift n).modules.mapHomologicalComplex (.up ℤ)).obj
              (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I)) ≫
      DerivedCategory.Q.map
        (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex (.up ℤ)).map
          (((P.val.properImage.levelAdj n).mapHomologicalComplex (.up ℤ)).counit.app I)) := by
  have m₆ := integralExceptionalProLevelInverse_hom_app_Q l E c.g P.val.properImage n
    (P.val.properDerived.level n)
      (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I)
  have m₇ := integralExceptionalProLevelProper_counit_ord l E c P n I
  exact counitMiddle_chase m₆ m₇

/-- The right side of `integralExceptionalProLevelProper_counit_Q`, rewritten through the
transpose equation of the level counit. -/
private theorem integralExceptionalProLevelProper_counit_Q_right (n : ℕ)
    (I : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
      ((P.val.properDerived.level n).inverse.map
        ((P.val.properDerived.level n).directUnit.app I)) ≫
          (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
            ((P.val.properDerived.level n).adjunction.counit.app (DerivedCategory.Q.obj I)) ≫
      (integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app I =
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
      ((P.val.properDerived.level n).inverseFactors.hom.app
        (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I)) ≫
          (integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app
            (((P.val.properImage.lift n).modules.mapHomologicalComplex (.up ℤ)).obj
              (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj I)) ≫
      DerivedCategory.Q.map
        (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex (.up ℤ)).map
          (((P.val.properImage.levelAdj n).mapHomologicalComplex (.up ℤ)).counit.app I)) := by
  have m₈ :=
      congrArg (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
        (integralExceptionalProLevelProper_counit_transpose l E c P n I)
  simp only [Functor.map_comp] at m₈
  have m₉ :=
      (integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors_hom_naturality
        (((P.val.properImage.levelAdj n).mapHomologicalComplex (.up ℤ)).counit.app I)
  exact counitRight_chase m₈ m₉

/-- `integralExceptionalProLevelProper_counit` on the image of a K-injective cochain complex. -/
private theorem integralExceptionalProLevelProper_counit_Q (n : ℕ)
    (I : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ)
    [I.IsKInjective] :
    (integralExceptionalProLevelInverse l E c.g P.val.properImage n
      (P.val.properDerived.level n)).hom.app
        ((P.val.properDerived.level n).direct.obj (DerivedCategory.Q.obj I)) ≫
          (ProEtale.upperStar
            (ModuleCat.{u + 1}
              (ULift.{u + 1}
                (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategory.map
                  ((integralExceptionalProLevelProper l E c P n).hom.app
                    (DerivedCategory.Q.obj I)) ≫
      (ProEtale.upperStarLowerStarAdjunction
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E
              (n + 1)))) c.g).mapDerivedCategoryRightDerivedAdjunction.counit.app
                ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.obj
                  (DerivedCategory.Q.obj I)) =
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
      ((P.val.properDerived.level n).adjunction.counit.app (DerivedCategory.Q.obj I)) := by
  have : IsIso ((P.val.properDerived.level n).directUnit.app I) :=
      (P.val.properDerived.level n).computes I inferInstance
  apply
      (cancel_epi
        ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
          ((P.val.properDerived.level n).inverse.map
            ((P.val.properDerived.level n).directUnit.app I)))).1
  apply
      (cancel_mono
        ((integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app I)).1
  simp only [Category.assoc]
  exact (integralExceptionalProLevelProper_counit_Q_left l E c P n I).trans
    ((integralExceptionalProLevelProper_counit_Q_middle l E c P n I).trans
      (integralExceptionalProLevelProper_counit_Q_right l E c P n I).symm)

/-- The diagram chase extending `integralExceptionalProLevelProper_counit_Q` along an
isomorphism. -/
private theorem counitIso_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ q₀ q₁ q₂ q₃ : C}
    {b : o₀ ⟶ o₁} {c : o₁ ⟶ o₂} {d : o₂ ⟶ o₃} {r : o₀ ⟶ o₃} {x : o₀ ⟶ q₀} {b' : q₀ ⟶ q₁}
    {c' : q₁ ⟶ q₂} {d' : q₂ ⟶ q₃} {r' : q₀ ⟶ q₃} {y : o₁ ⟶ q₁} {z : o₂ ⟶ q₂} {w : o₃ ⟶ q₃}
    (n₁ : x ≫ b' = b ≫ y) (n₂ : y ≫ c' = c ≫ z) (n₃ : z ≫ d' = d ≫ w) (n₄ : x ≫ r' = r ≫ w)
    (h : b' ≫ c' ≫ d' = r') :
    (b ≫ c ≫ d) ≫ w = r ≫ w := by
  rw [← n₄, ← h, reassoc_of% n₁, reassoc_of% n₂, n₃]
  simp only [Category.assoc]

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
  let : IsGrothendieckAbelian.{u + 1}
      (coefficientLevelModules (J := Scheme.ProEt.topology c.Z)
        (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) :=
    IsGrothendieckAbelian.of_equivalence
      (integralExceptionalProRealization l E c.Z n).asEquivalence.symm
  obtain ⟨I, hI, q, _, hq⟩ :=
    Abelian.HasKInjectiveResolutions.exists_isKInjective (DerivedCategory.Q.objPreimage V)
  have : IsIso (DerivedCategory.Q.map q) := by
    have := hq
    infer_instance
  let e : V ⟶ DerivedCategory.Q.obj I := (DerivedCategory.Q.objObjPreimageIso V).inv ≫
    DerivedCategory.Q.map q
  have h := integralExceptionalProLevelProper_counit_Q l E c P n I
  have n₁ :=
      comp_naturality
        (integralExceptionalProLevelInverse l E c.g P.val.properImage n
          (P.val.properDerived.level n)).hom ((P.val.properDerived.level n).direct.map e)
  have n₂ :=
      congrArg
        (ProEtale.upperStar
          (ModuleCat.{u + 1}
            (ULift.{u + 1}
              (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategory.map
                (comp_naturality (integralExceptionalProLevelProper l E c P n).hom e)
  simp only [Functor.map_comp] at n₂
  have n₃ :=
      (ProEtale.upperStarLowerStarAdjunction
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E
              (n + 1)))) c.g).mapDerivedCategoryRightDerivedAdjunction.counit_naturality
                ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map e)
  have n₄ :=
      congrArg (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
        ((P.val.properDerived.level n).adjunction.counit_naturality e)
  simp only [Functor.map_comp] at n₄
  apply (cancel_mono ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map e)).1
  exact counitIso_chase n₁ n₂ n₃ n₄ h

end WeilConjectures
