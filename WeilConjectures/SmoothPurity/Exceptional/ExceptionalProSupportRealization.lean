/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProBaseChangeRealization
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriek
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.ShortExactPullback

/-!
# Realization of the pro-étale open extension and proper direct image on strict levels

For a compactification `c = (X ⟶[i] Z ⟶[g] Y)` and a pro-étale proper/open construction `P` on
strict coefficient systems, the level-`n` derived open extension and proper direct image of `P`
are compared, through the finite pro-étale realizations `ρ`, with the derived extension by
zero `i_!` and the total right derived direct image `Rg_*` of pro-étale sheaves of
`ULift (𝒪_E/ϖⁿ⁺¹)`-modules.

## Main definitions

* `integralExceptionalProOpen`: the ordinary comparison `ρ_X ⋙ i_! ≅ P.levelOpen n ⋙ ρ_Z`, the
  mate of the inverse-image realization of `i`.
* `integralExceptionalProLevelOpen`: its derived form
  `P.levelDerivedOpen n ⋙ Dρ_Z ≅ Dρ_X ⋙ D(i_!)`, fixed on every cochain representative.
* `integralExceptionalProLevelProper`: the derived comparison
  `(P.properDerived.level n).direct ⋙ Dρ_Y ≅ Dρ_Z ⋙ Rg_*`, fixed by both right-derived units.
* `integralExceptionalProLevelSupport`: their composite
  `(P.levelDerivedOpen n ⋙ (P.properDerived.level n).direct) ⋙ Dρ_Y ≅ Dρ_X ⋙ Rf_!`.

## Implementation details

The derived comparisons are obtained exactly as the derived étale/pro-étale site comparisons
`integralExceptionalSiteDerivedInverse` and `integralExceptionalSiteDerivedRight`: an exact
square of functors induces a unique square of derived functors compatible with the
localization factorizations, and a square with right-derived functors on two sides induces a
unique square compatible with the right-derived units.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
  AlgebraicGeometry SheafOfModules
namespace WeilConjectures

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived

namespace ProSupportRealization

private theorem localizationSquare
    {C D T : Type*} [Category C] [Category D] [Category T]
    (L : C ⥤ D) (S : MorphismProperty C) [L.IsLocalization S]
    (F G : D ⥤ T) (H K : C ⥤ T)
    (φ : L ⋙ F ≅ H) (ψ : L ⋙ G ≅ K) (α : H ≅ K) :
    ∃! δ : F ≅ G, ∀ X,
      δ.hom.app (L.obj X) ≫ ψ.hom.app X = φ.hom.app X ≫ α.hom.app X := by
  let ff := Localization.fullyFaithfulWhiskeringLeft L S T
  let τ := φ ≪≫ α ≪≫ ψ.symm
  let δ := ff.preimageIso τ
  have hd X : δ.hom.app (L.obj X) = τ.hom.app X :=
    congr_app (ff.map_preimage τ.hom) X
  refine ⟨δ, ?_, ?_⟩
  · intro X
    rw [hd]
    simp [τ]
  · intro δ' hδ'
    apply Iso.ext
    apply Localization.natTrans_ext L S
    intro X
    apply (cancel_mono (ψ.hom.app X)).1
    rw [hd]
    simpa [τ] using hδ' X

section ExactSquare
universe a av aw b bv bw c cv cw d dv dw
variable {A : Type a} [Category.{av} A] [Abelian A] [HasDerivedCategory.{aw} A]
  {B : Type b} [Category.{bv} B] [Abelian B] [HasDerivedCategory.{bw} B]
  {C : Type c} [Category.{cv} C] [Abelian C] [HasDerivedCategory.{cw} C]
  {D : Type d} [Category.{dv} D] [Abelian D] [HasDerivedCategory.{dw} D]

private theorem exactSquare
    (F : A ⥤ B) (G : A ⥤ C) (H : B ⥤ D) (I : C ⥤ D)
    [F.Additive] [G.Additive] [H.Additive] [I.Additive]
    (FD : DerivedCategory A ⥤ DerivedCategory B)
    (GD : DerivedCategory A ⥤ DerivedCategory C)
    (HD : DerivedCategory B ⥤ DerivedCategory D)
    (ID : DerivedCategory C ⥤ DerivedCategory D)
    (φG : DerivedCategory.Q ⋙ GD ≅ G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (φH : DerivedCategory.Q ⋙ HD ≅ H.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (φI : DerivedCategory.Q ⋙ ID ≅ I.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (φF : DerivedCategory.Q ⋙ FD ≅ F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (α : F ⋙ H ≅ G ⋙ I) :
    ∃! δ : FD ⋙ HD ≅ GD ⋙ ID,
      ∀ J, δ.hom.app (DerivedCategory.Q.obj J) ≫
        ID.map (φG.hom.app J) ≫
        φI.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj J) =
      HD.map (φF.hom.app J) ≫
        φH.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α.hom (.up ℤ)).app J) := by
  let φ : DerivedCategory.Q ⋙ (FD ⋙ HD) ≅
      F.mapHomologicalComplex (.up ℤ) ⋙ H.mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight φF _ ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ φH
  let ψ : DerivedCategory.Q ⋙ (GD ⋙ ID) ≅
      G.mapHomologicalComplex (.up ℤ) ⋙ I.mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight φG _ ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ φI
  let β := isoWhiskerRight (Functor.mapHomologicalComplexCompIso α (.up ℤ))
    DerivedCategory.Q
  obtain ⟨δ, hδ, hu⟩ := localizationSquare DerivedCategory.Q
    (HomologicalComplex.quasiIso A (.up ℤ)) _ _ _ _ φ ψ β
  -- The universal unit equation is the required square after cancelling factorizations.
  have hiff (e : FD ⋙ HD ≅ GD ⋙ ID) :
      (∀ J, e.hom.app (DerivedCategory.Q.obj J) ≫
        ID.map (φG.hom.app J) ≫
        φI.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj J) =
      HD.map (φF.hom.app J) ≫
        φH.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α.hom (.up ℤ)).app J)) ↔
      (∀ J, e.hom.app (DerivedCategory.Q.obj J) ≫ ψ.hom.app J =
        φ.hom.app J ≫ β.hom.app J) := by
    dsimp only [φ, ψ, β, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      isoWhiskerRight_hom, isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app]
    simp only [Category.id_comp, Category.assoc]
    rfl
  exact ⟨δ, (hiff δ).mpr hδ, fun e he ↦ hu e ((hiff e).mp he)⟩
end ExactSquare

section CochainRightUnit
universe a av aw b bv bw
variable {A : Type a} [Category.{av} A] [Abelian A] [HasDerivedCategory.{aw} A]
  {B : Type b} [Category.{bv} B] [Abelian B] [HasDerivedCategory.{bw} B]
  [Abelian.HasKInjectiveResolutions A]

/-- The right-derived unit of `F` on cochain complexes, through the homotopy category. -/
def cochainRightUnit (F : A ⥤ B) [F.Additive] :
    F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ F.rightDerivedFunctor where
  app J :=
    (DerivedCategory.quotientCompQhIso B).inv.app _ ≫
      F.rightDerivedFunctorUnit.app ((HomotopyCategory.quotient _ _).obj J) ≫
      F.rightDerivedFunctor.map ((DerivedCategory.quotientCompQhIso A).hom.app J)
  naturality _ _ f := F.rightDerivedFunctorUnitQ_naturality f

private theorem cochainRightUnit_computes (F : A ⥤ B) [F.Additive]
    (J : CochainComplex A ℤ) (hJ : J.IsKInjective) :
    IsIso ((cochainRightUnit F).app J) := by
  change IsIso (F.rightDerivedFunctorUnitQ J)
  rw [F.rightDerivedFunctorUnitQ_eq]
  infer_instance
end CochainRightUnit

section RightSquare
universe a av aw b bv bw c cv cw d dv dw
variable {A : Type a} [Category.{av} A] [Abelian A] [HasDerivedCategory.{aw} A]
  {B : Type b} [Category.{bv} B] [Abelian B] [HasDerivedCategory.{bw} B]
  {C : Type c} [Category.{cv} C] [Abelian C] [HasDerivedCategory.{cw} C]
  {D : Type d} [Category.{dv} D] [Abelian D] [HasDerivedCategory.{dw} D]
  [Abelian.HasKInjectiveResolutions A]

private theorem rightSquare
    (F : A ⥤ B) (G : A ⥤ C) (H : B ⥤ D) (I : C ⥤ D)
    [F.Additive] [G.Additive] [H.Additive] [I.Additive]
    [G.PreservesKInjectiveComplexes]
    (FD : DerivedCategory A ⥤ DerivedCategory B)
    (GD : DerivedCategory A ⥤ DerivedCategory C)
    (HD : DerivedCategory B ⥤ DerivedCategory D)
    (ID : DerivedCategory C ⥤ DerivedCategory D)
    (ηF : F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ FD)
    (hF : ∀ J : CochainComplex A ℤ, J.IsKInjective → IsIso (ηF.app J))
    (ηI : I.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ ID)
    (hI : ∀ J : CochainComplex C ℤ, J.IsKInjective → IsIso (ηI.app J))
    (φG : DerivedCategory.Q ⋙ GD ≅ G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (φH : DerivedCategory.Q ⋙ HD ≅ H.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (α : F ⋙ H ≅ G ⋙ I) :
    ∃! δ : FD ⋙ HD ≅ GD ⋙ ID,
      ∀ J, HD.map (ηF.app J) ≫ δ.hom.app (DerivedCategory.Q.obj J) ≫
        ID.map (φG.hom.app J) =
      φH.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α.hom (.up ℤ)).app J) ≫
        ηI.app ((G.mapHomologicalComplex (.up ℤ)).obj J) := by
  let Fc := F.mapHomologicalComplex (.up ℤ)
  let Gc := G.mapHomologicalComplex (.up ℤ)
  let Hc := H.mapHomologicalComplex (.up ℤ)
  let Ic := I.mapHomologicalComplex (.up ℤ)
  let β : Fc ⋙ Hc ≅ Gc ⋙ Ic := Functor.mapHomologicalComplexCompIso α (.up ℤ)
  -- Compare units with the same source, so right-derived uniqueness fixes the map.
  let η : Fc ⋙ Hc ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ (FD ⋙ HD) :=
    whiskerLeft Fc φH.inv ≫ (Functor.associator _ _ _).inv ≫
      whiskerRight ηF HD ≫ (Functor.associator _ _ _).hom
  let θ : Fc ⋙ Hc ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ (GD ⋙ ID) :=
    (Functor.associator _ _ _).inv ≫ whiskerRight β.hom DerivedCategory.Q ≫
      (Functor.associator _ _ _).hom ≫ whiskerLeft Gc ηI ≫
      (Functor.associator _ _ _).inv ≫ whiskerRight φG.inv ID ≫
      (Functor.associator _ _ _).hom
  have hη : (FD ⋙ HD).IsRightDerivedFunctor η
      (HomologicalComplex.quasiIso A (.up ℤ)) := by
    apply (CochainComplex.KInjectives.localizerMorphism A)
      |>.isRightDerivedFunctor_of_isRightDerivabilityStructure η
    intro J
    have := hF J.obj J.property
    dsimp only [η, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app]
    simp only [Category.id_comp, Category.comp_id]
    change IsIso (φH.inv.app (Fc.obj J.obj) ≫ HD.map (ηF.app J.obj))
    infer_instance
  have hθ : (GD ⋙ ID).IsRightDerivedFunctor θ
      (HomologicalComplex.quasiIso A (.up ℤ)) := by
    apply (CochainComplex.KInjectives.localizerMorphism A)
      |>.isRightDerivedFunctor_of_isRightDerivabilityStructure θ
    intro J
    have : J.obj.IsKInjective := J.property
    have := hI (Gc.obj J.obj) inferInstance
    dsimp only [θ, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app]
    simp only [Category.id_comp, Category.comp_id]
    change IsIso (DerivedCategory.Q.map (β.hom.app J.obj) ≫
      ηI.app (Gc.obj J.obj) ≫ ID.map (φG.inv.app J.obj))
    infer_instance
  let δ := Functor.rightDerivedUnique (FD ⋙ HD) (GD ⋙ ID) η θ
    (HomologicalComplex.quasiIso A (.up ℤ))
  -- The universal unit equation is the required square after cancelling factorizations.
  have hiff (e : FD ⋙ HD ≅ GD ⋙ ID) :
      (∀ J, HD.map (ηF.app J) ≫ e.hom.app (DerivedCategory.Q.obj J) ≫
        ID.map (φG.hom.app J) =
      φH.hom.app (Fc.obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α.hom (.up ℤ)).app J) ≫
        ηI.app (Gc.obj J)) ↔
      (η ≫ whiskerLeft DerivedCategory.Q e.hom = θ) := by
    constructor
    · intro he
      ext J
      dsimp only [η, θ, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
        Functor.associator_hom_app, Functor.associator_inv_app]
      simp only [Category.id_comp, Category.comp_id, Category.assoc]
      apply (cancel_mono (ID.map (φG.hom.app J))).1
      simp only [Category.assoc, ← ID.map_comp, Iso.inv_hom_id_app, ID.map_id]
      erw [Category.comp_id]
      rw [he J]
      simp only [Iso.inv_hom_id_app_assoc]
      rfl
    · intro he J
      have hj := congr_app he J
      dsimp only [η, θ, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
        Functor.associator_hom_app, Functor.associator_inv_app] at hj
      simp only [Category.id_comp, Category.comp_id, Category.assoc] at hj
      have hj' := congrArg (fun f ↦ φH.hom.app (Fc.obj J) ≫ f ≫
        ID.map (φG.hom.app J)) hj
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← ID.map_comp,
        Iso.inv_hom_id_app, ID.map_id] at hj'
      erw [Category.comp_id] at hj'
      exact hj'
  refine ⟨δ, (hiff δ).mpr ?_, ?_⟩
  · simp [δ]
  · intro e he
    apply Iso.ext
    apply Functor.rightDerived_ext (FD ⋙ HD) η
      (HomologicalComplex.quasiIso A (.up ℤ))
    exact ((hiff e).mp he).trans (by simp [δ])
end RightSquare

end ProSupportRealization

open ProSupportRealization

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)
  {PX : ExceptionalProEvaluation X (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PY : ExceptionalProEvaluation Y (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PZ : ExceptionalProEvaluation c.Z (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  (P : ExceptionalProCompactSupport (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) c PX PY PZ)

/-- The ordinary open-extension realization `ρ_X ⋙ i_! ≅ P.levelOpen n ⋙ ρ_Z`: the mate of the
inverse-image realization of the open immersion `i` for the level open adjunction of `P` and
`i_! ⊣ i^*`. -/
def integralExceptionalProOpen (n : ℕ) :
    integralExceptionalProRealization l E X n ⋙ ProEtale.openImmersionLowerShriek
        (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i ≅
      P.val.levelOpen n ⋙ integralExceptionalProRealization l E c.Z n :=
  haveI := isIso_inverseMate_of_equivalences (P.val.levelOpenAdjunction n)
    (ProEtale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)
    (integralExceptionalProInverse l E c.i P.val.openImage n).symm
  asIso ((mateEquiv (P.val.levelOpenAdjunction n)
    (ProEtale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).symm
    (integralExceptionalProInverse l E c.i P.val.openImage n).symm.hom)

/-- The derived open-extension realization `P.levelDerivedOpen n ⋙ Dρ_Z ≅ Dρ_X ⋙ D(i_!)` exists
and is unique subject to being induced by `integralExceptionalProOpen` on every cochain
representative. -/
theorem integralExceptionalProLevelOpen_existsUnique (n : ℕ) :
    ∃! e : P.val.levelDerivedOpen n ⋙
        (integralExceptionalProRealization l E c.Z n).mapDerivedCategory ≅
      (integralExceptionalProRealization l E X n).mapDerivedCategory ⋙
        (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory,
      ∀ J, e.hom.app (DerivedCategory.Q.obj J) ≫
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
  exactSquare (P.val.levelOpen n) (integralExceptionalProRealization l E X n)
    (integralExceptionalProRealization l E c.Z n)
    (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)
    (P.val.levelDerivedOpen n) (integralExceptionalProRealization l E X n).mapDerivedCategory
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory
    (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory
    (integralExceptionalProRealization l E X n).mapDerivedCategoryFactors
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors
    (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategoryFactors
    (P.val.levelOpenFactors n) (integralExceptionalProOpen l E c P n).symm

/-- The derived open-extension realization `P.levelDerivedOpen n ⋙ Dρ_Z ≅ Dρ_X ⋙ D(i_!)`, fixed
on every cochain representative by `integralExceptionalProOpen`. -/
def integralExceptionalProLevelOpen (n : ℕ) :
    P.val.levelDerivedOpen n ⋙
        (integralExceptionalProRealization l E c.Z n).mapDerivedCategory ≅
      (integralExceptionalProRealization l E X n).mapDerivedCategory ⋙
        (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory :=
  (integralExceptionalProLevelOpen_existsUnique l E c P n).exists.choose

/-- The derived proper direct-image realization `(P.properDerived.level n).direct ⋙ Dρ_Y ≅
Dρ_Z ⋙ Rg_*` exists and is unique subject to being induced by the ordinary direct-image
realization `integralExceptionalProRight` through both right-derived units. -/
theorem integralExceptionalProLevelProper_existsUnique (n : ℕ) :
    ∃! e : (P.val.properDerived.level n).direct ⋙
        (integralExceptionalProRealization l E Y n).mapDerivedCategory ≅
      (integralExceptionalProRealization l E c.Z n).mapDerivedCategory ⋙
        (ProEtale.lowerStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).rightDerivedFunctor,
      ∀ J, (integralExceptionalProRealization l E Y n).mapDerivedCategory.map
          ((P.val.properDerived.level n).directUnit.app J) ≫
          e.hom.app (DerivedCategory.Q.obj J) ≫
          (ProEtale.lowerStar (ModuleCat.{u + 1}
            (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g
            ).rightDerivedFunctor.map
            ((integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app J) =
        (integralExceptionalProRealization l E Y n).mapDerivedCategoryFactors.hom.app
          (((P.val.properImage.right n).mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (integralExceptionalProRight l E c.g P.val.properImage n).hom (.up ℤ)).app J) ≫
        (cochainRightUnit (ProEtale.lowerStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g)).app
          (((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex (.up ℤ)).obj
            J) := by
  let : IsGrothendieckAbelian.{u + 1}
      (coefficientLevelModules (J := Scheme.ProEt.topology c.Z)
        (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) :=
    IsGrothendieckAbelian.of_equivalence
      (integralExceptionalProRealization l E c.Z n).asEquivalence.symm
  exact rightSquare (P.val.properImage.right n) (integralExceptionalProRealization l E c.Z n)
    (integralExceptionalProRealization l E Y n)
    (ProEtale.lowerStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g)
    (P.val.properDerived.level n).direct
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory
    (integralExceptionalProRealization l E Y n).mapDerivedCategory
    (ProEtale.lowerStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).rightDerivedFunctor
    (P.val.properDerived.level n).directUnit (P.val.properDerived.level n).computes
    (cochainRightUnit _) (cochainRightUnit_computes _)
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors
    (integralExceptionalProRealization l E Y n).mapDerivedCategoryFactors
    (integralExceptionalProRight l E c.g P.val.properImage n)

/-- The derived proper direct-image realization `(P.properDerived.level n).direct ⋙ Dρ_Y ≅
Dρ_Z ⋙ Rg_*`, fixed by both right-derived units. -/
def integralExceptionalProLevelProper (n : ℕ) :
    (P.val.properDerived.level n).direct ⋙
        (integralExceptionalProRealization l E Y n).mapDerivedCategory ≅
      (integralExceptionalProRealization l E c.Z n).mapDerivedCategory ⋙
        (ProEtale.lowerStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).rightDerivedFunctor :=
  (integralExceptionalProLevelProper_existsUnique l E c P n).exists.choose

/-- The derived compact-support realization
`(P.levelDerivedOpen n ⋙ (P.properDerived.level n).direct) ⋙ Dρ_Y ≅ Dρ_X ⋙ Rf_!`:
`integralExceptionalProLevelOpen` followed by `integralExceptionalProLevelProper`. -/
def integralExceptionalProLevelSupport (n : ℕ) :
    (P.val.levelDerivedOpen n ⋙ (P.val.properDerived.level n).direct) ⋙
        (integralExceptionalProRealization l E Y n).mapDerivedCategory ≅
      (integralExceptionalProRealization l E X n).mapDerivedCategory ⋙
        ProEtale.rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (integralExceptionalProLevelProper l E c P n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (integralExceptionalProLevelOpen l E c P n) _ ≪≫
    Functor.associator _ _ _

end WeilConjectures
