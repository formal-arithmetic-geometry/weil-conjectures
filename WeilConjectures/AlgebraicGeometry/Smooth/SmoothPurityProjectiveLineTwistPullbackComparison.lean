/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistComparison

/-!
# Comparisons of the étale and level twists on `P` and `W`, and their pullback compatibility

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P`,
`N = q^* Λ(1)[2]` on `P` and `K = a^* N` on `W`. The target comparison
`levelKernelTargetComparison_app_eq_of_positivePullback` needs comparisons `ζP`, `ζW` of the
tensor products with `N` and `K` with the level twists, compatible with the monoidal structure
of the étale `La^*` and with the level twist-pullback comparison `levelTwistShiftPullback v`.

We construct such comparisons on any scheme `T` from an identification `eN : N ≅ L[2]` with a flat
sheaf `L` and an underived comparison `i : (- ⊗ L) ⋙ Φ ≅ Φ ⋙ (- ⊗ L_T)` of the comparison `Φ` from
étale to pro-étale sheaves (`levelTensorTwistComparison`): they are the composite of a
comparison `θ : N ⊗ - ≅ (- ⊗ L)[2]` on étale complexes and of a "termwise" comparison
`ρ : C((- ⊗ L)[2]) ≅ C(-)(1)[2]`. For such factored comparisons, a compatibility of the form
required by `levelKernelTargetComparison_app_eq_of_positivePullback` follows from a statement
about `θ` and one about `ρ` (`CategoryTheory.Functor.map_eq_of_comparison_of_factor`); the
instance on the projective line is
`WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackSplitting`.

We also show that the level mate `levelTwistPushMate` is invertible at every object
(`isIso_levelTwistPushMate_app`).

## Main definitions

* `AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonTensorIsoOfIso`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.tensorLeftIsoShift`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTensorShiftComparison`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTensorTwistComparison`

## Main statements

* `CategoryTheory.Functor.map_eq_of_comparison_of_factor`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_levelTwistPushMate_app`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [local instance] AlgebraicGeometry.Etale.leftDerivedUpperStarMonoidal
  _root_.DerivedCategory.braidedCategory'

-- As in `SmoothPurityProjectiveLineDiagonalUnitEtale`.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace CategoryTheory.Functor

variable {DP DW LP LW : Type*} [Category* DP] [Category* DW] [Category* LP] [Category* LW]
  {CP : DP ⥤ LP} {CW : DW ⥤ LW} {ae : DP ⥤ DW} {al : LP ⥤ LW}
  {TP SP : DP ⥤ DP} {TW SW : DW ⥤ DW} {HP : LP ⥤ LP} {HW : LW ⥤ LW}

/-- Let `ζP` and `ζW` be comparisons `TP ⋙ CP ≅ CP ⋙ HP` and `TW ⋙ CW ≅ CW ⋙ HW` which factor as
`θP ⋙ ρP` and `θW ⋙ ρW` through functors `SP`, `SW`. If a map `δ : ae TP ⟶ TW ae` corresponds
through `θP`, `θW` to `Ψ : ae SP ⟶ SW ae`, and `CW Ψ` is given by `ρP`, `ρW`,
`α : HP ⋙ al ⟶ al ⋙ HW` and `β : ae ⋙ CW ≅ CP ⋙ al`, then `CW δ` is given by `ζP`, `ζW`, `α`
and `β`. -/
theorem map_eq_of_comparison_of_factor (β : ae ⋙ CW ≅ CP ⋙ al) (θP : TP ≅ SP) (θW : TW ≅ SW)
    (ρP : SP ⋙ CP ≅ CP ⋙ HP) (ρW : SW ⋙ CW ≅ CW ⋙ HW) (ζP : TP ⋙ CP ≅ CP ⋙ HP)
    (ζW : TW ⋙ CW ≅ CW ⋙ HW) (hζP : ∀ X, ζP.hom.app X = CP.map (θP.hom.app X) ≫ ρP.hom.app X)
    (hζW : ∀ Y, ζW.inv.app Y = ρW.inv.app Y ≫ CW.map (θW.inv.app Y)) (α : HP ⋙ al ⟶ al ⋙ HW)
    (δ : ∀ X, ae.obj (TP.obj X) ⟶ TW.obj (ae.obj X))
    (Ψ : ∀ X, ae.obj (SP.obj X) ⟶ SW.obj (ae.obj X))
    (hδ : ∀ X, δ X ≫ θW.hom.app (ae.obj X) = ae.map (θP.hom.app X) ≫ Ψ X)
    (hΨ : ∀ X, CW.map (Ψ X) = β.hom.app (SP.obj X) ≫ al.map (ρP.hom.app X) ≫
      α.app (CP.obj X) ≫ HW.map (β.inv.app X) ≫ ρW.inv.app (ae.obj X)) (X : DP) :
    CW.map (δ X) = β.hom.app (TP.obj X) ≫ al.map (ζP.hom.app X) ≫ α.app (CP.obj X) ≫
      HW.map (β.inv.app X) ≫ ζW.inv.app (ae.obj X) := by
  have h : δ X = ae.map (θP.hom.app X) ≫ Ψ X ≫ θW.inv.app (ae.obj X) := by
    rw [← reassoc_of% (hδ X), Iso.hom_inv_id_app, Category.comp_id]
  have hβ := β.hom.naturality (θP.hom.app X)
  simp only [comp_map] at hβ
  simp only [h, map_comp, hΨ, hζP, hζW, Category.assoc, reassoc_of% hβ]

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

/-- The comparison from étale to pro-étale constant coefficients intertwines the derived tensor
product with a flat sheaf `L` with the tensor product with `M`, given an underived comparison
`i : (- ⊗ L) ⋙ Φ ≅ Φ ⋙ (- ⊗ M)` of the comparison `Φ` of sheaves: the derived tensor product with
`L[0]` is the termwise tensor product with `L`, and `i` descends termwise to derived
categories. -/
def finiteCoefficientIntrinsicDerivedComparisonTensorIsoOfIso (T : Scheme.{u})
    (A : Type u) [CommRing A] [Finite A]
    (L : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (hL : ObjectProperty.flat L) (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    (i : tensorRight L ⋙ finiteCoefficientIntrinsicComparison T A ≅
      finiteCoefficientIntrinsicComparison T A ⋙
        SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
          (A := proEtaleConstantRing T A) M) :
    (Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T).flip.obj
        ((DerivedCategory.singleFunctor _ 0).obj L) ⋙
          finiteCoefficientIntrinsicDerivedComparison T A ≅
      finiteCoefficientIntrinsicDerivedComparison T A ⋙
        (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
          (A := proEtaleConstantRing T A) M).mapDerivedCategory :=
  have : PreservesFiniteLimits (tensorRight L) := hL.2.1
  have : PreservesFiniteColimits (tensorRight L) := hL.2.2
  Functor.isoWhiskerRight (DerivedCategory.tensorRightSingleFunctorIso L hL) _ ≪≫
    Functor.mapDerivedCategoryCompIso _ _ ≪≫ Functor.mapDerivedCategoryNatIso i ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

section TwistPush

variable {b : SpTowerShriek.Base l E} (o : SpTowerShriek.Operations l E b)
  {X W : Scheme.{u}} {a : W ⟶ X} {cX : Chern l E X} {cW : Chern l E W}
  {tX : Twisting l E cX} {tW : Twisting l E cW} {p : LinePullback l E a (o.geometry a) cX cW}

/-- The level mate `levelTwistPushMate` is invertible at every object: every object is the level
`n` evaluation of a tower up to the unit of a left adjoint of level evaluation on `W` with
invertible unit. -/
theorem isIso_levelTwistPushMate_app (v : PositivePullback l E a (o.geometry a) tX tW p)
    (hX : IsUnit (l : Γ(X, ⊤))) (hW : IsUnit (l : Γ(W, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E X}
    (adj : L ⊣ SpTowerShriek.Ev l E X n) [IsIso adj.unit]
    {LW : proEtaleDerivedCategory W (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E W}
    (adjW : LW ⊣ SpTowerShriek.Ev l E W n) [IsIso adjW.unit]
    (K : proEtaleDerivedCategory W (SpTowerShriek.R l E n)) :
    IsIso ((levelTwistPushMate l E v hX hW n adj).app K) := by
  exact (NatTrans.isIso_app_iff_of_iso _ (asIso (adjW.unit.app K))).2
    (isIso_levelTwistPushMate_app_ev l E b o v hX hW n adj (LW.obj K))

end TwistPush

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} 𝚲

section Tensor

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] {T : Scheme.{u}}

/-- The comparison `N ⊗ M ≅ (M ⊗ L)[2]` on étale complexes given by `eN : N ≅ L[2]`: the
braiding and the commutation of the tensor product with the shift. -/
def tensorLeftIsoShift (N : FiniteCoefficientEtaleDerivedCategory T 𝚲)
    (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
    (eN : N ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧) :
    tensorLeft N ≅ Etale.derivedTensorRight 𝐌ₙ T ((DerivedCategory.singleFunctor _ 0).obj Lsh) ⋙
      shiftFunctor _ (2 : ℤ) :=
  (Etale.derivedTensor 𝐌ₙ T).mapIso eN ≪≫ (Etale.derivedTensorRightIsoObj 𝚲 T _).symm ≪≫
    Etale.derivedTensorRightShiftIso 𝐌ₙ _ (2 : ℤ)

/-- The termwise comparison `C((M ⊗ L)[2]) ≅ C(M)(1)[2]` given by an underived comparison
`i : (- ⊗ L) ⋙ Φ ≅ Φ ⋙ (- ⊗ L_T)`: the commutation of `C` with the shift and the termwise descent
of `i`. -/
def levelTensorShiftComparison (hT : IsUnit (l : Γ(T, ⊤))) (cT : Chern l E T)
    (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ) (hL : ObjectProperty.flat Lsh)
    (i : tensorRight Lsh ⋙ finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n) ⋙ levelTwist l E cT n) :
    (Etale.derivedTensorRight 𝐌ₙ T ((DerivedCategory.singleFunctor _ 0).obj Lsh) ⋙
        shiftFunctor _ (2 : ℤ)) ⋙
        finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hT cT n :=
  letI := (levelTwist_exact l E hT cT n).1
  letI := (levelTwist_exact l E hT cT n).2.1
  letI := (levelTwist_exact l E hT cT n).2.2
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((finiteCoefficientIntrinsicComparison T
        (SpTowerShriek.R l E n)).mapDerivedCategory.commShiftIso (2 : ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (finiteCoefficientIntrinsicDerivedComparisonTensorIsoOfIso T
      (SpTowerShriek.R l E n) Lsh hL _ i) _ ≪≫
    Functor.associator _ _ _

/-- The comparison `C(N ⊗ M) ≅ C(M)(1)[2]` of the tensor product with `N` with the level twist on
any scheme `T`, given an identification `eN : N ≅ L[2]` with a flat sheaf `L` and an underived
comparison `i : (- ⊗ L) ⋙ Φ ≅ Φ ⋙ (- ⊗ L_T)`: `tensorLeftIsoShift` followed by
`levelTensorShiftComparison`. -/
def levelTensorTwistComparison (hT : IsUnit (l : Γ(T, ⊤))) (cT : Chern l E T)
    (N : FiniteCoefficientEtaleDerivedCategory T 𝚲) (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
    (hL : ObjectProperty.flat Lsh)
    (eN : N ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)
    (i : tensorRight Lsh ⋙ finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n) ⋙ levelTwist l E cT n) :
    tensorLeft N ⋙ finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hT cT n :=
  Functor.isoWhiskerRight (tensorLeftIsoShift l E n N Lsh eN) _ ≪≫
    levelTensorShiftComparison l E n hT cT Lsh hL i

/-- The components of `levelTensorTwistComparison`. -/
theorem levelTensorTwistComparison_hom_app (hT : IsUnit (l : Γ(T, ⊤))) (cT : Chern l E T)
    (N : FiniteCoefficientEtaleDerivedCategory T 𝚲) (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
    (hL : ObjectProperty.flat Lsh)
    (eN : N ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)
    (i : tensorRight Lsh ⋙ finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n) ⋙ levelTwist l E cT n)
    (X : FiniteCoefficientEtaleDerivedCategory T 𝚲) :
    (levelTensorTwistComparison l E n hT cT N Lsh hL eN i).hom.app X =
      (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).map
          ((tensorLeftIsoShift l E n N Lsh eN).hom.app X) ≫
        (levelTensorShiftComparison l E n hT cT Lsh hL i).hom.app X :=
  rfl

/-- The components of the inverse of `levelTensorTwistComparison`. -/
theorem levelTensorTwistComparison_inv_app (hT : IsUnit (l : Γ(T, ⊤))) (cT : Chern l E T)
    (N : FiniteCoefficientEtaleDerivedCategory T 𝚲) (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
    (hL : ObjectProperty.flat Lsh)
    (eN : N ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)
    (i : tensorRight Lsh ⋙ finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n) ⋙ levelTwist l E cT n)
    (X : FiniteCoefficientEtaleDerivedCategory T 𝚲) :
    (levelTensorTwistComparison l E n hT cT N Lsh hL eN i).inv.app X =
      (levelTensorShiftComparison l E n hT cT Lsh hL i).inv.app X ≫
        (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).map
          ((tensorLeftIsoShift l E n N Lsh eN).inv.app X) :=
  rfl

end Tensor

end AlgebraicGeometry.ProEtale.SpTowerCalculus

