/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTensorRightCanonical
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistPullbackSections
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleUnitPullback

/-!
# The level twist-pullback comparison and the monoidal étale pullback, on sheaves

Let `g` be a geometry of `f : X ⟶ Y` on strict towers and `p` a pullback of the Tate lines along
it. Let `L_Y` be an étale sheaf on `Y` with an identification `e_Y : Φ_Y L_Y ≅ L_{Y,n}` of its
comparison with the level `n` Tate line, and `L_X = f^* L_Y` with the induced identification `e_X`
(`levelLineComparisonPullIso`). For the canonical comparisons `i_Y`, `i_X` of the tensor products
with `L_Y`, `L_X` with the level twists
(`finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso`), the monoidal structure of the
étale pullback `f^*(M ⊗ L_Y) ≅ f^* M ⊗ L_X` corresponds to the level twist-pullback comparison
`levelTwistPullbackIso` of sheaves, through the commutation `β₀` of the comparison `Φ` with the
pullbacks (`map_commTensorRight_inv_comp_canonicalIso_hom_app`).

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelLineComparisonPullIso`

## Main statements

* `AlgebraicGeometry.Etale.upperStar_δ_unit_tmul`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.map_commTensorRight_inv_comp_canonicalIso_hom_app`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace SheafOfModules

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- A composite of three maps of sheaves of modules on a section, computed map by map. -/
theorem comp₃_val_app {A B D F : SheafOfModules.{u} R} (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ F)
    {V : Cᵒᵖ} {s : A.val.obj V} {s₁ : B.val.obj V} {s₂ : D.val.obj V} {t : F.val.obj V}
    (ha : a.val.app V s = s₁) (hb : b.val.app V s₁ = s₂) (hc : c.val.app V s₂ = t) :
    (a ≫ b ≫ c).val.app V s = t := by
  subst ha hb hc
  rfl

end SheafOfModules

namespace AlgebraicGeometry.Etale

open Scheme Functor.LaxMonoidal Functor.OplaxMonoidal

/-- **The tensor comparison of the étale pullback on pure tensors.** The comparison
`δ : g^*(M ⊗ N) ⟶ g^* M ⊗ g^* N` sends the image of a pure tensor `x ⊗ y` under the unit of
`g^* ⊣ g_*` to the pure tensor of the images of `x` and `y`. -/
theorem upperStar_δ_unit_tmul (R : Type (u + 1)) [CommRing R] {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (M N : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) (U : Y.Etale) (x : M.obj.obj (op U))
    (y : N.obj.obj (op U)) :
    (δ (upperStar (ModuleCat.{u + 1} R) g) M N).hom.app
        (op ((MorphismProperty.Over.pullback @Etale ⊤ g).obj U))
      (((upperStarLowerStarAdjunction _ g).unit.app (M ⊗ N)).hom.app (op U)
        ((μ (sheafToPresheaf Y.smallEtaleTopology _) M N).app (op U) (x ⊗ₜ y))) =
    (μ (sheafToPresheaf Z.smallEtaleTopology _) ((upperStar _ g).obj M)
        ((upperStar _ g).obj N)).app (op ((MorphismProperty.Over.pullback @Etale ⊤ g).obj U))
      (((upperStarLowerStarAdjunction _ g).unit.app M).hom.app (op U) x ⊗ₜ
        ((upperStarLowerStarAdjunction _ g).unit.app N).hom.app (op U) y) := by
  have : (MorphismProperty.Over.pullback @Etale ⊤ g).IsContinuous
      Y.smallEtaleTopology Z.smallEtaleTopology := isContinuous_overPullback g
  let F := upperStar (ModuleCat.{u + 1} R) g
  let adj := upperStarLowerStarAdjunction (ModuleCat.{u + 1} R) g
  let i := sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)
  have h := adj.unit_app_tensor_comp_map_δ M N
  have h₂ := congr_app (μ_natural i (adj.unit.app M) (adj.unit.app N)) (op U)
  have h₃ := Functor.μ_sheafToPresheaf_app_comp_μ_sheafPushforwardContinuous_app
    (MorphismProperty.Over.pullback @Etale ⊤ g) (ModuleCat.{u + 1} R) Y.smallEtaleTopology
    Z.smallEtaleTopology (F.obj M) (F.obj N) (op U)
  have hu : (μ i M N).app (op U) ≫ (adj.unit.app (M ⊗ N)).hom.app (op U) ≫
      (δ F M N).hom.app (op ((MorphismProperty.Over.pullback @Etale ⊤ g).obj U)) =
      ((adj.unit.app M).hom.app (op U) ⊗ₘ (adj.unit.app N).hom.app (op U)) ≫
        (μ (sheafToPresheaf Z.smallEtaleTopology _) (F.obj M) (F.obj N)).app
          (op ((MorphismProperty.Over.pullback @Etale ⊤ g).obj U)) := by
    have hh := congrArg (fun q ↦ (μ i M N).app (op U) ≫ (i.map q).app (op U)) h
    simp only [Functor.map_comp, NatTrans.comp_app] at hh
    erw [hh]
    simp only [NatTrans.comp_app, Monoidal.tensorHom_app] at h₂
    erw [← Category.assoc, ← h₂, Category.assoc, h₃]
    rfl
  have hv := ConcreteCategory.congr_hom hu (x ⊗ₜ y)
  simp only [ModuleCat.comp_apply] at hv
  exact hv

end AlgebraicGeometry.Etale

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- `finiteCoefficientIntrinsicComparisonPullbackIso_inv_app_unit` on the comparison of a
section over an étale object. -/
theorem finiteCoefficientIntrinsicComparisonPullbackIso_inv_app_unit_comparisonUnitSection
    (M : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) (U : Y.Etale)
    (s : M.obj.obj (op U)) :
    ((finiteCoefficientIntrinsicComparisonPullbackIso A f).inv.app M).val.app
        (op ((proEtaleBaseChange f).obj ((toProEt Y).obj U)))
      (((proEtaleConstantRingAdjunction A f).unit.app
        ((finiteCoefficientIntrinsicComparison Y A).obj M)).val.app (op ((toProEt Y).obj U))
        (comparisonUnitSection Y A M U s)) =
    comparisonUnitSection X A ((Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).obj M)
      ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)
      (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).unit.app
        M).hom.app (op U) s) := by
  have h := finiteCoefficientIntrinsicComparisonPullbackIso_inv_app_unit A f M U s
    ((toProEt Y).obj U) (𝟙 _)
  simp only [op_id, CategoryTheory.Functor.map_id] at h
  exact h

/-- `finiteCoefficientIntrinsicComparisonPullbackIso_inv_app_unit_comparisonUnitSection` for the
commutation itself. -/
theorem finiteCoefficientIntrinsicComparisonPullbackIso_hom_app_comparisonUnitSection
    (M : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) (U : Y.Etale)
    (s : M.obj.obj (op U)) :
    ((finiteCoefficientIntrinsicComparisonPullbackIso A f).hom.app M).val.app
        (op ((proEtaleBaseChange f).obj ((toProEt Y).obj U)))
      (comparisonUnitSection X A ((Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).obj M)
        ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)
        (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).unit.app
          M).hom.app (op U) s)) =
    ((proEtaleConstantRingAdjunction A f).unit.app
      ((finiteCoefficientIntrinsicComparison Y A).obj M)).val.app (op ((toProEt Y).obj U))
      (comparisonUnitSection Y A M U s) := by
  rw [← finiteCoefficientIntrinsicComparisonPullbackIso_inv_app_unit_comparisonUnitSection]
  exact congrArg (fun k ↦ k.val.app (op ((proEtaleBaseChange f).obj ((toProEt Y).obj U)))
    (((proEtaleConstantRingAdjunction A f).unit.app
      ((finiteCoefficientIntrinsicComparison Y A).obj M)).val.app (op ((toProEt Y).obj U))
      (comparisonUnitSection Y A M U s)))
    ((finiteCoefficientIntrinsicComparisonPullbackIso A f).inv_hom_id_app M)

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {b : SpTowerShriek.Base l E} {X Y : Scheme.{u}} {f : X ⟶ Y}
  (g : SpTowerShriek.Geometry l E b f) {cY : Chern l E Y} {cX : Chern l E X}

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))

/-- The identification `Φ_X (f^* L_Y) ≅ L_{X,n}` induced by an identification
`e_Y : Φ_Y L_Y ≅ L_{Y,n}` and a pullback `p` of the Tate lines: the commutation of `Φ` with the
pullbacks, `f^* e_Y` and `levelLinePullIso`. -/
def levelLineComparisonPullIso (p : LinePullback l E f g cY cX) (n : ℕ)
    [Finite (SpTowerShriek.R l E n)] (LY : Sheaf Y.smallEtaleTopology 𝐌ₙ)
    (eY : (finiteCoefficientIntrinsicComparison Y (SpTowerShriek.R l E n)).obj LY ≅
      (SpTowerShriek.ev l E Y n).obj (lineModule l E cY)) :
    (finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).obj
        ((Etale.upperStar 𝐌ₙ f).obj LY) ≅
      (SpTowerShriek.ev l E X n).obj (lineModule l E cX) :=
  (finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).app LY ≪≫
    (proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).mapIso eY ≪≫
    levelLinePullIso l E g p n

/-- **The level twist-pullback comparison and the monoidal étale pullback.** For the canonical
comparisons `i_Y`, `i_X` of the tensor products with `L_Y` and `L_X = f^* L_Y` with the level twists
(given by `e_Y` and `levelLineComparisonPullIso`), the monoidal structure
`f^*(M ⊗ L_Y) ≅ f^* M ⊗ L_X` of the étale pullback corresponds through `i_Y`, `i_X` and the
commutation `β₀` of the comparison `Φ` with the pullbacks to the level twist-pullback comparison
`levelTwistPullbackIso`. -/
theorem map_commTensorRight_inv_comp_canonicalIso_hom_app (p : LinePullback l E f g cY cX)
    (n : ℕ) [Finite (SpTowerShriek.R l E n)] (LY : Sheaf Y.smallEtaleTopology 𝐌ₙ)
    (eY : (finiteCoefficientIntrinsicComparison Y (SpTowerShriek.R l E n)).obj LY ≅
      (SpTowerShriek.ev l E Y n).obj (lineModule l E cY))
    (M : Sheaf Y.smallEtaleTopology 𝐌ₙ) :
    (finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).map
        ((Functor.Monoidal.commTensorRight (Etale.upperStar 𝐌ₙ f) LY).inv.app M) ≫
      (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso X (SpTowerShriek.R l E n)
        ((Etale.upperStar 𝐌ₙ f).obj LY) _ (levelLineComparisonPullIso l E g p n LY eY)).hom.app
          ((Etale.upperStar 𝐌ₙ f).obj M) =
    (finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).hom.app
        (M ⊗ LY) ≫
      (proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).map
        ((finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso Y (SpTowerShriek.R l E n)
          LY _ eY).hom.app M) ≫
      (levelTwistPullbackIso l E g p n).hom.app
        ((finiteCoefficientIntrinsicComparison Y (SpTowerShriek.R l E n)).obj M) ≫
      (levelTwist l E cX n).map
        ((finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app
          M) := by
  rw [← cancel_epi ((finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n)
    f).inv.app (M ⊗ LY)), Iso.inv_hom_id_app_assoc]
  apply ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).homEquiv _ _).injective
  refine finiteCoefficientIntrinsicComparison_tensor_hom_ext Y _ M LY (fun U x y ↦ ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine ((proEtaleConstantRingAdjunction_unit_comp_map_val_app _ f _ _ _).trans ?_).trans
    (proEtaleConstantRingAdjunction_unit_comp_map_val_app _ f _ _ _).symm
  have hδ := Etale.upperStar_δ_unit_tmul (ULift.{u + 1, u} (SpTowerShriek.R l E n)) f M LY U x y
  have ha := finiteCoefficientIntrinsicComparisonPullbackIso_inv_app_unit_comparisonUnitSection
    (SpTowerShriek.R l E n) f (M ⊗ LY) U
    ((Functor.LaxMonoidal.μ (sheafToPresheaf Y.smallEtaleTopology _) M LY).app (op U) (x ⊗ₜ y))
  have hb := map_comparisonUnitSection X (SpTowerShriek.R l E n)
    ((Functor.Monoidal.commTensorRight (Etale.upperStar 𝐌ₙ f) LY).inv.app M)
    ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)
    (((Etale.upperStarLowerStarAdjunction 𝐌ₙ f).unit.app (M ⊗ LY)).hom.app (op U)
      ((Functor.LaxMonoidal.μ (sheafToPresheaf Y.smallEtaleTopology _) M LY).app (op U)
        (x ⊗ₜ y)))
  have hc := finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso_hom_app_tmul X
    (SpTowerShriek.R l E n) ((Etale.upperStar 𝐌ₙ f).obj LY) _
    (levelLineComparisonPullIso l E g p n LY eY) ((Etale.upperStar 𝐌ₙ f).obj M)
    ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)
    (((Etale.upperStarLowerStarAdjunction 𝐌ₙ f).unit.app M).hom.app (op U) x)
    (((Etale.upperStarLowerStarAdjunction 𝐌ₙ f).unit.app LY).hom.app (op U) y)
  have he : (levelLineComparisonPullIso l E g p n LY eY).hom.val.app
      (op ((toProEt X).obj ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)))
      (comparisonUnitSection X (SpTowerShriek.R l E n) ((Etale.upperStar 𝐌ₙ f).obj LY)
        ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)
        (((Etale.upperStarLowerStarAdjunction 𝐌ₙ f).unit.app LY).hom.app (op U) y)) =
      (levelLinePullIso l E g p n).hom.val.app (chart f (op ((toProEt Y).obj U)))
        (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app
          ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY))).val.app (op ((toProEt Y).obj U))
          (eY.hom.val.app (op ((toProEt Y).obj U))
            (comparisonUnitSection Y (SpTowerShriek.R l E n) LY U y))) := by
    refine SheafOfModules.comp₃_val_app _ _ _
      (finiteCoefficientIntrinsicComparisonPullbackIso_hom_app_comparisonUnitSection _ f LY U y)
      ?_ rfl
    exact (congrArg (fun k ↦ k.val.app (op ((toProEt Y).obj U))
      (comparisonUnitSection Y (SpTowerShriek.R l E n) LY U y))
      ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.naturality eY.hom)).symm
  have hr1 := (congrArg (fun k ↦ k.val.app (op ((toProEt Y).obj U))
    (comparisonUnitSection Y (SpTowerShriek.R l E n) (M ⊗ LY) U
      ((Functor.LaxMonoidal.μ (sheafToPresheaf Y.smallEtaleTopology _) M LY).app (op U)
        (x ⊗ₜ y))))
    ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.naturality
      ((finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso Y (SpTowerShriek.R l E n)
        LY _ eY).hom.app M))).symm
  have hr1' := finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso_hom_app_tmul Y
    (SpTowerShriek.R l E n) LY _ eY M U x y
  have hr2 := levelTwistPullbackIso_hom_app_unit_tmul l E g p n
    ((finiteCoefficientIntrinsicComparison Y (SpTowerShriek.R l E n)).obj M)
    (op ((toProEt Y).obj U)) (comparisonUnitSection Y (SpTowerShriek.R l E n) M U x)
    (eY.hom.val.app (op ((toProEt Y).obj U))
      (comparisonUnitSection Y (SpTowerShriek.R l E n) LY U y))
  have hr4 := finiteCoefficientIntrinsicComparisonPullbackIso_inv_app_unit_comparisonUnitSection
    (SpTowerShriek.R l E n) f M U x
  refine (SheafOfModules.comp₃_val_app _ _ _ ha (hb.trans (congrArg _ hδ))
    (hc.trans (congrArg _ he))).trans ?_
  refine (SheafOfModules.comp₃_val_app _ _ _
    (((proEtaleConstantRingAdjunction_unit_comp_map_val_app _ f _ _ _).symm.trans hr1).trans
      (congrArg (fun w ↦
        ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app _).val.app
          (op ((toProEt Y).obj U)) w) hr1')) hr2
    ((SheafOfModules.siteSheafTensorRight_map_tmul _ _ _ _ _).trans ?_)).symm
  exact congrArg (fun z ↦ SheafOfModules.siteSheafTensorTmul _ _ _ z _) hr4

end AlgebraicGeometry.ProEtale.SpTowerCalculus
