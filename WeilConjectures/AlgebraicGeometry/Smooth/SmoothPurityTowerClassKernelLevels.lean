/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistShiftLevelsAll
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTensorUnitLevelIso
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerProjectionEvaluation
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerClosedProjection
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorPullback
public import WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerPushEvaluationShift

/-!
# Levels of the diagonal kernel of a tower class

Let `e : X ⟶ Y` have a compactification `c`, let `W = Z ×_Y X` with projection `a : W ⟶ X`, and
let `Δ : X ⟶ W` be the graph of the open immersion, a closed immersion into a noetherian scheme.
A class `δ : Δ_* O_X ⟶ L_W[2]` on strict towers defines the diagonal kernel
`towerClassKernel : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers. We define its level `n` analogue
directly on level `n` complexes:
```
Ra_* RΔ_* LΔ^* M ≅ Ra_* RΔ_*(O_n ⊗ LΔ^* M) ≅ Ra_*(RΔ_* O_n ⊗ M) --δ_n ⊗ 1-->
  Ra_*(L_{W,n}[2] ⊗ M) ≅ Ra_*(M(1)[2]) ≅ (Ra_* M)(1)[2]
```

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerProjection.levelProjectionNatTrans`: the level `n`
  projection map `Rf_* K ⊗ M ⟶ Rf_*(K ⊗ Lf^* M)` of a tower geometry.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelClassKernelW`: the level `n` kernel
  `RΔ_* LΔ^* M ⟶ M(1)[2]` on `W`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelClassKernel`: the level `n` diagonal kernel
  `levelKernelSource ⟶ levelKernelTarget`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerProjection.isIso_levelProjectionNatTrans_ev`: along a closed
  immersion, the level projection map is invertible on levels of towers.
* `AlgebraicGeometry.ProEtale.SpTowerProjection.ev_map_inv_projectionNatTrans_app`: the level
  formula for the inverse of the proper projection map.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_levelTwistPushMate`: the level comparison of
  the twists with a direct image is invertible.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.ev_map_twistShiftIsoTensor_inv_app`: the level
  formula for the inverse twist-shift constraint.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Iso

variable {C : Type*} [Category* C]

/-- If `f ≫ t = a ≫ s ≫ m` for isomorphisms `f`, `s`, `m`, then `f⁻¹ ≫ a = t ≫ m⁻¹ ≫ s⁻¹`. -/
lemma inv_comp_eq_comp_inv_comp_inv {X Y Z V W : C} (f : X ≅ Y) (t : Y ⟶ Z) (a : X ⟶ V)
    (s : V ≅ W) (m : W ≅ Z) (h : f.hom ≫ t = a ≫ s.hom ≫ m.hom) :
    f.inv ≫ a = t ≫ m.inv ≫ s.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h]
  simp

end CategoryTheory.Iso

namespace CategoryTheory.NatTrans

variable {𝒲 𝒳 𝒲' 𝒳' : Type*} [Category* 𝒲] [Category* 𝒳] [Category* 𝒲'] [Category* 𝒳']
  [HasShift 𝒲 ℤ] [HasShift 𝒳 ℤ] [HasShift 𝒲' ℤ] [HasShift 𝒳' ℤ]

/-- Evaluation of a shifted kernel pushed forward along a functor. Let `E_W`, `E_X` be functors
commuting with the shifts, compared with functors `P`, `P'` by an isomorphism
`P ⋙ E_X ≅ E_W ⋙ P'` commuting with the shifts. If a morphism `κ : A ⟶ T[k]` is compared with
`κ' : A' ⟶ T'[k]` and a morphism `r : P T ⟶ Z` with `r' : P' T' ⟶ Z'`, then the morphism
`P A ⟶ P (T[k]) ≅ (P T)[k] ⟶ Z[k]`, read through isomorphisms `Z' ≅ Y' ≅ E_X Z`, is compared
with the analogous composite for `κ'` and `r'`. -/
lemma map_pushKernel_comp (k : ℤ) (EW : 𝒲 ⥤ 𝒲') (EX : 𝒳 ⥤ 𝒳') [EW.CommShift ℤ] [EX.CommShift ℤ]
    (P : 𝒲 ⥤ 𝒳) (P' : 𝒲' ⥤ 𝒳') [P.CommShift ℤ] [P'.CommShift ℤ] (pE : P ⋙ EX ≅ EW ⋙ P')
    [hpE : NatTrans.CommShift pE.hom ℤ] {A T : 𝒲} {A' T' : 𝒲'} {Z : 𝒳} {Z' Y' : 𝒳'}
    (s : EW.obj A ⟶ A') (dW : EW.obj T ⟶ T') (e₁ : Z' ≅ Y') (e₂ : Y' ≅ EX.obj Z) (κ : A ⟶ T⟦k⟧)
    (κ' : A' ⟶ T'⟦k⟧) (r : P.obj T ⟶ Z) (r' : P'.obj T' ⟶ Z')
    (hκ : EW.map κ ≫ (EW.commShiftIso k).hom.app T ≫ dW⟦k⟧' = s ≫ κ')
    (hr : EX.map r = pE.hom.app T ≫ P'.map dW ≫ r' ≫ e₁.hom ≫ e₂.hom) :
    EX.map (P.map κ ≫ (P.commShiftIso k).hom.app T ≫ r⟦k⟧') ≫
        (EX.commShiftIso k).hom.app Z ≫ e₂.inv⟦k⟧' ≫ e₁.inv⟦k⟧' =
      pE.hom.app A ≫ P'.map s ≫ P'.map κ' ≫ (P'.commShiftIso k).hom.app T' ≫ r'⟦k⟧' := by
  have h₁ := NatTrans.shift_app_comm pE.hom k T
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at h₁
  have h₂ := pE.hom.naturality κ
  have h₃ := (P'.commShiftIso k).hom.naturality dW
  have h₄ := congrArg P'.map hκ
  dsimp at h₁ h₂ h₃ h₄ ⊢
  simp only [Functor.map_comp, Category.assoc] at h₁ h₄ ⊢
  rw [Functor.commShiftIso_hom_naturality_assoc, hr]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (shiftFunctor 𝒳' k) e₂.hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id, reassoc_of% h₁, reassoc_of% h₂,
    ← reassoc_of% h₃, reassoc_of% h₄]
end CategoryTheory.NatTrans

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (b : Base l E)

/-- The level `n` projection map `Rf_* K ⊗ M ⟶ Rf_*(K ⊗ Lf^* M)` of a tower geometry `g` of
`f : X ⟶ Y`: the right adjoint projection map of the level adjunction `Lf^* ⊣ Rf_*` and of the
level tensor/pullback comparison `levelTensorPullbackIso`. -/
def levelProjectionNatTrans {X Y : Scheme.{u}} {f : X ⟶ Y} (g : Geometry l E b f) (n : ℕ)
    (K : proEtaleDerivedCategory X (R l E n)) :
    (Functor.curry.obj (levelTensor l E b Y n)).obj
        ((proEtaleConstantRingPushforward (R l E n) f).rightDerivedFunctor.obj K) ⟶
      proEtaleConstantRingDerivedPullback (R l E n) f ⋙
        (Functor.curry.obj (levelTensor l E b X n)).obj K ⋙
        (proEtaleConstantRingPushforward (R l E n) f).rightDerivedFunctor :=
  ((levelAdjunction l E f n).rightAdjointProjectionMap
    (Functor.curriedComparison (levelTensorPullbackIso l E b g n).hom)).app K

/-- On levels of towers, the level projection map is the finite proper projection map. -/
theorem levelProjectionNatTrans_app_ev {X Y : Scheme.{u}} {f : X ⟶ Y} (g : Geometry l E b f)
    (n : ℕ) (N : D l E X) (B : D l E Y) :
    (levelProjectionNatTrans l E b g n ((Ev l E X n).obj N)).app ((Ev l E Y n).obj B) =
      finiteProperMap l E b g n N B :=
  (finiteProperMap_eq_rightAdjointProjectionMap l E b g n (levelTensorPullbackIso l E b g n)
    (levelTensorPullbackIso_hom_app l E b g n) N B).symm

/-- Along a closed immersion into a noetherian scheme, the level projection map of a level of a
tower is invertible, as soon as level evaluation on the target has a left adjoint with invertible
unit. -/
theorem isIso_levelProjectionNatTrans_ev {X Y : Scheme.{u}} {f : X ⟶ Y} [IsClosedImmersion f]
    [IsNoetherian Y] (g : Geometry l E b f) (n : ℕ)
    {L : proEtaleDerivedCategory Y (R l E n) ⥤ D l E Y} (adj : L ⊣ Ev l E Y n)
    [IsIso adj.unit] (N : D l E X) :
    IsIso (levelProjectionNatTrans l E b g n ((Ev l E X n).obj N)) := by
  have (B : proEtaleDerivedCategory Y (R l E n)) :
      IsIso ((levelProjectionNatTrans l E b g n ((Ev l E X n).obj N)).app B) := by
    refine (NatTrans.isIso_app_iff_of_iso _ (asIso (adj.unit.app B))).2 ?_
    rw [Functor.comp_obj, levelProjectionNatTrans_app_ev]
    exact isIso_finiteProperMap_of_isClosedImmersion l E b g n N _
  exact NatIso.isIso_of_isIso_app _

/-- **Level formula for the inverse proper projection map.** If the proper projection map
`Rf_* M ⊗ B ⟶ Rf_*(M ⊗ f^* B)` and the level projection map at its levels are invertible, the
level `n` evaluation of the inverse of the former is the inverse of the latter, through the
evaluation comparisons of the tensor product, the inverse image and the direct image. -/
@[reassoc]
theorem ev_map_inv_projectionNatTrans_app {X Y : Scheme.{u}} {f : X ⟶ Y} (g : Geometry l E b f)
    (n : ℕ) (M : D l E X) (B : D l E Y) [IsIso ((projectionNatTrans l E b g M).app B)]
    [IsIso ((levelProjectionNatTrans l E b g n ((Ev l E X n).obj M)).app
      ((Ev l E Y n).obj B))] :
    inv ((Ev l E Y n).map ((projectionNatTrans l E b g M).app B)) ≫
        ((b.calculus Y).tensorEvaluation n).hom.app ((push l E b g).obj M, B) =
      (g.pushEvaluation n).hom.app ((tensor l E b X).obj (M, (pull l E b g).obj B)) ≫
        (proEtaleConstantRingPushforward (R l E n) f).rightDerivedFunctor.map
          (((b.calculus X).tensorEvaluation n).hom.app (M, (pull l E b g).obj B) ≫
            (levelTensor l E b X n).map (Prod.mkHom (𝟙 _) ((g.pullEvaluation n).hom.app B))) ≫
        inv ((levelProjectionNatTrans l E b g n ((Ev l E X n).obj M)).app
          ((Ev l E Y n).obj B)) ≫
        (levelTensor l E b Y n).map (Prod.mkHom ((g.pushEvaluation n).inv.app M) (𝟙 _)) := by
  have h := projectionNatTrans_evaluation l E b g n M B
  rw [← levelProjectionNatTrans_app_ev] at h
  rw [IsIso.inv_comp_eq, reassoc_of% h, IsIso.hom_inv_id_assoc, ← Functor.map_comp, prod_comp]
  simp only [Iso.hom_inv_id_app, Category.comp_id]
  erw [← prod_id, CategoryTheory.Functor.map_id, Category.comp_id]
end AlgebraicGeometry.ProEtale.SpTowerProjection

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

section Push

variable {b : SpTowerShriek.Base l E} (o : SpTowerShriek.Operations l E b)
  {X W : Scheme.{u}} {a : W ⟶ X} {cX : Chern l E X} {cW : Chern l E W}
  {tX : Twisting l E cX} {tW : Twisting l E cW} {p : LinePullback l E a (o.geometry a) cX cW}

/-- The level mate `levelTwistPushMate` of the twist comparison along a morphism of the recorded
operations is invertible, as soon as level evaluation on the source has a left adjoint with
invertible unit. -/
theorem isIso_levelTwistPushMate (v : PositivePullback l E a (o.geometry a) tX tW p)
    (hX : IsUnit (l : Γ(X, ⊤))) (hW : IsUnit (l : Γ(W, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E X}
    (adj : L ⊣ SpTowerShriek.Ev l E X n) [IsIso adj.unit]
    {L' : proEtaleDerivedCategory W (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E W}
    (adj' : L' ⊣ SpTowerShriek.Ev l E W n) [IsIso adj'.unit] :
    IsIso (levelTwistPushMate l E v hX hW n adj) := by
  have (K : proEtaleDerivedCategory W (SpTowerShriek.R l E n)) :
      IsIso ((levelTwistPushMate l E v hX hW n adj).app K) := by
    refine (NatTrans.isIso_app_iff_of_iso _ (asIso (adj'.unit.app K))).2 ?_
    exact isIso_levelTwistPushMate_app_ev l E b o v hX hW n adj _
  exact NatIso.isIso_of_isIso_app _

end Push

/-- **Level `n` of the inverse twist-shift constraint.** If `ℓ` is invertible on `X`, the level
`n` evaluation of the inverse of `twistShiftIsoTensor : T ⋙ [2] ≅ L[2] ⊗ -` is the inverse of the
level `n` constraint `levelTwistShiftIsoTensor`, through the tensor evaluation, the shift
compatibility of the evaluation, the evaluation comparison of the twists and
`lineShiftEvaluationIso`. -/
theorem ev_map_twistShiftIsoTensor_inv_app (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    (hX : IsUnit (l : Γ(X, ⊤))) {c : Chern l E X} (t : Twisting l E c) (n : ℕ)
    (N : SpTowerShriek.D l E X) :
    letI := (levelTwist_exact l E hX c n).1
    letI := (levelTwist_exact l E hX c n).2.1
    letI := (levelTwist_exact l E hX c n).2.2
    (SpTowerShriek.Ev l E X n).map ((twistShiftIsoTensor l E b c t).inv.app N) ≫
        ((SpTowerShriek.Ev l E X n).commShiftIso (2 : ℤ)).hom.app ((t.T l E).obj N) ≫
        ((derivedTwistEvaluationIso l E hX t n).hom.app N)⟦(2 : ℤ)⟧' =
      ((b.calculus X).tensorEvaluation n).hom.app ((line l E c)⟦(2 : ℤ)⟧, N) ≫
        ((b.calculus X).levelClosed n).tensor.map
          (Prod.mkHom (lineShiftEvaluationIso l E c n).inv (𝟙 _)) ≫
        (levelTwistShiftIsoTensor l E b hX c n).inv.app ((SpTowerShriek.Ev l E X n).obj N) := by
  let := (levelTwist_exact l E hX c n).1
  let := (levelTwist_exact l E hX c n).2.1
  let := (levelTwist_exact l E hX c n).2.2
  exact Iso.inv_comp_eq_comp_inv_comp_inv ((SpTowerShriek.Ev l E X n).mapIso
    ((twistShiftIsoTensor l E b c t).app N)) _ _ ((levelTwistShiftIsoTensor l E b hX c n).app _)
    (((b.calculus X).levelClosed n).tensor.mapIso ((lineShiftEvaluationIso l E c n).prod
      (Iso.refl _))) ((ev_map_twistShiftIsoTensor_hom_app l E b hX t n N).trans
      (Category.assoc _ _ _).symm)

variable {X Y : Scheme.{u}} {e : X ⟶ Y} (c : Compactification e)
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
  [IsClosedImmersion c.selfGraph] [IsNoetherian (pullback c.g e)]

/-- The level `n` image `RΔ_* O_n ⟶ L_{W,n}[2]` of a class `δ : Δ_* O ⟶ L_W[2]` on strict
towers. -/
def levelClassImage {cW : Chern l E (pullback c.g e)}
    (δ : (SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) (n : ℕ) :
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.selfGraph).rightDerivedFunctor.obj
        ((SpTowerShriek.Ev l E X n).obj (unit X (Arings l E X))) ⟶
      ((DerivedCategory.singleFunctor _ 0).obj
        ((SpTowerShriek.ev l E (pullback c.g e) n).obj (lineModule l E cW)))⟦(2 : ℤ)⟧ :=
  ((o.geometry c.selfGraph).pushEvaluation n).inv.app (unit X (Arings l E X)) ≫
    (SpTowerShriek.Ev l E (pullback c.g e) n).map δ ≫ (lineShiftEvaluationIso l E cW n).inv

/-- The level `n` kernel `RΔ_* LΔ^* M ⟶ M(1)[2]` on level `n` complexes on `W` of a class
`δ : Δ_* O ⟶ L_W[2]` on strict towers:
`RΔ_* LΔ^* M ≅ RΔ_*(O_n ⊗ LΔ^* M) ≅ RΔ_* O_n ⊗ M ⟶ L_{W,n}[2] ⊗ M ≅ M(1)[2]`. -/
def levelClassKernelW (hW : IsUnit (l : Γ(pullback c.g e, ⊤))) {cW : Chern l E (pullback c.g e)}
    (δ : (SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) (n : ℕ)
    {LX : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E X}
    (adjX : LX ⊣ SpTowerShriek.Ev l E X n) [IsIso adjX.unit]
    {LW : proEtaleDerivedCategory (pullback c.g e) (SpTowerShriek.R l E n) ⥤
      SpTowerShriek.D l E (pullback c.g e)}
    (adjW : LW ⊣ SpTowerShriek.Ev l E (pullback c.g e) n) [IsIso adjW.unit] :
    letI := (levelTwist_exact l E hW cW n).1
    letI := (levelTwist_exact l E hW cW n).2.1
    letI := (levelTwist_exact l E hW cW n).2.2
    proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph ⋙
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.selfGraph).rightDerivedFunctor ⟶
      (levelTwist l E cW n).mapDerivedCategory ⋙ shiftFunctor _ (2 : ℤ) :=
  haveI := SpTowerProjection.isIso_levelProjectionNatTrans_ev l E b (o.geometry c.selfGraph) n
    adjW (unit X (Arings l E X))
  Functor.whiskerLeft (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph)
      (Functor.whiskerRight (levelTensorUnitIso l E b X n adjX).inv
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          c.selfGraph).rightDerivedFunctor) ≫
    inv (SpTowerProjection.levelProjectionNatTrans l E b (o.geometry c.selfGraph) n
      ((SpTowerShriek.Ev l E X n).obj (unit X (Arings l E X)))) ≫
    (Functor.curry.obj ((b.calculus (pullback c.g e)).levelClosed n).tensor).map
      (levelClassImage l E c b o δ n) ≫
    (levelTwistShiftIsoTensor l E b hW cW n).inv

/-- **The level `n` diagonal kernel of a tower class.** The level `n` diagonal kernel
`Ra_* RΔ_* LΔ^* M ⟶ (Ra_* M)(1)[2]` of a class `δ : Δ_* O ⟶ L_W[2]` on strict towers: the direct
image along `a` of `levelClassKernelW`, followed by the comparisons of the direct image with the
shift and the inverse of the level comparison `levelTwistPushMate` of the twists. -/
def levelClassKernel (hX : IsUnit (l : Γ(X, ⊤))) (hW : IsUnit (l : Γ(pullback c.g e, ⊤)))
    {cX : Chern l E X} {cW : Chern l E (pullback c.g e)}
    {tX : Twisting l E cX} {tW : Twisting l E cW}
    {p : LinePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) cX cW}
    (v : PositivePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) tX tW p)
    (δ : (SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) (n : ℕ)
    {LX : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E X}
    (adjX : LX ⊣ SpTowerShriek.Ev l E X n) [IsIso adjX.unit]
    {LW : proEtaleDerivedCategory (pullback c.g e) (SpTowerShriek.R l E n) ⥤
      SpTowerShriek.D l E (pullback c.g e)}
    (adjW : LW ⊣ SpTowerShriek.Ev l E (pullback c.g e) n) [IsIso adjW.unit] :
    levelKernelSource l E c n ⟶ levelKernelTarget l E c hX cX n :=
  letI := (levelTwist_exact l E hW cW n).1
  letI := (levelTwist_exact l E hW cW n).2.1
  letI := (levelTwist_exact l E hW cW n).2.2
  letI := (levelTwist_exact l E hX cX n).1
  letI := (levelTwist_exact l E hX cX n).2.1
  letI := (levelTwist_exact l E hX cX n).2.2
  haveI := isIso_levelTwistPushMate l E o v hX hW n adjX adjW
  Functor.whiskerRight (levelClassKernelW l E c b o hW δ n adjX adjW)
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
        (pullback.snd c.g e)).rightDerivedFunctor ≫
    Functor.whiskerLeft (levelTwist l E cW n).mapDerivedCategory
      ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
        (pullback.snd c.g e)).rightDerivedFunctor.commShiftIso (2 : ℤ)).hom ≫
    Functor.whiskerRight (inv (levelTwistPushMate l E v hX hW n adjX)) (shiftFunctor _ (2 : ℤ))

/-- `levelClassKernel` on a level `n` complex, as a composite. -/
theorem levelClassKernel_app (hX : IsUnit (l : Γ(X, ⊤))) (hW : IsUnit (l : Γ(pullback c.g e, ⊤)))
    {cX : Chern l E X} {cW : Chern l E (pullback c.g e)}
    {tX : Twisting l E cX} {tW : Twisting l E cW}
    {p : LinePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) cX cW}
    (v : PositivePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) tX tW p)
    (δ : (SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) (n : ℕ)
    {LX : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E X}
    (adjX : LX ⊣ SpTowerShriek.Ev l E X n) [IsIso adjX.unit]
    {LW : proEtaleDerivedCategory (pullback c.g e) (SpTowerShriek.R l E n) ⥤
      SpTowerShriek.D l E (pullback c.g e)}
    (adjW : LW ⊣ SpTowerShriek.Ev l E (pullback c.g e) n) [IsIso adjW.unit]
    (K : proEtaleDerivedCategory (pullback c.g e) (SpTowerShriek.R l E n)) :
    letI := (levelTwist_exact l E hW cW n).1
    letI := (levelTwist_exact l E hW cW n).2.1
    letI := (levelTwist_exact l E hW cW n).2.2
    letI := (levelTwist_exact l E hX cX n).1
    letI := (levelTwist_exact l E hX cX n).2.1
    letI := (levelTwist_exact l E hX cX n).2.2
    haveI := isIso_levelTwistPushMate l E o v hX hW n adjX adjW
    (levelClassKernel l E c b o hX hW v δ n adjX adjW).app K =
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
          ((levelClassKernelW l E c b o hW δ n adjX adjW).app K) ≫
        ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.commShiftIso (2 : ℤ)).hom.app
          ((levelTwist l E cW n).mapDerivedCategory.obj K) ≫
        ((inv (levelTwistPushMate l E v hX hW n adjX)).app K)⟦(2 : ℤ)⟧' :=
  rfl

end AlgebraicGeometry.ProEtale.SpTowerCalculus
