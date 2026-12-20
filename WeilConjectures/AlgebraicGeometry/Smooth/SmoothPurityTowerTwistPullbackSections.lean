/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistPullbackOrdinary
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistShiftLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.TensorCoordinates.TowerClassTensorAdjointEvaluation
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassSectionAdjoint
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.SectionComposites
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.SiteTensorPureTensors

/-!
# The level twist-pullback comparison of sheaves on evaluations of systems

Let `g` be a geometry of `f : X ⟶ Y` on strict towers, `p` a pullback of the Tate lines and `v` a
pullback of the twistings along it. At level `n`, the comparison
`levelTwistPullbackIso : f^*(M ⊗ L_{Y,n}) ≅ f^* M ⊗ L_{X,n}` of sheaves is, on the level `n`
evaluation of a system `M`, the level `n` evaluation of the comparison `v.iso` of the twists of
systems with the inverse image, read through the evaluation comparisons of the twists and of the
inverse image (`levelTwistPullbackIso_hom_app_ev`).

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistPullbackIso_hom_app_unit_tmul`: the
  adjoint of `levelTwistPullbackIso` sends `x ⊗ y` to `x ⊗ p(y)`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistPullbackIso_hom_app_ev`

## Implementation details

Both sides are maps out of the pullback of a site tensor product, hence determined by their
adjoints on pure tensors. Sections of the level `n` evaluation of a system and of the system at
level `n` are only identified up to unfolding the ring identification of the evaluation, which is
expensive for the unifier in one direction; the statements below are spelled so that only the
cheap direction occurs.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

-- The coefficient-universe smallness of the pro-étale site used by the tower calculus.
attribute [local instance 100000] SpTowerShriek.small

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

section Twist

variable {T : Scheme.{u}} {c : Chern l E T} (t : Twisting l E c) (n : ℕ)
  (M : Systems T (Arings l E T)) (U : T.ProEtᵒᵖ)

/-- The inverse of `twistEvaluationIso` sends the level pure tensor `x ⊗ y` to the pure tensor of
the twisted system. -/
theorem twistEvaluationIso_inv_app_tmul (x : ((SpTowerShriek.ev l E T n).obj M).val.obj U)
    (y : ((SpTowerShriek.ev l E T n).obj (lineModule l E c)).val.obj U) :
    HEq (((twistEvaluationIso l E t n).inv.app M).val.app U
      (SheafOfModules.siteSheafTensorTmul ((SpTowerShriek.ev l E T n).obj M)
        ((SpTowerShriek.ev l E T n).obj (lineModule l E c)) U x y))
      (pure l E c M (op (n, U.unop)) x y) := by
  have h := WeilConjectures.SemilinearSections.evaluationSiteTensorIso_hom_tmul.{u + 1, u, u + 1}
    (ProEt.topology T) (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T) n (lineModule l E c) M U
    x y
  have h' : ((WeilConjectures.SemilinearSections.evaluationSiteTensorIso.{u + 1, u, u + 1}
      (ProEt.topology T) (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T) n (lineModule l E c)
        M).inv.val.app U (SheafOfModules.siteSheafTensorTmul ((SpTowerShriek.ev l E T n).obj M)
          ((SpTowerShriek.ev l E T n).obj (lineModule l E c)) U x y)) =
      pure l E c M (op (n, U.unop)) x y := by
    rw [← h]
    exact congrArg (fun k ↦ k.val.app U (pure l E c M (op (n, U.unop)) x y))
      (WeilConjectures.SemilinearSections.evaluationSiteTensorIso.{u + 1, u, u + 1}
        (ProEt.topology T) (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T) n (lineModule l E c)
          M).hom_inv_id
  unfold twistEvaluationIso
  erw [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    eqToIso.inv, eqToHom_app, eqToHom_map, SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ConcreteCategory.comp_apply]
  exact (SheafOfModules.eqToHom_val_app_heq _ _ _).trans (heq_of_eq h')

/-- `twistEvaluationIso` sends a section of the twisted system which is the pure tensor `x ⊗ y` to
the level pure tensor `x ⊗ y`. -/
theorem twistEvaluationIso_hom_app_of_heq (x : M.val.obj (op (n, U.unop)))
    (y : (lineModule l E c).val.obj (op (n, U.unop)))
    (z : ((SpTowerShriek.ev l E T n).obj (t.equivalence.functor.obj M)).val.obj U)
    (hz : HEq z (pure l E c M (op (n, U.unop)) x y)) :
    ((twistEvaluationIso l E t n).hom.app M).val.app U z =
      SheafOfModules.siteSheafTensorTmul ((SpTowerShriek.ev l E T n).obj M)
        ((SpTowerShriek.ev l E T n).obj (lineModule l E c)) U x y := by
  have h := WeilConjectures.SemilinearSections.evaluationSiteTensorIso_hom_tmul.{u + 1, u, u + 1}
    (ProEt.topology T) (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T) n (lineModule l E c) M U
    x y
  unfold twistEvaluationIso
  erw [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    eqToIso.hom, eqToHom_app, eqToHom_map, SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ConcreteCategory.comp_apply]
  refine Eq.trans ?_ h
  congr 1
  exact eq_of_heq ((SheafOfModules.eqToHom_val_app_heq _ _ _).trans hz)

end Twist

/-- The tensor comparison of the pullback of module sheaves over the constant rings sends the unit
image of a pure tensor to the pure tensor of the unit images. -/
theorem proEtaleConstantRingPullback_δ_unit_tensorSection (A : Type u) [CommRing A]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : proEtaleRingModules Y (proEtaleConstantRing Y A))
    (U : Y.ProEtᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) :
    letI := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing Y A)
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing Y A)
    letI := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing X A)
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing X A)
    letI := proEtaleConstantRingPullbackMonoidal A f
    (Functor.OplaxMonoidal.δ (proEtaleConstantRingPullback A f) M N).val.app
        (chart f U : X.ProEtᵒᵖ)
      (((proEtaleConstantRingAdjunction A f).unit.app (M ⊗ N)).val.app U
        (WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1} (ProEt.topology Y)
          (proEtaleConstantRing Y A) M N U x y)) =
      CochainPullback.moduleTmul ((proEtaleConstantRingPullback A f).obj M)
        ((proEtaleConstantRingPullback A f).obj N) (chart f U : X.ProEtᵒᵖ)
        (((proEtaleConstantRingAdjunction A f).unit.app M).val.app U x)
        (((proEtaleConstantRingAdjunction A f).unit.app N).val.app U y) :=
  letI : RepresentablyFlat (proEtaleBaseChange f) := flat_of_preservesFiniteLimits _
  @WeilConjectures.SitePullbackMonoidal.ordinary_pure.{u + 1, u, u + 1} _ _ _ _ _
    (SpTowerShriek.small Y) (SpTowerShriek.small X) (ProEt.topology Y) (ProEt.topology X)
    (proEtaleBaseChange f) _ _ (proEtaleConstantRing Y A) (proEtaleConstantRing X A)
    (proEtaleRingDirectImageMap f _ _ (proEtaleConstantRingComparison f A))
    (proEtaleConstantRingPullback A f) _ (proEtaleConstantRingAdjunction A f) M N U.unop x y

/-- The adjoint of a map `φ : f^* M ⟶ N` of module sheaves over the constant rings, on a section:
`φ` applied to the unit image of the section. -/
theorem proEtaleConstantRingAdjunction_unit_comp_map_val_app (A : Type u) [CommRing A]
    {X Y : Scheme.{u}} (f : X ⟶ Y) {M : proEtaleRingModules Y (proEtaleConstantRing Y A)}
    {N : proEtaleRingModules X (proEtaleConstantRing X A)}
    (φ : (proEtaleConstantRingPullback A f).obj M ⟶ N) (U : Y.ProEtᵒᵖ) (s : M.val.obj U) :
    ((proEtaleConstantRingAdjunction A f).unit.app M ≫
        (proEtaleConstantRingPushforward A f).map φ).val.app U s =
      φ.val.app (chart f U : X.ProEtᵒᵖ)
        (((proEtaleConstantRingAdjunction A f).unit.app M).val.app U s) :=
  rfl

variable {b : SpTowerShriek.Base l E} {X Y : Scheme.{u}} {f : X ⟶ Y}
  (g : SpTowerShriek.Geometry l E b f) {cY : Chern l E Y} {cX : Chern l E X}

/-- The components of `levelTwistPullbackIso`: the identification of the site tensor product with
the monoidal one, the tensor comparison of `f^*`, `levelLinePullIso` and the identification back. -/
theorem levelTwistPullbackIso_hom_app (p : LinePullback l E f g cY cX) (n : ℕ)
    (N : proEtaleRingModules Y (SpTowerShriek.B l E Y n)) :
    letI := SheafOfModules.isMonoidal_W_independentCoefficients
      (proEtaleConstantRing Y (SpTowerShriek.R l E n))
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing Y (SpTowerShriek.R l E n))
    letI := SheafOfModules.isMonoidal_W_independentCoefficients
      (proEtaleConstantRing X (SpTowerShriek.R l E n))
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing X (SpTowerShriek.R l E n))
    letI := proEtaleConstantRingPullbackMonoidal (SpTowerShriek.R l E n) f
    (levelTwistPullbackIso l E g p n).hom.app N =
      (proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).map
          ((SheafOfModules.siteSheafTensorRightIso _ _).hom.app N) ≫
        Functor.OplaxMonoidal.δ (proEtaleConstantRingPullback (SpTowerShriek.R l E n) f) N
          ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY)) ≫
        ((proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).obj N ◁
          (levelLinePullIso l E g p n).hom) ≫
        (SheafOfModules.siteSheafTensorRightIso _ _).inv.app
          ((proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).obj N) := by
  simp only [levelTwistPullbackIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.Monoidal.commTensorRight,
    NatIso.ofComponents_inv_app, Functor.Monoidal.μIso_inv, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.mapIso_hom]
  rfl

/-- **The level twist-pullback comparison on pure tensors.** The adjoint of
`levelTwistPullbackIso : f^*(N ⊗ L_{Y,n}) ≅ f^* N ⊗ L_{X,n}` sends the pure tensor `x ⊗ y` to the
pure tensor of the unit image of `x` and of the image of `y` under `levelLinePullIso`. -/
theorem levelTwistPullbackIso_hom_app_unit_tmul (p : LinePullback l E f g cY cX) (n : ℕ)
    (N : proEtaleRingModules Y (SpTowerShriek.B l E Y n)) (U : Y.ProEtᵒᵖ) (x : N.val.obj U)
    (y : ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY)).val.obj U) :
    ((levelTwistPullbackIso l E g p n).hom.app N).val.app (chart f U : X.ProEtᵒᵖ)
        (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app
          ((levelTwist l E cY n).obj N)).val.app U
          (SheafOfModules.siteSheafTensorTmul N _ U x y)) =
      SheafOfModules.siteSheafTensorTmul (C := X.ProEt) _ _ (chart f U)
        (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app N).val.app U x)
        ((levelLinePullIso l E g p n).hom.val.app (chart f U : X.ProEtᵒᵖ)
          (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app
            ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY))).val.app U y)) := by
  let := SheafOfModules.isMonoidal_W_independentCoefficients
    (proEtaleConstantRing Y (SpTowerShriek.R l E n))
  let := SheafOfModules.monoidalCategory (proEtaleConstantRing Y (SpTowerShriek.R l E n))
  let := SheafOfModules.isMonoidal_W_independentCoefficients
    (proEtaleConstantRing X (SpTowerShriek.R l E n))
  let := SheafOfModules.monoidalCategory (proEtaleConstantRing X (SpTowerShriek.R l E n))
  let := proEtaleConstantRingPullbackMonoidal (SpTowerShriek.R l E n) f
  have h₁ : ((SheafOfModules.siteSheafTensorRightIso _
      ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY))).hom.app N).val.app U
        (SheafOfModules.siteSheafTensorTmul N _ U x y) =
      WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1} (ProEt.topology Y)
        (SpTowerShriek.B l E Y n) N ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY)) U x y := by
    rw [← WeilConjectures.siteSheafTensorRightIso_inv_tensorSection.{u, u + 1, u}]
    exact congrArg (fun k ↦ k.val.app U
      (WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1} (ProEt.topology Y)
        (SpTowerShriek.B l E Y n) N ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY)) U x y))
      ((SheafOfModules.siteSheafTensorRightIso _
        ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY))).inv_hom_id_app N)
  rw [levelTwistPullbackIso_hom_app]
  refine SheafOfModules.comp₄_val_app (s₁ := ?s₁) (s₂ := ?s₂) (s₃ := ?s₃) _ _ _ _
    ?ha ?hb ?hc ?hd
  case ha =>
    exact (congrArg (fun k ↦ k.val.app U (SheafOfModules.siteSheafTensorTmul N _ U x y))
      ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.naturality
        ((SheafOfModules.siteSheafTensorRightIso _
          ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY))).hom.app N))).symm.trans
      (congrArg (fun z ↦ ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app
        _).val.app U z) h₁)
  case hb => exact proEtaleConstantRingPullback_δ_unit_tensorSection _ f N _ U x y
  case hc =>
    exact (congrArg (fun k ↦ k.val.app (chart f U : X.ProEtᵒᵖ)
      (CochainPullback.moduleTmul (C := X.ProEt) _ _ (chart f U)
        (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app N).val.app U x)
        (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app
          ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY))).val.app U y)))
      (MonoidalCategory.id_tensorHom _ (levelLinePullIso l E g p n).hom).symm).trans
      (CochainPullback.moduleTmul_map _ _ _ _ _)
  case hd =>
    exact WeilConjectures.siteSheafTensorRightIso_inv_tensorSection.{u, u + 1, u} _ _ _ _ _ _ _

/-- The section adjoint of `h : g^* M ⟶ N` at level `n` is the image under the inverse of the
evaluation of the inverse image followed by `h` of the unit image of the section. -/
theorem adjointSection_eq {M : Systems Y (Arings l E Y)} {N : Systems X (Arings l E X)}
    (h : g.pull.obj M ⟶ N) (n : ℕ) (U : Y.ProEtᵒᵖ)
    (z : ((SpTowerShriek.ev l E Y n).obj M).val.obj U) :
    adjointSection l E g h n U z = ((g.ordinaryPullEvaluation n).inv.app M ≫
      (SpTowerShriek.ev l E X n).map h).val.app (chart f U : X.ProEtᵒᵖ)
        (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app
          ((SpTowerShriek.ev l E Y n).obj M)).val.app U z) :=
  congrArg (fun k ↦ k.val.app U z) (TensorCoordinates.tensorComparison_adjoint_evaluation l E g h n)

/-- `adjointSection_eq` for the section adjoint with its system carrier. -/
theorem sectionAdjoint_eq {M : Systems Y (Arings l E Y)} {N : Systems X (Arings l E X)}
    (h : g.pull.obj M ⟶ N) (n : ℕ) (U : Y.ProEtᵒᵖ)
    (z : ((SpTowerShriek.ev l E Y n).obj M).val.obj U) :
    sectionAdjoint l E g h n U z = ((SpTowerShriek.ev l E X n).map h).val.app (chart f U)
      (((g.ordinaryPullEvaluation n).inv.app M).val.app (chart f U)
        (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app
          ((SpTowerShriek.ev l E Y n).obj M)).val.app U z)) :=
  adjointSection_eq l E g h n U z

/-- The evaluation of the inverse image sends the section adjoint of the identity to the unit image
of the section. -/
theorem ordinaryPullEvaluation_hom_app_sectionAdjoint_id (M : Systems Y (Arings l E Y)) (n : ℕ)
    (U : Y.ProEtᵒᵖ) (x : ((SpTowerShriek.ev l E Y n).obj M).val.obj U) :
    ((g.ordinaryPullEvaluation n).hom.app M).val.app (chart f U : X.ProEtᵒᵖ)
        (sectionAdjoint l E g (𝟙 (g.pull.obj M)) n U x) =
      ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app
        ((SpTowerShriek.ev l E Y n).obj M)).val.app U x := by
  have e : (g.ordinaryPullEvaluation n).inv.app M ≫
      (SpTowerShriek.ev l E X n).map (𝟙 (g.pull.obj M)) ≫
      (g.ordinaryPullEvaluation n).hom.app M = 𝟙 _ := by
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
  exact (congrArg (fun z ↦ ((g.ordinaryPullEvaluation n).hom.app M).val.app
    (chart f U : X.ProEtᵒᵖ) z) (adjointSection_eq l E g (𝟙 _) n U x)).trans
    (congrArg (fun k ↦ k.val.app (chart f U : X.ProEtᵒᵖ)
      (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app
        ((SpTowerShriek.ev l E Y n).obj M)).val.app U x)) e)

variable {g} {tY : Twisting l E cY} {tX : Twisting l E cX} {p : LinePullback l E f g cY cX}

/-- `twistEvaluationIso` sends the section adjoint of `v.iso` at a pure tensor `x ⊗ y` to the
level pure tensor of the section adjoints of the identity at `x` and of `p` at `y`: the
normalization of `v`. -/
theorem twistEvaluationIso_hom_app_sectionAdjoint (v : PositivePullback l E f g tY tX p)
    (n : ℕ) (M : Systems Y (Arings l E Y)) (U : Y.ProEtᵒᵖ) (x : M.val.obj (op (n, U.unop)))
    (y : (lineModule l E cY).val.obj (op (n, U.unop)))
    (w : ((SpTowerShriek.ev l E Y n).obj (tY.equivalence.functor.obj M)).val.obj U)
    (hw : HEq w (pure l E cY M (op (n, U.unop)) x y)) :
    ((twistEvaluationIso l E tX n).hom.app (g.pull.obj M)).val.app (chart f U)
        (sectionAdjoint l E g (v.iso.hom.app M) n U w) =
      SheafOfModules.siteSheafTensorTmul ((SpTowerShriek.ev l E X n).obj (g.pull.obj M))
        ((SpTowerShriek.ev l E X n).obj (lineModule l E cX)) (chart f U)
        (sectionAdjoint l E g (𝟙 (g.pull.obj M)) n U x) (sectionAdjoint l E g p.iso.hom n U y) :=
  twistEvaluationIso_hom_app_of_heq l E tX n (g.pull.obj M) (chart f U) _ _ _
    ((sectionAdjoint_heq l E g (v.iso.hom.app M) n U w).trans
      (v.normalization M n U x y w _ _ hw (sectionAdjoint_heq l E g (𝟙 (g.pull.obj M)) n U x)
        (sectionAdjoint_heq l E g p.iso.hom n U y)))

/-- **The level twist-pullback comparison on evaluations of systems.** On the level `n` evaluation
of a system `M`, `levelTwistPullbackIso` is the level `n` evaluation of the comparison `v.iso` of
the twists of systems with the inverse image, read through the evaluation comparisons of the twists
(`twistEvaluationIso`) and of the inverse image (`ordinaryPullEvaluation`). -/
theorem levelTwistPullbackIso_hom_app_ev (v : PositivePullback l E f g tY tX p) (n : ℕ)
    (M : Systems Y (Arings l E Y)) :
    (levelTwistPullbackIso l E g p n).hom.app ((SpTowerShriek.ev l E Y n).obj M) =
      (proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).map
          ((twistEvaluationIso l E tY n).inv.app M) ≫
        (g.ordinaryPullEvaluation n).inv.app (tY.equivalence.functor.obj M) ≫
        (SpTowerShriek.ev l E X n).map (v.iso.hom.app M) ≫
        (twistEvaluationIso l E tX n).hom.app (g.pull.obj M) ≫
        (levelTwist l E cX n).map ((g.ordinaryPullEvaluation n).hom.app M) := by
  apply ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).homEquiv _ _).injective
  apply SheafOfModules.siteSheafTensorRight_obj_hom_ext
  intro U x y
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine ((proEtaleConstantRingAdjunction_unit_comp_map_val_app _ f _ U _).trans ?_).trans
    (proEtaleConstantRingAdjunction_unit_comp_map_val_app _ f _ U _).symm
  refine (levelTwistPullbackIso_hom_app_unit_tmul l E g p n _ U x y).trans ?_
  have hw := twistEvaluationIso_inv_app_tmul l E tY n M U x y
  have hx := ordinaryPullEvaluation_hom_app_sectionAdjoint_id l E g M n U x
  have hd := twistEvaluationIso_hom_app_sectionAdjoint l E v n M U x y
    (((twistEvaluationIso l E tY n).inv.app M).val.app U
      (SheafOfModules.siteSheafTensorTmul _ _ U x y)) hw
  have hc := sectionAdjoint_eq l E g (v.iso.hom.app M) n U
    (((twistEvaluationIso l E tY n).inv.app M).val.app U
      (SheafOfModules.siteSheafTensorTmul _ _ U x y))
  have ha : ((proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).map
      ((twistEvaluationIso l E tY n).inv.app M)).val.app (chart f U)
        (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app _).val.app U
          (SheafOfModules.siteSheafTensorTmul _ _ U x y)) =
      ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app
        ((SpTowerShriek.ev l E Y n).obj (tY.equivalence.functor.obj M))).val.app U
        (((twistEvaluationIso l E tY n).inv.app M).val.app U
          (SheafOfModules.siteSheafTensorTmul _ _ U x y)) :=
    (congrArg (fun k ↦ k.val.app U (SheafOfModules.siteSheafTensorTmul _ _ U x y))
      ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.naturality
        ((twistEvaluationIso l E tY n).inv.app M))).symm
  symm
  refine SheafOfModules.comp₅_val_app (s₁ := ?s₁) (s₂ := ?s₂) (s₃ := ?s₃) (s₄ := ?s₄)
    _ _ _ _ _ ?ha ?hb ?hc ?hd ?he
  case ha => exact ha
  case hb => exact rfl
  case hc => exact rfl
  case hd => erw [← hc, hd]
  case he =>
    refine (SheafOfModules.siteSheafTensorRight_map_tmul _ _ _ _ _).trans ?_
    erw [hx, sectionAdjoint_eq l E g p.iso.hom n U y]
    rfl

end AlgebraicGeometry.ProEtale.SpTowerCalculus
