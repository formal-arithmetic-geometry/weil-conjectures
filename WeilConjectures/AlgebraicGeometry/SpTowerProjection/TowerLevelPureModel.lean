/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorTransport

/-!
# Unit normalization of ordinary pullback tensor comparisons

An ordinary tensor comparison `f^*(M ⊗ N) ≅ f^*M ⊗ f^*N` of the constant-ring pullback is
*unit pure* (`AlgebraicGeometry.ProEtale.SpTowerProjection.UnitTensorPure`) if it sends the
image of a pure tensor `x ⊗ y` under the adjunction unit to the pure tensor of the images of `x`
and `y`. Such a comparison is unique.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerProjection.unitTensorPure_unique`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme

section HomExt

open WeilConjectures.SemilinearSections

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{u + 1})

open MonoidalCategory in
/-- Two morphisms out of the ordinary sheaf tensor product agreeing on pure tensor sections are
equal. -/
theorem ordinaryTensor_hom_ext
    (M N H : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1} J R)
    {f g : ordinaryTensor.{u + 1, u, u + 1} J R M N ⟶ H}
    (h : ∀ U x y, f.val.app U (tensorSection.{u + 1, u, u + 1} J R M N U x y) =
      g.val.app U (tensorSection.{u + 1, u, u + 1} J R M N U x y)) : f = g := by
  let := SheafOfModules.isMonoidal_W_independentCoefficients R
  let := SheafOfModules.monoidalCategory R
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 (ring.{u + 1, u, u + 1} J R).obj)
  apply (cancel_epi (SheafOfModules.tensorObjIsoSheafification M N).inv).mp
  apply (adj.homEquiv (M.val ⊗ N.val) H).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact h U x y

end HomExt

section Pure

open WeilConjectures.SemilinearSections

variable (A : Type u) [CommRing A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- An ordinary tensor comparison `μ` of a left adjoint `L` of the constant-ring direct image is
*unit pure* if it sends `η (x ⊗ y)` to `η x ⊗ η y`, where `η` is the unit of the adjunction. -/
def AdjunctionTensorPure
    {L : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology Y) (proEtaleConstantRing Y A) ⥤
      WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology X) (proEtaleConstantRing X A)}
    (adj : L ⊣ proEtaleConstantRingPushforward A f)
    (μ : ∀ M N : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology Y) (proEtaleConstantRing Y A),
      L.obj (ordinaryTensor.{u + 1, u, u + 1} _ _ M N) ≅
        ordinaryTensor.{u + 1, u, u + 1} _ _ (L.obj M) (L.obj N)) : Prop :=
  ∀ (M N : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (ProEt.topology Y) (proEtaleConstantRing Y A)) (V : Y.ProEt)
    (x : M.val.obj (op V)) (y : N.val.obj (op V)),
    (μ M N).hom.val.app (op ((proEtaleBaseChange f).obj V))
        ((adj.unit.app (ordinaryTensor.{u + 1, u, u + 1} _ _ M N)).val.app (op V)
          (tensorSection.{u + 1, u, u + 1} _ _ M N (op V) x y)) =
      tensorSection.{u + 1, u, u + 1} _ _ _ _ (op ((proEtaleBaseChange f).obj V))
        ((adj.unit.app M).val.app (op V) x) ((adj.unit.app N).val.app (op V) y)

/-- An ordinary tensor comparison of the constant-ring pullback is *unit pure* if it sends
`η (x ⊗ y)` to `η x ⊗ η y`, where `η` is the unit of the constant-ring adjunction. -/
abbrev UnitTensorPure
    (μ : ∀ M N : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology Y) (proEtaleConstantRing Y A),
      (proEtaleConstantRingPullback A f).obj (ordinaryTensor.{u + 1, u, u + 1} _ _ M N) ≅
        ordinaryTensor.{u + 1, u, u + 1} _ _
          ((proEtaleConstantRingPullback A f).obj M)
          ((proEtaleConstantRingPullback A f).obj N)) : Prop :=
  AdjunctionTensorPure A f (proEtaleConstantRingAdjunction A f) μ

/-- A unit pure ordinary tensor comparison is unique. -/
theorem adjunctionTensorPure_unique
    {L : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology Y) (proEtaleConstantRing Y A) ⥤
      WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology X) (proEtaleConstantRing X A)}
    (adj : L ⊣ proEtaleConstantRingPushforward A f)
    {μ μ' : ∀ M N : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology Y) (proEtaleConstantRing Y A),
      L.obj (ordinaryTensor.{u + 1, u, u + 1} _ _ M N) ≅
        ordinaryTensor.{u + 1, u, u + 1} _ _ (L.obj M) (L.obj N)}
    (hμ : AdjunctionTensorPure A f adj μ) (hμ' : AdjunctionTensorPure A f adj μ') :
    μ = μ' := by
  funext M N
  apply Iso.ext
  apply (adj.homEquiv _ _).injective
  apply ordinaryTensor_hom_ext
  intro U x y
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact (hμ M N U.unop x y).trans (hμ' M N U.unop x y).symm

/-- A unit pure ordinary tensor comparison of the constant-ring pullback is unique. -/
theorem unitTensorPure_unique
    {μ μ' : ∀ M N : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology Y) (proEtaleConstantRing Y A),
      (proEtaleConstantRingPullback A f).obj (ordinaryTensor.{u + 1, u, u + 1} _ _ M N) ≅
        ordinaryTensor.{u + 1, u, u + 1} _ _
          ((proEtaleConstantRingPullback A f).obj M)
          ((proEtaleConstantRingPullback A f).obj N)}
    (hμ : UnitTensorPure A f μ) (hμ' : UnitTensorPure A f μ') : μ = μ' :=
  adjunctionTensorPure_unique A f _ hμ hμ'

end Pure
section InverseImage

open WeilConjectures.SemilinearSections MonoidalCategory

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{u + 1})

/-- Pure tensors are compatible with restriction. -/
theorem tensorSection_restrict
    (M N : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1} J R)
    {U V : Cᵒᵖ} (f : U ⟶ V) (x : M.val.obj U) (y : N.val.obj U) :
    (ordinaryTensor.{u + 1, u, u + 1} J R M N).val.map f
        (tensorSection.{u + 1, u, u + 1} J R M N U x y) =
      tensorSection.{u + 1, u, u + 1} J R M N V (M.val.map f x) (N.val.map f y) := by
  let := SheafOfModules.isMonoidal_W_independentCoefficients R
  let := SheafOfModules.monoidalCategory R
  let a : M.val ⊗ N.val ⟶ (ordinaryTensor.{u + 1, u, u + 1} J R M N).val :=
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ring.{u + 1, u, u + 1} J R).obj)).unit.app (M.val ⊗ N.val) ≫
        (SheafOfModules.tensorObjIsoSheafification M N).inv.val
  have h := (PresheafOfModules.naturality_apply a f (x ⊗ₜ[R.obj.obj U] y)).symm
  erw [PresheafOfModules.Monoidal.tensorObj_map_tmul] at h
  exact h

/-- The pure tensor pairing `M × N ⟶ M ⊗ N` on underlying sheaves of sets. -/
def purePairing (M N : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1} J R) :
    (underlying.{u + 1, u, u + 1} J R).obj M ⊗ (underlying.{u + 1, u, u + 1} J R).obj N ⟶
      (underlying.{u + 1, u, u + 1} J R).obj (ordinaryTensor.{u + 1, u, u + 1} J R M N) :=
  ⟨{ app U := ↾(fun p ↦ tensorSection.{u + 1, u, u + 1} J R M N U p.1 p.2)
     naturality U V f := by
       ext p
       exact (tensorSection_restrict J R M N f p.1 p.2).symm }⟩

end InverseImage
section Transpose

open WeilConjectures.SemilinearSections MonoidalCategory

variable (A : Type u) [CommRing A] {X Y : Scheme.{u}} (f : X ⟶ Y)
  (I : SheafOfModules.AlgebraicInverseImage (proEtaleSheafInverseImage f (Type (u + 1)))
    (proEtaleConstantRing Y A) (proEtaleConstantRing X A))
  (adj : I.modules ⊣ proEtaleConstantRingPushforward A f)
  (pU : proEtaleConstantRingPushforward A f ⋙
      underlying.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A) ≅
    underlying.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A) ⋙
      proEtaleSheafDirectImage f (Type (u + 1)))

/-- If the module adjunction is normalized by the adjunction of the underlying sheaves of sets
(as in `WeilConjectures.SemilinearSections.GeometryBase.level_unit_underlying`), then the
underlying identification of the inverse image sends the inverse image of a section `w s` to its
image under the unit of the module adjunction. -/
theorem moduleUnderlying_inv_unit
    (hunit : ∀ M, (underlying.{u + 1, u, u + 1} _ _).map (adj.unit.app M) ≫
        pU.hom.app (I.modules.obj M) ≫
        (proEtaleSheafDirectImage f (Type (u + 1))).map (I.moduleUnderlying.hom.app M) =
      (proEtaleSheafAdjunction f (Type (u + 1))).unit.app
        ((underlying.{u + 1, u, u + 1} _ _).obj M))
    (hsec : ∀ N U x, HEq ((pU.hom.app N).hom.app U x) x)
    (P : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (ProEt.topology Y) (proEtaleConstantRing Y A))
    {Z : Sheaf (ProEt.topology Y) (Type (u + 1))}
    (w : Z ⟶ (underlying.{u + 1, u, u + 1} _ _).obj P) (V : Y.ProEt) (s : Z.obj.obj (op V)) :
    (I.moduleUnderlying.inv.app P).hom.app (op ((proEtaleBaseChange f).obj V))
        (((proEtaleSheafInverseImage f (Type (u + 1))).map w).hom.app
          (op ((proEtaleBaseChange f).obj V))
          (((proEtaleSheafAdjunction f (Type (u + 1))).unit.app Z).hom.app (op V) s)) =
      (adj.unit.app P).val.app (op V) (w.hom.app (op V) s) := by
  have h1 := congrArg (fun k ↦ k.hom.app (op V) s)
    ((proEtaleSheafAdjunction f (Type (u + 1))).unit.naturality w)
  have h2 : (proEtaleSheafAdjunction f (Type (u + 1))).unit.app
        ((underlying.{u + 1, u, u + 1} _ _).obj P) ≫
      (proEtaleSheafDirectImage f (Type (u + 1))).map (I.moduleUnderlying.inv.app P) =
      (underlying.{u + 1, u, u + 1} _ _).map (adj.unit.app P) ≫
        pU.hom.app (I.modules.obj P) := by
    rw [← hunit P, Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    simp
  have h3 := congrArg (fun k ↦ k.hom.app (op V) (w.hom.app (op V) s)) h2
  dsimp at h1 h3
  exact (congrArg (((proEtaleSheafDirectImage f (Type (u + 1))).map
    (I.moduleUnderlying.inv.app P)).hom.app (op V)) h1.symm).trans
      (h3.trans (eq_of_heq (hsec _ _ _)))

/-- **Pure tensors in transposed form.** An ordinary tensor comparison of an algebraic inverse
image which is pure on all generalized sections (`WeilConjectures.SemilinearSections.
InverseTensorPure`) is unit pure for any module adjunction normalized by the adjunction of the
underlying sheaves of sets. -/
theorem adjunctionTensorPure_of_inverseTensorPure
    (hunit : ∀ M, (underlying.{u + 1, u, u + 1} _ _).map (adj.unit.app M) ≫
        pU.hom.app (I.modules.obj M) ≫
        (proEtaleSheafDirectImage f (Type (u + 1))).map (I.moduleUnderlying.hom.app M) =
      (proEtaleSheafAdjunction f (Type (u + 1))).unit.app
        ((underlying.{u + 1, u, u + 1} _ _).obj M))
    (hsec : ∀ N U x, HEq ((pU.hom.app N).hom.app U x) x)
    (μ : ∀ M N : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology Y) (proEtaleConstantRing Y A),
      I.modules.obj (ordinaryTensor.{u + 1, u, u + 1} _ _ M N) ≅
        ordinaryTensor.{u + 1, u, u + 1} _ _ (I.modules.obj M) (I.modules.obj N))
    (hμ : InverseTensorPure.{u + 1, u, u + 1} (ProEt.topology Y) (ProEt.topology X)
      (proEtaleSheafInverseImage f (Type (u + 1))) _ _ I μ) :
    AdjunctionTensorPure A f adj μ := by
  intro M N V x y
  let Z := (underlying.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A)).obj M ⊗
    (underlying.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A)).obj N
  have h := hμ M N Z (CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.snd _ _)
    (purePairing _ _ M N) (fun _ _ ↦ rfl) (op ((proEtaleBaseChange f).obj V))
    (((proEtaleSheafAdjunction f (Type (u + 1))).unit.app Z).hom.app (op V) (x, y))
  have e1 := moduleUnderlying_inv_unit A f I adj pU hunit hsec _ (Z := Z)
    (purePairing _ _ M N) V (x, y)
  have e2 := moduleUnderlying_inv_unit A f I adj pU hunit hsec _ (Z := Z)
    (CartesianMonoidalCategory.fst _ _) V (x, y)
  have e3 := moduleUnderlying_inv_unit A f I adj pU hunit hsec _ (Z := Z)
    (CartesianMonoidalCategory.snd _ _) V (x, y)
  erw [e1, e2, e3] at h
  exact h

end Transpose
section Model

open SpTowerShriek CategoryTheory.Limits

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

private theorem levelTensorPullback_transport_unitPure (b : Base l E) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (g : Geometry l E b f) (n : ℕ)
    (C : ℕ → Sheaf (Scheme.ProEt.topology X) CommRingCat.{u + 1})
    (τC : ∀ m : ℕ, C (m + 1) ⟶ C m)
    (tg : WeilConjectures.SemilinearSections.Data.{u + 1, u, u + 1}
      (Scheme.ProEt.topology X) C τC)
    (I : SheafOfModules.AlgebraicInverseImage (proEtaleSheafInverseImage f (Type (u + 1)))
      (B l E Y n) (C n))
    [I.modules.Additive] [PreservesFiniteLimits I.modules] [PreservesFiniteColimits I.modules]
    (Rn : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (Scheme.ProEt.topology X) (C n) ⥤
      WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (Scheme.ProEt.topology Y) (B l E Y n)) (An : I.modules ⊣ Rn)
    (pU : Rn ⋙ WeilConjectures.SemilinearSections.underlying.{u + 1, u, u + 1}
        (Scheme.ProEt.topology Y) (B l E Y n) ≅
      WeilConjectures.SemilinearSections.underlying.{u + 1, u, u + 1}
        (Scheme.ProEt.topology X) (C n) ⋙ proEtaleSheafDirectImage f (Type (u + 1)))
    (hunit : ∀ M, (WeilConjectures.SemilinearSections.underlying.{u + 1, u, u + 1} _ _).map
          (An.unit.app M) ≫ pU.hom.app (I.modules.obj M) ≫
        (proEtaleSheafDirectImage f (Type (u + 1))).map (I.moduleUnderlying.hom.app M) =
      (proEtaleSheafAdjunction f (Type (u + 1))).unit.app
        ((WeilConjectures.SemilinearSections.underlying.{u + 1, u, u + 1} _ _).obj M))
    (hsec : ∀ N U x, HEq ((pU.hom.app N).hom.app U x) x)
    (lTP : ((b.calculus Y).levelClosed n).tensor ⋙
        WeilConjectures.SemilinearSections.derivedExact.{u + 1, u, u + 1, u + 1, u}
          (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (C n) I.modules ≅
      ((WeilConjectures.SemilinearSections.derivedExact.{u + 1, u, u + 1, u + 1, u}
          (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (C n) I.modules).prod
        (WeilConjectures.SemilinearSections.derivedExact.{u + 1, u, u + 1, u + 1, u}
          (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (C n) I.modules)) ⋙
        (tg.levelClosed n).tensor)
    (levelModel : WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (C n) I.modules
      ((b.calculus Y).levelClosed n) (tg.levelClosed n) ((b.calculus Y).levelTensorModels n)
      (tg.levelTensorModels n) lTP)
    (hpure : WeilConjectures.SemilinearSections.InverseTensorPure.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X)
      (proEtaleSheafInverseImage f (Type (u + 1))) _ _ I levelModel.ordinary)
    (hC : C = B l E X) (ht : HEq τC (tau l E X)) (htg : HEq tg (b.calculus X))
    (hAn : HEq
      (⟨I.modules, Rn, An⟩ :
        Σ L : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (B l E Y n) ⥤
          WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology X) (C n),
        Σ R : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology X) (C n) ⥤
          WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (B l E Y n), L ⊣ R)
      (⟨proEtaleConstantRingPullback (R l E n) f,
        proEtaleConstantRingPushforward (R l E n) f,
        proEtaleConstantRingAdjunction (R l E n) f⟩ :
        Σ L : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (B l E Y n) ⥤
          WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology X) (B l E X n),
        Σ R : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology X) (B l E X n) ⥤
          WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (B l E Y n), L ⊣ R))
    (hφ : HEq (levelTensorPullbackIso l E b g n) lTP) :
    ∃ M₀ : WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (B l E X n)
      (proEtaleConstantRingPullback (R l E n) f)
      ((b.calculus Y).levelClosed n) ((b.calculus X).levelClosed n)
      ((b.calculus Y).levelTensorModels n) ((b.calculus X).levelTensorModels n)
      (levelTensorPullbackIso l E b g n), UnitTensorPure (R l E n) f M₀.ordinary := by
  subst hC
  obtain rfl : τC = tau l E X := eq_of_heq ht
  obtain rfl : tg = b.calculus X := eq_of_heq htg
  obtain ⟨ru, ra, rm, rz, ro, Lm, mU, ma, mz, ms⟩ := I
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hAn)
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₁)
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq hφ
  refine ⟨levelModel, ?_⟩
  exact adjunctionTensorPure_of_inverseTensorPure (R l E n) f
    ⟨ru, ra, rm, rz, ro, _, mU, ma, mz, ms⟩ _ pU hunit hsec _ hpure

/-- **The unit pure model of the level tensor/pullback comparison.** The comparison
`levelTensorPullbackIso` of a tower geometry admits a tensor comparison model whose ordinary
comparison is unit pure: it sends `η (x ⊗ y)` to `η x ⊗ η y`. This is the transport of the
pure-tensor normalization `levelTensor_pure` of the underlying generic geometric calculus. -/
theorem exists_levelTensorPullbackIso_unitPureModel (b : Base l E) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (g : Geometry l E b f) (n : ℕ) :
    ∃ M₀ : WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (B l E X n)
      (proEtaleConstantRingPullback (R l E n) f)
      ((b.calculus Y).levelClosed n) ((b.calculus X).levelClosed n)
      ((b.calculus Y).levelTensorModels n) ((b.calculus X).levelTensorModels n)
      (levelTensorPullbackIso l E b g n), UnitTensorPure (R l E n) f M₀.ordinary :=
  levelTensorPullback_transport_unitPure l E b g n g.generic.coefficients
    g.generic.coefficientTransition g.generic.target (g.generic.inverseImage n)
    (g.generic.levelPush n) (g.generic.levelAdjunction n) (g.generic.levelPushUnderlying n)
    (g.generic.level_unit_underlying n) (g.levelPush_sections n)
    (g.generic.levelTensorPullback n) (g.generic.levelTensorModel n)
    (g.generic.levelTensor_pure n) g.coefficients g.transitions g.target
    (g.levelAdjunction_eq n) (levelTensorPullbackIso_heq l E b g n)

attribute [local instance 2000] CommRing.toRing in
open Functor in
/-- **Reduction of `LevelTensorCompatible` to unit purity.** Given the square `α` and the
identifications `mX`, `mY` of the tensor products, it suffices that every comparison `ψ` of the
level tensor products compatible with the pro-étale one admits a tensor comparison model whose
ordinary comparison is unit pure (`UnitTensorPure`). -/
theorem levelTensorCompatible_of_unitTensorPure (b : Base l E) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (g : Geometry l E b f) (n : ℕ)
    (α : (levelEquivalence l E Y n).functor ⋙
        Scheme.proEtaleConstantRingDerivedPullback (R l E n) f ≅
      L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f) ⋙
        (levelEquivalence l E X n).functor)
    (mX : (postcompose₂.obj (levelEquivalence l E X n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) X) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E X n).functor).obj
        (levelEquivalence l E X n).functor).obj (curry.obj (levelTensor l E b X n)))
    (mY : (postcompose₂.obj (levelEquivalence l E Y n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) Y) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E Y n).functor).obj
        (levelEquivalence l E Y n).functor).obj (curry.obj (levelTensor l E b Y n)))
    (h : ∀ ψ : levelTensor l E b Y n ⋙ Scheme.proEtaleConstantRingDerivedPullback (R l E n) f ≅
        (Scheme.proEtaleConstantRingDerivedPullback (R l E n) f).prod
          (Scheme.proEtaleConstantRingDerivedPullback (R l E n) f) ⋙ levelTensor l E b X n,
      Adjunction.ComparisonCompatible α
        (ProEtale.leftDerivedUpperStarTensorComparison
          (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f)
        (curriedComparison ψ.hom) mX mY →
      ∃ Mψ : WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
          (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (B l E X n)
          (Scheme.proEtaleConstantRingPullback (R l E n) f)
          ((b.calculus Y).levelClosed n) ((b.calculus X).levelClosed n)
          ((b.calculus Y).levelTensorModels n) ((b.calculus X).levelTensorModels n) ψ,
        UnitTensorPure (R l E n) f Mψ.ordinary) :
    LevelTensorCompatible l E b g n :=
  levelTensorCompatible_of_transport_model l E b g n α mX mY fun ψ H ↦ by
    obtain ⟨Mψ, hψ⟩ := h ψ H
    obtain ⟨M₀, h₀⟩ := exists_levelTensorPullbackIso_unitPureModel l E b g n
    exact ⟨Mψ, M₀, unitTensorPure_unique _ f hψ h₀⟩

attribute [local instance 2000] CommRing.toRing in
open Functor in
/-- **Reduction of `LevelTensorCompatible` to a unit pure compatible comparison.** If some
comparison `μ` of the level tensor products is compatible with the pro-étale one along the level
equivalences and admits a tensor comparison model with unit pure ordinary comparison, then the
level tensor/pullback comparison of `g` is compatible with the pro-étale one. -/
theorem levelTensorCompatible_of_compatible_unitTensorPure (b : Base l E) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (g : Geometry l E b f) (n : ℕ)
    (α : (levelEquivalence l E Y n).functor ⋙
        Scheme.proEtaleConstantRingDerivedPullback (R l E n) f ≅
      L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f) ⋙
        (levelEquivalence l E X n).functor)
    (mX : (postcompose₂.obj (levelEquivalence l E X n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) X) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E X n).functor).obj
        (levelEquivalence l E X n).functor).obj (curry.obj (levelTensor l E b X n)))
    (mY : (postcompose₂.obj (levelEquivalence l E Y n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) Y) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E Y n).functor).obj
        (levelEquivalence l E Y n).functor).obj (curry.obj (levelTensor l E b Y n)))
    (μ : levelTensor l E b Y n ⋙ Scheme.proEtaleConstantRingDerivedPullback (R l E n) f ≅
        (Scheme.proEtaleConstantRingDerivedPullback (R l E n) f).prod
          (Scheme.proEtaleConstantRingDerivedPullback (R l E n) f) ⋙ levelTensor l E b X n)
    (H : Adjunction.ComparisonCompatible α
        (ProEtale.leftDerivedUpperStarTensorComparison
          (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f)
        (curriedComparison μ.hom) mX mY)
    (Mμ : WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (B l E X n)
      (Scheme.proEtaleConstantRingPullback (R l E n) f)
      ((b.calculus Y).levelClosed n) ((b.calculus X).levelClosed n)
      ((b.calculus Y).levelTensorModels n) ((b.calculus X).levelTensorModels n) μ)
    (hμ : UnitTensorPure (R l E n) f Mμ.ordinary) :
    LevelTensorCompatible l E b g n := by
  obtain ⟨M₀, h₀⟩ := exists_levelTensorPullbackIso_unitPureModel l E b g n
  exact levelTensorCompatible_of_ordinary l E b g n α mX mY μ H Mμ M₀
    (unitTensorPure_unique _ f hμ h₀)

end Model

end AlgebraicGeometry.ProEtale.SpTowerProjection
