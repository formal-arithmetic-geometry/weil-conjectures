/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerCompactSupportProjectionFormulaCore

/-!
# The level tensor/pullback comparison of a tower geometry

For a tower geometry `g` of `f : X ⟶ Y`, the level comparison
`SpTowerProjection.levelPullTensor` of the tensor product of levels of towers with the derived
pullback extends to a natural comparison of the level `n` tensor products: the level tensor
pullback of the generic geometric calculus underlying `g`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerProjection.levelTensorPullbackIso`
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 4096

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The level tensor/pullback comparison of a generic geometric calculus, transported along
identifications of its coefficients, pullback and level adjunction with those of a tower geometry,
together with its agreement with `levelPullTensor` on levels of towers. -/
def levelTensorPullbackTransport (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ)
    (C : ℕ → Sheaf (Scheme.ProEt.topology X) CommRingCat.{u + 1})
    (τC : ∀ m : ℕ, C (m + 1) ⟶ C m)
    (tg : WeilConjectures.SemilinearSections.Data.{u + 1, u, u + 1}
      (Scheme.ProEt.topology X) C τC)
    (Pg : S l E Y ⥤ WeilConjectures.SemilinearSections.Systems.{u + 1, u, u + 1}
      (Scheme.ProEt.topology X) C τC)
    [Pg.Additive] [PreservesFiniteLimits Pg] [PreservesFiniteColimits Pg]
    (Ln : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (B l E Y n) ⥤
      WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (Scheme.ProEt.topology X) (C n))
    [Ln.Additive] [PreservesFiniteLimits Ln] [PreservesFiniteColimits Ln]
    (Rn : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (Scheme.ProEt.topology X) (C n) ⥤
      WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (Scheme.ProEt.topology Y) (B l E Y n)) (An : Ln ⊣ Rn)
    (tP : (b.calculus Y).closed.tensor ⋙ Pg.mapDerivedCategory ≅
      (Pg.mapDerivedCategory.prod Pg.mapDerivedCategory) ⋙ tg.closed.tensor)
    (lTP : ((b.calculus Y).levelClosed n).tensor ⋙
        WeilConjectures.SemilinearSections.derivedExact.{u + 1, u, u + 1, u + 1, u}
          (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (C n) Ln ≅
      ((WeilConjectures.SemilinearSections.derivedExact.{u + 1, u, u + 1, u + 1, u}
          (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (C n) Ln).prod
        (WeilConjectures.SemilinearSections.derivedExact.{u + 1, u, u + 1, u + 1, u}
          (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (C n) Ln)) ⋙
        (tg.levelClosed n).tensor)
    (pg : Pg.mapDerivedCategory ⋙
        WeilConjectures.SemilinearSections.e.{u + 1, u, u + 1} (Scheme.ProEt.topology X) C τC n ≅
      Ev l E Y n ⋙ WeilConjectures.SemilinearSections.derivedExact.{u + 1, u, u + 1, u + 1, u}
          (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (C n) Ln)
    (heval : ∀ M P : D l E Y,
      (WeilConjectures.SemilinearSections.e.{u + 1, u, u + 1} (Scheme.ProEt.topology X) C τC n).map
          (tP.hom.app (M, P)) ≫
        (tg.tensorEvaluation n).hom.app (Pg.mapDerivedCategory.obj M, Pg.mapDerivedCategory.obj P) ≫
        (tg.levelClosed n).tensor.map (Prod.mkHom (pg.hom.app M) (pg.hom.app P)) =
      pg.hom.app ((b.calculus Y).closed.tensor.obj (M, P)) ≫
        (WeilConjectures.SemilinearSections.derivedExact.{u + 1, u, u + 1, u + 1, u}
          (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (C n) Ln).map
            (((b.calculus Y).tensorEvaluation n).hom.app (M, P)) ≫
        lTP.hom.app ((Ev l E Y n).obj M, (Ev l E Y n).obj P))
    (hC : C = B l E X) (ht : HEq τC (tau l E X)) (htg : HEq tg (b.calculus X))
    (hP : HEq g.pull Pg) (hp : HEq (g.pullEvaluation n) pg) (hT : HEq g.tensorPullback tP)
    (hAn : HEq
      (⟨Ln, Rn, An⟩ :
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
            (Scheme.ProEt.topology Y) (B l E Y n), L ⊣ R)) :
    { φ : levelTensor l E b Y n ⋙ proEtaleConstantRingDerivedPullback (R l E n) f ≅
        (proEtaleConstantRingDerivedPullback (R l E n) f).prod
          (proEtaleConstantRingDerivedPullback (R l E n) f) ⋙ levelTensor l E b X n //
      ∀ N₀ B : D l E Y, φ.hom.app ((Ev l E Y n).obj N₀, (Ev l E Y n).obj B) =
        (levelPullTensor l E b g n N₀ B).hom } := by
  subst hC
  obtain rfl : τC = tau l E X := eq_of_heq ht
  obtain rfl : tg = b.calculus X := eq_of_heq htg
  obtain rfl : g.pull = Pg := eq_of_heq hP
  obtain rfl : Ln = proEtaleConstantRingPullback (R l E n) f :=
    congrArg Sigma.fst (eq_of_heq hAn)
  obtain rfl : g.pullEvaluation n = pg := eq_of_heq hp
  obtain rfl : g.tensorPullback = tP := eq_of_heq hT
  refine ⟨lTP, fun N₀ B ↦ ?_⟩
  have h := heval N₀ B
  dsimp only [levelPullTensor]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom,
    Iso.prod_hom]
  erw [h, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]


/-- **The level tensor/pullback comparison.** For a tower geometry `g` of `f : X ⟶ Y`, the
natural comparison `Lf^*(K ⊗ M) ≅ Lf^*K ⊗ Lf^*M` of the level `n` tensor products given by the
level tensor pullback of the generic geometric calculus underlying `g`. It agrees with
`levelPullTensor` on levels of towers (`levelTensorPullbackIso_hom_app`). -/
def levelTensorPullbackIso (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ) :
    levelTensor l E b Y n ⋙ proEtaleConstantRingDerivedPullback (R l E n) f ≅
      (proEtaleConstantRingDerivedPullback (R l E n) f).prod
        (proEtaleConstantRingDerivedPullback (R l E n) f) ⋙ levelTensor l E b X n :=
  (levelTensorPullbackTransport l E b g n g.generic.coefficients
    g.generic.coefficientTransition g.generic.target g.generic.pull
    (g.generic.inverseImage n).modules (g.generic.levelPush n) (g.generic.levelAdjunction n)
    g.generic.tensorPullback (g.generic.levelTensorPullback n) (g.generic.pullEvaluation n)
    (g.generic.tensorPullback_evaluation n) g.coefficients g.transitions g.target g.pull_eq
    (g.pullEvaluation_eq n) g.tensorPullback_eq (g.levelAdjunction_eq n)).1

/-- The comparison `levelTensorPullbackIso` agrees with `levelPullTensor` on levels of towers. -/
theorem levelTensorPullbackIso_hom_app (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ) (N₀ B : D l E Y) :
    (levelTensorPullbackIso l E b g n).hom.app ((Ev l E Y n).obj N₀, (Ev l E Y n).obj B) =
      (levelPullTensor l E b g n N₀ B).hom :=
  (levelTensorPullbackTransport l E b g n g.generic.coefficients
    g.generic.coefficientTransition g.generic.target g.generic.pull
    (g.generic.inverseImage n).modules (g.generic.levelPush n) (g.generic.levelAdjunction n)
    g.generic.tensorPullback (g.generic.levelTensorPullback n) (g.generic.pullEvaluation n)
    (g.generic.tensorPullback_evaluation n) g.coefficients g.transitions g.target g.pull_eq
    (g.pullEvaluation_eq n) g.tensorPullback_eq (g.levelAdjunction_eq n)).2 N₀ B

end AlgebraicGeometry.ProEtale.SpTowerProjection
