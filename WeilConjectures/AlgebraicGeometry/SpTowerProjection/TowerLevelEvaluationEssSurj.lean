/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerFiniteProperProjection
public import WeilConjectures.Algebra.Homology.System.SystemSingleDerivedEvaluation
public import WeilConjectures.Algebra.Homology.System.SystemEvaluationTopos
public import WeilConjectures.SixFunctors.TensorModelUniqueness.TensorComparisonModelUniqueness

/-!
# Level evaluation of strict systems is essentially surjective

The derived level `n` evaluation `e_n : D(Systems) ⥤ D(Mod(B n))` of strict semilinear systems
is essentially surjective: the ordinary singleton extension of a module sheaf at level `n` is a
section of the ordinary level `n` evaluation. Consequently, a natural comparison of the level
`n` tensor products is determined by its components at levels of towers; in particular the
level tensor/pullback comparison `SpTowerProjection.levelTensorPullbackIso` of a tower geometry
is the unique comparison extending `SpTowerProjection.levelPullTensor`. It is therefore the level
tensor pullback of the generic geometric calculus underlying `g`, and carries its tensor
comparison model; this reduces `SpTowerProjection.LevelTensorCompatible` to a comparison of
ordinary tensor comparisons.

## Main statements

* `CategoryTheory.Functor.essSurj_mapDerivedCategory_of_iso`
* `WeilConjectures.SemilinearSections.e_essSurj`
* `AlgebraicGeometry.ProEtale.SpTowerProjection.levelTensorPullbackIso_unique`
* `AlgebraicGeometry.ProEtale.SpTowerProjection.levelTensorPullbackIso_heq`: the comparison
  `levelTensorPullbackIso` is `g.generic.levelTensorPullback n`.
* `AlgebraicGeometry.ProEtale.SpTowerProjection.nonempty_levelTensorPullbackIso_model`
* `AlgebraicGeometry.ProEtale.SpTowerProjection.levelTensorCompatible_of_ordinary`
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Functor

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- An exact functor `F` admitting an additive section `G` (`G ⋙ F ≅ 𝟭`) induces an
essentially surjective functor on derived categories. -/
theorem essSurj_mapDerivedCategory_of_iso (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : B ⥤ A) [G.Additive] (e : G ⋙ F ≅ 𝟭 B) :
    F.mapDerivedCategory.EssSurj where
  mem_essImage Y :=
    ⟨DerivedCategory.Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj
      (DerivedCategory.Q.objPreimage Y)),
      ⟨F.mapDerivedCategoryFactors.app _ ≪≫
        DerivedCategory.Q.mapIso
          ((Functor.mapHomologicalComplexCompIso e (.up ℤ)).app _ ≪≫
            (Functor.mapHomologicalComplexIdIso B (.up ℤ)).app _) ≪≫
        DerivedCategory.Q.objObjPreimageIso Y⟩⟩

end CategoryTheory.Functor

namespace WeilConjectures.SemilinearSections

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe c v r

variable {C : Type c} [Category.{v} C] (J : GrothendieckTopology C)
  [EssentiallySmall.{max c v r} C]
  (B : ℕ → Sheaf J CommRingCat.{max c v r}) (τ : ∀ n : ℕ, B (n + 1) ⟶ B n)

/-- The ordinary level `n` evaluation of strict systems has an additive section: the ordinary
singleton extension at level `n`. -/
theorem exists_evaluation_section (n : ℕ) :
    ∃ (G : Mod.{c, v, max c v r} J (B n) ⥤ Systems.{c, v, max c v r} J B τ) (_ : G.Additive),
      Nonempty (G ⋙ evaluation.{c, v, max c v r} J B τ n ≅ 𝟭 _) := by
  classical
  let R := rings.{c, v, max c v r} J B τ
  let E := SheafOfModules.strictSystemSequenceEquivalence R
  have : E.functor.Additive := SheafOfModules.strictSystemToSequenceAdditive R
  let S : SheafOfModules.SystemScalarAssignment.{c, v, max c v r} (J := J) :=
    fun φ ↦ Classical.choice (SheafOfModules.nonempty_systemScalarModel φ)
  let T := SheafOfModules.systemTensorCoherence S
  let F : Mod.{c, v, max c v r} J (B n) ⥤
      SheafOfModules.StrictRingSystem.{c, v, max c v r} (J := J) R :=
    SheafOfModules.systemSingleFunctor S T R n
  have : F.Additive := SheafOfModules.systemSingleFunctorAdditive S T R n
  let β : E.inverse ⋙ SheafOfModules.systemEvaluation R n ≅
      evaluation.{c, v, max c v r} J B τ n :=
    SheafOfModules.pushforwardCongr (by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      change 𝟙 _ = (eqToHom (evaluation_ring.{c, v, max c v r} J B τ n).symm).hom.app U
      rw [ObjectProperty.eqToHom_hom, eqToHom_app]
      rfl)
  refine ⟨F ⋙ E.functor, ⟨fun {_ _} f g ↦ ?_⟩, ⟨?_⟩⟩
  · erw [Functor.comp_map, F.map_add]
    exact E.functor.map_add
  exact Functor.isoWhiskerLeft (F ⋙ E.functor) β.symm ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft F (Functor.isoWhiskerRight E.unitIso.symm _) ≪≫
    Functor.isoWhiskerLeft F (Functor.leftUnitor _) ≪≫
    SheafOfModules.systemSingleBelow S T R n (Nat.le_refl n) ≪≫ T.ordinaryUnit R n

/-- The derived level `n` evaluation of strict systems is essentially surjective. -/
theorem e_essSurj (n : ℕ) : (e.{c, v, max c v r} J B τ n).EssSurj := by
  obtain ⟨G, _, ⟨i⟩⟩ := exists_evaluation_section.{c, v, r} J B τ n
  let := evaluationAdditive.{c, v, max c v r} J B τ n
  let := evaluationLimits.{c, v, max c v r} J B τ n
  let := evaluationColimits.{c, v, max c v r} J B τ n
  let := hasDerived.{c, v, max c v r} (coefficientSequenceTopology J)
    (systemRing.{c, v, max c v r} J B τ)
  let := hasDerived.{c, v, max c v r} J (B n)
  exact Functor.essSurj_mapDerivedCategory_of_iso _ G i

end WeilConjectures.SemilinearSections

namespace CategoryTheory.NatTrans

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- A natural transformation of bifunctors `D × D ⥤ E` is determined by its components at pairs
of objects in the image of an essentially surjective functor `G : C ⥤ D`. -/
theorem ext_of_essSurj_prod (G : C ⥤ D) [G.EssSurj] {F₁ F₂ : D × D ⥤ E}
    {α β : F₁ ⟶ F₂}
    (h : ∀ a b : C, α.app (G.obj a, G.obj b) = β.app (G.obj a, G.obj b)) : α = β := by
  ext ⟨x, y⟩
  let e : (G.obj (G.objPreimage x), G.obj (G.objPreimage y)) ≅ (x, y) :=
    Iso.prod (G.objObjPreimageIso x) (G.objObjPreimageIso y)
  rw [← cancel_epi (F₁.map e.hom), α.naturality, β.naturality, h]

end CategoryTheory.NatTrans

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek

universe u

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The level `n` evaluation of towers is essentially surjective. -/
instance essSurj_Ev (T : Scheme.{u}) (n : ℕ) : (Ev l E T n).EssSurj :=
  WeilConjectures.SemilinearSections.e_essSurj.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
    (B l E T) (tau l E T) n

/-- Two natural comparisons `Lf^*(K ⊗ M) ≅ Lf^*K ⊗ Lf^*M` of the level `n` tensor products
which agree on levels of towers are equal. -/
theorem levelTensorComparison_ext (b : Base l E) {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    {φ ψ : levelTensor l E b Y n ⋙ Scheme.proEtaleConstantRingDerivedPullback (R l E n) f ≅
      (Scheme.proEtaleConstantRingDerivedPullback (R l E n) f).prod
        (Scheme.proEtaleConstantRingDerivedPullback (R l E n) f) ⋙ levelTensor l E b X n}
    (h : ∀ N₀ B : D l E Y, φ.hom.app ((Ev l E Y n).obj N₀, (Ev l E Y n).obj B) =
      ψ.hom.app ((Ev l E Y n).obj N₀, (Ev l E Y n).obj B)) : φ = ψ :=
  Iso.ext (NatTrans.ext_of_essSurj_prod (Ev l E Y n) h)

/-- **Uniqueness of the level tensor/pullback comparison.** Any natural comparison
`Lf^*(K ⊗ M) ≅ Lf^*K ⊗ Lf^*M` of the level `n` tensor products extending `levelPullTensor` is
`levelTensorPullbackIso`. -/
theorem levelTensorPullbackIso_unique (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ)
    (φ : levelTensor l E b Y n ⋙ Scheme.proEtaleConstantRingDerivedPullback (R l E n) f ≅
      (Scheme.proEtaleConstantRingDerivedPullback (R l E n) f).prod
        (Scheme.proEtaleConstantRingDerivedPullback (R l E n) f) ⋙ levelTensor l E b X n)
    (hφ : ∀ N₀ B : D l E Y, φ.hom.app ((Ev l E Y n).obj N₀, (Ev l E Y n).obj B) =
      (levelPullTensor l E b g n N₀ B).hom) :
    φ = levelTensorPullbackIso l E b g n :=
  levelTensorComparison_ext l E b f n fun N₀ B ↦ by
    rw [hφ, levelTensorPullbackIso_hom_app]

open AlgebraicGeometry.Scheme CategoryTheory.Limits

private theorem levelTensorPullback_transport_heq (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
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
        (tg.tensorEvaluation n).hom.app
          (Pg.mapDerivedCategory.obj M, Pg.mapDerivedCategory.obj P) ≫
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
            (Scheme.ProEt.topology Y) (B l E Y n), L ⊣ R))
    (φ : levelTensor l E b Y n ⋙ proEtaleConstantRingDerivedPullback (R l E n) f ≅
      (proEtaleConstantRingDerivedPullback (R l E n) f).prod
        (proEtaleConstantRingDerivedPullback (R l E n) f) ⋙ levelTensor l E b X n)
    (hφ : ∀ N₀ B : D l E Y, φ.hom.app ((Ev l E Y n).obj N₀, (Ev l E Y n).obj B) =
      (levelPullTensor l E b g n N₀ B).hom) :
    HEq φ lTP := by
  subst hC
  obtain rfl : τC = tau l E X := eq_of_heq ht
  obtain rfl : tg = b.calculus X := eq_of_heq htg
  obtain rfl : g.pull = Pg := eq_of_heq hP
  obtain rfl : Ln = proEtaleConstantRingPullback (R l E n) f :=
    congrArg Sigma.fst (eq_of_heq hAn)
  obtain rfl : g.pullEvaluation n = pg := eq_of_heq hp
  obtain rfl : g.tensorPullback = tP := eq_of_heq hT
  refine heq_of_eq (levelTensorComparison_ext l E b f n fun N₀ B ↦ ?_)
  rw [hφ]
  have h := heval N₀ B
  dsimp only [levelPullTensor]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom,
    Iso.prod_hom]
  erw [h, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- **The level tensor/pullback comparison is the one of the generic geometric calculus.** The
comparison `levelTensorPullbackIso` of a tower geometry `g` is (up to the identifications of the
coefficients and of the level pullback recorded in `g`) the level tensor pullback
`g.generic.levelTensorPullback n` of the underlying generic geometric calculus, which is pinned
by its tensor comparison model `g.generic.levelTensorModel n`. -/
theorem levelTensorPullbackIso_heq (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ) :
    HEq (levelTensorPullbackIso l E b g n) (g.generic.levelTensorPullback n) :=
  levelTensorPullback_transport_heq l E b g n g.generic.coefficients
    g.generic.coefficientTransition g.generic.target g.generic.pull
    (g.generic.inverseImage n).modules (g.generic.levelPush n) (g.generic.levelAdjunction n)
    g.generic.tensorPullback (g.generic.levelTensorPullback n) (g.generic.pullEvaluation n)
    (g.generic.tensorPullback_evaluation n) g.coefficients g.transitions g.target g.pull_eq
    (g.pullEvaluation_eq n) g.tensorPullback_eq (g.levelAdjunction_eq n)
    (levelTensorPullbackIso l E b g n) (levelTensorPullbackIso_hom_app l E b g n)

private theorem levelTensorPullback_transport_model (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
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
    (levelModel : WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (C n) Ln
      ((b.calculus Y).levelClosed n) (tg.levelClosed n) ((b.calculus Y).levelTensorModels n)
      (tg.levelTensorModels n) lTP)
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
            (Scheme.ProEt.topology Y) (B l E Y n), L ⊣ R))
    (hφ : HEq (levelTensorPullbackIso l E b g n) lTP) :
    Nonempty (WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (B l E X n)
      (proEtaleConstantRingPullback (R l E n) f)
      ((b.calculus Y).levelClosed n) ((b.calculus X).levelClosed n)
      ((b.calculus Y).levelTensorModels n) ((b.calculus X).levelTensorModels n)
      (levelTensorPullbackIso l E b g n)) := by
  subst hC
  obtain rfl : τC = tau l E X := eq_of_heq ht
  obtain rfl : tg = b.calculus X := eq_of_heq htg
  obtain rfl : Ln = proEtaleConstantRingPullback (R l E n) f :=
    congrArg Sigma.fst (eq_of_heq hAn)
  obtain rfl : levelTensorPullbackIso l E b g n = lTP := eq_of_heq hφ
  exact ⟨levelModel⟩

/-- **The tensor comparison model of the level tensor/pullback comparison.** The comparison
`levelTensorPullbackIso` of a tower geometry is the localization of a total-tensor chain map on
K-flat flat-term representatives (`WeilConjectures.SemilinearSections.TensorComparisonModel`)
for the level pullback `proEtaleConstantRingPullback`, namely the transport of
`g.generic.levelTensorModel n`. -/
theorem nonempty_levelTensorPullbackIso_model (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ) :
    Nonempty (WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (B l E X n)
      (proEtaleConstantRingPullback (R l E n) f)
      ((b.calculus Y).levelClosed n) ((b.calculus X).levelClosed n)
      ((b.calculus Y).levelTensorModels n) ((b.calculus X).levelTensorModels n)
      (levelTensorPullbackIso l E b g n)) :=
  levelTensorPullback_transport_model l E b g n g.generic.coefficients
    g.generic.coefficientTransition g.generic.target g.generic.pull
    (g.generic.inverseImage n).modules (g.generic.levelPush n) (g.generic.levelAdjunction n)
    g.generic.tensorPullback (g.generic.levelTensorPullback n) (g.generic.pullEvaluation n)
    (g.generic.levelTensorModel n) g.coefficients g.transitions g.target g.pull_eq
    (g.pullEvaluation_eq n) g.tensorPullback_eq (g.levelAdjunction_eq n)
    (levelTensorPullbackIso_heq l E b g n)

section Reduction

attribute [local instance 2000] CommRing.toRing

open Functor in
/-- **Reduction of `LevelTensorCompatible` to the ordinary tensor comparison.** Suppose that the
level equivalences carry the pro-étale tensor comparison of `Lf^*` to some natural comparison
`ψ` of the level tensor products (`CategoryTheory.Adjunction.ComparisonCompatible`), and that
`ψ` is the localization of a total-tensor chain map (a tensor comparison model `Mψ`) whose
ordinary comparison `F(M ⊗ N) ≅ F M ⊗ F N` agrees with the one of some tensor comparison model
`M₀` of `levelTensorPullbackIso`. Then the level tensor/pullback comparison of `g` is compatible
with the pro-étale one. -/
theorem levelTensorCompatible_of_ordinary (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ)
    (α : (levelEquivalence l E Y n).functor ⋙ proEtaleConstantRingDerivedPullback (R l E n) f ≅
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
    (ψ : levelTensor l E b Y n ⋙ proEtaleConstantRingDerivedPullback (R l E n) f ≅
      (proEtaleConstantRingDerivedPullback (R l E n) f).prod
        (proEtaleConstantRingDerivedPullback (R l E n) f) ⋙ levelTensor l E b X n)
    (H : Adjunction.ComparisonCompatible α
      (ProEtale.leftDerivedUpperStarTensorComparison
        (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f)
      (curriedComparison ψ.hom) mX mY)
    (Mψ : WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (B l E X n)
      (proEtaleConstantRingPullback (R l E n) f)
      ((b.calculus Y).levelClosed n) ((b.calculus X).levelClosed n)
      ((b.calculus Y).levelTensorModels n) ((b.calculus X).levelTensorModels n) ψ)
    (M₀ : WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (B l E X n)
      (proEtaleConstantRingPullback (R l E n) f)
      ((b.calculus Y).levelClosed n) ((b.calculus X).levelClosed n)
      ((b.calculus Y).levelTensorModels n) ((b.calculus X).levelTensorModels n)
      (levelTensorPullbackIso l E b g n))
    (ho : Mψ.ordinary = M₀.ordinary) :
    LevelTensorCompatible l E b g n := by
  obtain rfl := (WeilConjectures.TensorModelUniqueness.tensorComparisonModel_unique
    _ _ _ _ _ _ _ _ _ ψ (levelTensorPullbackIso l E b g n) Mψ M₀ ho).1
  exact ⟨α, mX, mY, H⟩

end Reduction

end AlgebraicGeometry.ProEtale.SpTowerProjection
