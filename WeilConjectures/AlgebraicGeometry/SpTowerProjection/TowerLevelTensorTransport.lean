/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelEvaluationEssSurj

/-!
# Transport of tensor comparisons along equivalences

Given an equivalence `e_D : D ≌ D'`, a square `α : e_D ⋙ F' ≅ F ⋙ N_C`, an invertible tensor
comparison `φ` of `F` and identifications `m_C`, `m_D` of the tensor products, there is a
(unique) tensor comparison `ψ` of `F'` compatible with all these data
(`CategoryTheory.Adjunction.ComparisonCompatible`). Consequently,
`SpTowerProjection.LevelTensorCompatible` only requires the identification of the transported
pro-étale comparison with the level tensor/pullback comparison.

## Main statements

* `CategoryTheory.Adjunction.exists_comparisonCompatible_of_equivalence`
* `AlgebraicGeometry.ProEtale.SpTowerProjection.levelTensorCompatible_of_transport`
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.Adjunction

open _root_.CategoryTheory.Functor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {F : D ⥤ C} {F' : D' ⥤ C'} (eD : D ≌ D') {N_C : C ⥤ C'}
  (α : eD.functor ⋙ F' ≅ F ⋙ N_C)
  {T_C : C ⥤ C ⥤ C} {T_D : D ⥤ D ⥤ D} {T_C' : C' × C' ⥤ C'} {T_D' : D' × D' ⥤ D'}
  (φ : (postcompose₂.obj F).obj T_D ⟶ (((whiskeringLeft₂ C).obj F).obj F).obj T_C) [IsIso φ]
  (m_C : (postcompose₂.obj N_C).obj T_C ≅
    (((whiskeringLeft₂ C').obj N_C).obj N_C).obj (curry.obj T_C'))
  (m_D : (postcompose₂.obj eD.functor).obj T_D ≅
    (((whiskeringLeft₂ D').obj eD.functor).obj eD.functor).obj (curry.obj T_D'))

/-- The comparison `F' (T_D' (e a, e b)) ≅ T_C' (F' (e a), F' (e b))` obtained from `φ` by
conjugation with `α`, `m_C` and `m_D`. -/
def transportedComparison :
    eD.functor.prod eD.functor ⋙ T_D' ⋙ F' ≅
      eD.functor.prod eD.functor ⋙ F'.prod F' ⋙ T_C' :=
  NatIso.ofComponents
    (fun ab ↦ F'.mapIso ((m_D.app ab.1).app ab.2).symm ≪≫ α.app ((T_D.obj ab.1).obj ab.2) ≪≫
      N_C.mapIso ((asIso φ).app ab.1 |>.app ab.2) ≪≫ (m_C.app (F.obj ab.1)).app (F.obj ab.2) ≪≫
      T_C'.mapIso (Iso.prod (α.app ab.1).symm (α.app ab.2).symm))
    (fun {ab ab'} g ↦ by
      obtain ⟨a, b⟩ := ab
      obtain ⟨a', b'⟩ := ab'
      obtain ⟨g₁, g₂⟩ := g
      have h₁ := NatTrans.congr_app (m_D.inv.naturality g₁) b
      have h₂ := (m_D.inv.app a').naturality g₂
      have h₃ := NatTrans.congr_app (φ.naturality g₁) b
      have h₄ := (φ.app a').naturality g₂
      have h₅ := NatTrans.congr_app (m_C.hom.naturality (F.map g₁)) (F.obj b)
      have h₆ := (m_C.hom.app (F.obj a')).naturality (F.map g₂)
      have hα₁ := α.hom.naturality ((T_D.map g₁).app b)
      have hα₂ := α.hom.naturality ((T_D.obj a').map g₂)
      have hg : Prod.mkHom (eD.functor.map g₁) (eD.functor.map g₂) =
          Prod.mkHom (eD.functor.map g₁) (𝟙 (eD.functor.obj b)) ≫
            Prod.mkHom (𝟙 (eD.functor.obj a')) (eD.functor.map g₂) := by
        ext <;> simp
      dsimp at h₁ h₂ h₃ h₄ h₅ h₆ hα₁ hα₂ ⊢
      simp only [hg, Functor.map_comp, Category.assoc]
      rw [← F'.map_comp_assoc (T_D'.map _) ((m_D.inv.app a').app b'), h₂,
        F'.map_comp_assoc, reassoc_of% hα₂, ← N_C.map_comp_assoc, h₄, N_C.map_comp_assoc,
        reassoc_of% h₆, ← F'.map_comp_assoc, h₁, F'.map_comp_assoc, reassoc_of% hα₁,
        ← N_C.map_comp_assoc, h₃, N_C.map_comp_assoc, reassoc_of% h₅]
      simp only [← T_C'.map_comp]
      congr 5
      ext
      · simpa using α.inv.naturality g₁
      · simpa using α.inv.naturality g₂)


/-- **Transport of a tensor comparison along an equivalence.** For an equivalence `e_D`, a square
`α : e_D ⋙ F' ≅ F ⋙ N_C`, an invertible tensor comparison `φ` of `F` and identifications `m_C`,
`m_D` of the tensor products, there is a tensor comparison `ψ` of `F'` compatible with them. -/
theorem exists_comparisonCompatible_of_equivalence :
    ∃ ψ : T_D' ⋙ F' ≅ (F'.prod F') ⋙ T_C',
      ComparisonCompatible α φ (curriedComparison ψ.hom) m_C m_D := by
  let W := ((eD.prod eD).symm.congrLeft (E := C')).fullyFaithfulFunctor
  let θ := transportedComparison eD α φ m_C m_D
  refine ⟨W.preimageIso θ, fun a b ↦ ?_⟩
  have h := NatTrans.congr_app (W.map_preimage θ.hom) (a, b)
  dsimp [θ, transportedComparison] at h ⊢
  simp only [curriedComparison_app_app, Functor.FullyFaithful.preimageIso_hom]
  erw [h]
  simp [← Functor.map_comp, ← prod_id]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek

universe u

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

attribute [local instance 2000] CommRing.toRing

open Functor in
/-- **Reduction of `LevelTensorCompatible` to an identification of comparisons.** Given the
square `α` and the identifications `mX`, `mY` of the tensor products, it suffices that every
comparison of the level tensor products compatible with the pro-étale one is the level
tensor/pullback comparison `levelTensorPullbackIso`. -/
theorem levelTensorCompatible_of_transport (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ)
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
      ψ = levelTensorPullbackIso l E b g n) :
    LevelTensorCompatible l E b g n := by
  obtain ⟨ψ, H⟩ := Adjunction.exists_comparisonCompatible_of_equivalence
    (levelEquivalence l E Y n) α
    (ProEtale.leftDerivedUpperStarTensorComparison
      (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f) mX mY
  obtain rfl := h ψ H
  exact ⟨α, mX, mY, H⟩

open Functor in
/-- **Reduction of `LevelTensorCompatible` to tensor comparison models.** Given the square `α`
and the identifications `mX`, `mY` of the tensor products, it suffices that every comparison `ψ`
of the level tensor products compatible with the pro-étale one admits a tensor comparison model
whose ordinary comparison is the one of some model of `levelTensorPullbackIso`. -/
theorem levelTensorCompatible_of_transport_model (b : Base l E) {X Y : Scheme.{u}}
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
      ∃ (Mψ : WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
          (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (B l E X n)
          (Scheme.proEtaleConstantRingPullback (R l E n) f)
          ((b.calculus Y).levelClosed n) ((b.calculus X).levelClosed n)
          ((b.calculus Y).levelTensorModels n) ((b.calculus X).levelTensorModels n) ψ)
        (M₀ : WeilConjectures.SemilinearSections.TensorComparisonModel.{u + 1, u, u + 1}
          (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) (B l E Y n) (B l E X n)
          (Scheme.proEtaleConstantRingPullback (R l E n) f)
          ((b.calculus Y).levelClosed n) ((b.calculus X).levelClosed n)
          ((b.calculus Y).levelTensorModels n) ((b.calculus X).levelTensorModels n)
          (levelTensorPullbackIso l E b g n)), Mψ.ordinary = M₀.ordinary) :
    LevelTensorCompatible l E b g n :=
  levelTensorCompatible_of_transport l E b g n α mX mY fun ψ H ↦ by
    obtain ⟨Mψ, M₀, ho⟩ := h ψ H
    exact (WeilConjectures.TensorModelUniqueness.tensorComparisonModel_unique
      _ _ _ _ _ _ _ _ _ ψ (levelTensorPullbackIso l E b g n) Mψ M₀ ho).1

end AlgebraicGeometry.ProEtale.SpTowerProjection
