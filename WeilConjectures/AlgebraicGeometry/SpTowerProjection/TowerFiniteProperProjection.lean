/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorPullback
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMap
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapMate
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerProEtaleProjectionFormula
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginFiniteTorComparison

/-!
# The finite proper projection map as a right adjoint projection map

The finite proper projection map `SpTowerProjection.finiteProperMap` of a tower geometry of
`f : X ⟶ Y` is the right adjoint projection map
(`CategoryTheory.Adjunction.rightAdjointProjectionMap`) of the level `n` adjunction
`Lf^* ⊣ Rf_*` for any natural pullback/tensor comparison extending the level comparison
`SpTowerProjection.levelPullTensor`.

## Main definitions

* `CategoryTheory.Functor.curriedComparison`: a comparison of uncurried bifunctors, curried.
* `AlgebraicGeometry.ProEtale.SpTowerProjection.LevelTensorCompatible`: the level `n`
  tensor/pullback comparison of a tower geometry is carried to the pro-étale one by the level
  equivalences.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerProjection.finiteProperMap_eq_rightAdjointProjectionMap`
* `AlgebraicGeometry.ProEtale.SpTowerProjection.isIso_rightAdjointProjectionMap_levelAdjunction`:
  transport of the pro-étale projection formula to level `n`.
* `AlgebraicGeometry.ProEtale.SpTowerProjection.isIso_finiteProperMap_of_levelTensorCompatible`
-/

@[expose] public noncomputable section

set_option autoImplicit false

-- Keep lifted coefficient instances on the commutative-ring projection, as in the pro-étale
-- projection formula.
attribute [local instance 2000] CommRing.toRing

universe u

open CategoryTheory

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {F : D ⥤ C} {T_D : D × D ⥤ D}
  {T_C : C × C ⥤ C}

/-- A comparison `F (T_D (a, b)) ⟶ T_C (F a, F b)` of uncurried bifunctors, as a comparison of
the curried bifunctors, in the form used by `CategoryTheory.Adjunction.rightAdjointProjectionMap`.
-/
@[simps]
def curriedComparison (φ : T_D ⋙ F ⟶ (F.prod F) ⋙ T_C) :
    (postcompose₂.obj F).obj (curry.obj T_D) ⟶
      (((whiskeringLeft₂ C).obj F).obj F).obj (curry.obj T_C) where
  app a :=
    { app b := φ.app (a, b)
      naturality b b' g := by simpa using φ.naturality (Prod.mkHom (𝟙 a) g) }
  naturality a a' f := by
    ext b
    simpa using φ.naturality (Prod.mkHom f (𝟙 b))

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

open _root_.CategoryTheory.Functor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {F' : D' ⥤ C'} {G' : C' ⥤ D'} (adj' : F' ⊣ G')
  (eD : D ≌ D') (eC : C ≌ C') (α : eD.functor ⋙ F' ≅ F ⋙ eC.functor)

/-- The base change map of an isomorphism `α : e_D ⋙ F' ≅ F ⋙ e_C` along equivalences is an
isomorphism. -/
lemma isIso_mateEquiv_app_of_equivalence (M : C) :
    IsIso ((mateEquiv adj adj' α.hom).app M) :=
  isIso_mateEquiv_app_of_isIso adj adj' α eD.toAdjunction eC.toAdjunction M

variable {T_C : C ⥤ C ⥤ C} {T_D : D ⥤ D ⥤ D} {T_C' : C' ⥤ C' ⥤ C'} {T_D' : D' ⥤ D' ⥤ D'}
  {φ : (postcompose₂.obj F).obj T_D ⟶ (((whiskeringLeft₂ C).obj F).obj F).obj T_C}
  {φ' : (postcompose₂.obj F').obj T_D' ⟶ (((whiskeringLeft₂ C').obj F').obj F').obj T_C'}
  {m_C : (postcompose₂.obj eC.functor).obj T_C ≅
    (((whiskeringLeft₂ C').obj eC.functor).obj eC.functor).obj T_C'}
  {m_D : (postcompose₂.obj eD.functor).obj T_D ≅
    (((whiskeringLeft₂ D').obj eD.functor).obj eD.functor).obj T_D'}

/-- Transport of the invertibility of the right adjoint projection map along equivalences
compatible with the adjunctions and the tensor comparisons: if the projection map of `adj` is
invertible at `(M, L)`, the projection map of `adj'` is invertible at any objects isomorphic to
`(e_C M, e_D L)`. -/
lemma isIso_rightAdjointProjectionMap_of_equivalence
    (H : ComparisonCompatible α φ φ' m_C m_D) (M : C) (L : D)
    (hP : IsIso (((adj.rightAdjointProjectionMap φ).app M).app L)) {M' : C'} {L' : D'}
    (eM : eC.functor.obj M ≅ M') (eL : eD.functor.obj L ≅ L') :
    IsIso (((adj'.rightAdjointProjectionMap φ').app M').app L') := by
  have := isIso_mateEquiv_app_of_equivalence adj adj' eD eC α M
  have := isIso_mateEquiv_app_of_equivalence adj adj' eD eC α ((T_C.obj M).obj (F.obj L))
  have := isIso_rightAdjointProjectionMap_of_mateEquiv adj adj' H M L
  exact NatTrans.isIso_app_app_of_iso _ eM eL

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- **The finite proper projection map is a right adjoint projection map.** For any natural
comparison `φ : Lf^*(K ⊗ M) ≅ Lf^*K ⊗ Lf^*M` of the level `n` tensor products which agrees with
`levelPullTensor` on levels of towers, the finite proper projection map at `(N, B)` is the right
adjoint projection map of `Lf^* ⊣ Rf_*` and `φ` at the levels `(N_n, B_n)`. -/
theorem finiteProperMap_eq_rightAdjointProjectionMap (b : Base l E) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (g : Geometry l E b f) (n : ℕ)
    (φ : levelTensor l E b Y n ⋙ Scheme.proEtaleConstantRingDerivedPullback (R l E n) f ≅
      (Scheme.proEtaleConstantRingDerivedPullback (R l E n) f).prod
        (Scheme.proEtaleConstantRingDerivedPullback (R l E n) f) ⋙ levelTensor l E b X n)
    (hφ : ∀ N₀ B : D l E Y, φ.hom.app ((Ev l E Y n).obj N₀, (Ev l E Y n).obj B) =
      (levelPullTensor l E b g n N₀ B).hom)
    (N : D l E X) (B : D l E Y) :
    finiteProperMap l E b g n N B =
      (((levelAdjunction l E f n).rightAdjointProjectionMap
        (Functor.curriedComparison φ.hom)).app ((Ev l E X n).obj N)).app
          ((Ev l E Y n).obj B) := by
  rw [Adjunction.rightAdjointProjectionMap_app_app, finiteProperMap, ← hφ]
  congr 1
  have hn := φ.hom.naturality (Prod.mkHom ((g.pushEvaluation n).inv.app N)
    (𝟙 ((Ev l E Y n).obj B)))
  dsimp at hn ⊢
  rw [reassoc_of% hn, ← Functor.map_comp]
  congr 2
  ext
  · simp [← Functor.map_comp_assoc]
  · simp

end AlgebraicGeometry.ProEtale.SpTowerProjection

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek Scheme
variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]


/-- The level `n` equivalence `D(T_proét, O_E/ℓ^{n+1}) ≌ proEtaleDerivedCategory T (R l E n)`
between pro-étale sheaves of modules over the constant coefficients and sheaves of modules over
the constant ring sheaf. -/
abbrev levelEquivalence (T : Scheme.{u}) (n : ℕ) :
    _root_.DerivedCategory
        (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n)))) ≌
      proEtaleDerivedCategory T (R l E n) :=
  (sfIntrinsicModuleEquivalence T (R l E n)).mapDerivedCategory

open Functor in
/-- **Transport of the projection formula to level `n`.** Let `f : X ⟶ Y` be proper and let
`φ` be a comparison `Lf^*(K ⊗ M) ⟶ Lf^*K ⊗ Lf^*M` for bifunctors `T_X`, `T_Y` on the level `n`
derived categories. If the level equivalences carry the pro-étale derived tensor products to
`T_X`, `T_Y` and the pro-étale tensor comparison of `Lf^*` to `φ` (compatibly with an
identification `α` of the pullbacks), then the right adjoint projection map of the level `n`
adjunction `Lf^* ⊣ Rf_*` and `φ` is invertible on constructible complexes of finite Tor
dimension. -/
theorem isIso_rightAdjointProjectionMap_levelAdjunction {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] (n : ℕ)
    {T_X : proEtaleDerivedCategory X (R l E n) ⥤ proEtaleDerivedCategory X (R l E n) ⥤
      proEtaleDerivedCategory X (R l E n)}
    {T_Y : proEtaleDerivedCategory Y (R l E n) ⥤ proEtaleDerivedCategory Y (R l E n) ⥤
      proEtaleDerivedCategory Y (R l E n)}
    (φ : (postcompose₂.obj (proEtaleConstantRingDerivedPullback (R l E n) f)).obj T_Y ⟶
      (((whiskeringLeft₂ _).obj (proEtaleConstantRingDerivedPullback (R l E n) f)).obj
        (proEtaleConstantRingDerivedPullback (R l E n) f)).obj T_X)
    (α : (levelEquivalence l E Y n).functor ⋙ proEtaleConstantRingDerivedPullback (R l E n) f ≅
      L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f) ⋙
        (levelEquivalence l E X n).functor)
    (mX : (postcompose₂.obj (levelEquivalence l E X n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) X) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E X n).functor).obj
        (levelEquivalence l E X n).functor).obj T_X)
    (mY : (postcompose₂.obj (levelEquivalence l E Y n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) Y) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E Y n).functor).obj
        (levelEquivalence l E Y n).functor).obj T_Y)
    (H : Adjunction.ComparisonCompatible α
      (ProEtale.leftDerivedUpperStarTensorComparison
        (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f) φ mX mY)
    {M : proEtaleDerivedCategory X (R l E n)} {L : proEtaleDerivedCategory Y (R l E n)}
    (hM : spFiniteConstructibleTor X (R l E n) M)
    (hL : spFiniteConstructibleTor Y (R l E n) L) :
    IsIso ((((levelAdjunction l E f n).rightAdjointProjectionMap φ).app M).app L) := by
  let A := ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))
  obtain ⟨K₀, hK₀, ⟨eK⟩⟩ := exists_constructibleFiniteTor_iso X (R l E n) hM
  obtain ⟨L₀, hL₀, ⟨eL⟩⟩ := exists_constructibleFiniteTor_iso Y (R l E n) hL
  have := isIso_rightDerivedLowerStarProjectionMap_of_constructibleFiniteTor_ulift (R l E n) f
    hK₀ hL₀
  exact Adjunction.isIso_rightAdjointProjectionMap_of_equivalence
    (derivedUpperStarLowerStarAdjunction A f) (levelAdjunction l E f n)
    (levelEquivalence l E Y n) (levelEquivalence l E X n) α H
    ((L(ν^*(X)[A])).obj K₀) ((L(ν^*(Y)[A])).obj L₀) this
    (((levelEquivalence l E X n).functor.mapIso
        (((ν^*(X)[A]).leftDerivedFunctorIsoMapDerivedCategory).app K₀) ≪≫
      (Functor.mapDerivedCategoryCompIso _ _).app K₀) ≪≫ eK)
    (((levelEquivalence l E Y n).functor.mapIso
        (((ν^*(Y)[A]).leftDerivedFunctorIsoMapDerivedCategory).app L₀) ≪≫
      (Functor.mapDerivedCategoryCompIso _ _).app L₀) ≪≫ eL)

open Functor in
/-- **Compatibility of the level tensor products with the pro-étale ones.** The level `n`
equivalences carry the pro-étale derived tensor products to the level `n` tensor products of the
tower calculus, and the pro-étale tensor comparison of `Lf^*` to the level `n` tensor/pullback
comparison `levelTensorPullbackIso` of the tower geometry `g`, compatibly with an identification
of the pullbacks (`CategoryTheory.Adjunction.ComparisonCompatible`). -/
def LevelTensorCompatible (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ) : Prop :=
  ∃ (α : (levelEquivalence l E Y n).functor ⋙ proEtaleConstantRingDerivedPullback (R l E n) f ≅
      L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f) ⋙
        (levelEquivalence l E X n).functor)
    (mX : (postcompose₂.obj (levelEquivalence l E X n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) X) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E X n).functor).obj
        (levelEquivalence l E X n).functor).obj (curry.obj (levelTensor l E b X n)))
    (mY : (postcompose₂.obj (levelEquivalence l E Y n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) Y) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E Y n).functor).obj
        (levelEquivalence l E Y n).functor).obj (curry.obj (levelTensor l E b Y n))),
    Adjunction.ComparisonCompatible α
      (ProEtale.leftDerivedUpperStarTensorComparison
        (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f)
      (curriedComparison (levelTensorPullbackIso l E b g n).hom) mX mY

/-- **The finite proper projection formula.** For a tower geometry `g` of a proper morphism
`f : X ⟶ Y` whose level `n` tensor/pullback comparison is compatible with the pro-étale one
(`LevelTensorCompatible`), the finite proper projection map at `(N, B)` is invertible as soon as
the levels `N_n` and `B_n` are constructible of finite Tor dimension. -/
theorem isIso_finiteProperMap_of_levelTensorCompatible (b : Base l E) {X Y : Scheme.{u}}
    {f : X ⟶ Y} [IsProper f] (g : Geometry l E b f) (n : ℕ)
    (h : LevelTensorCompatible l E b g n) (N : D l E X) (B : D l E Y)
    (hN : spFiniteConstructibleTor X (R l E n) ((Ev l E X n).obj N))
    (hB : spFiniteConstructibleTor Y (R l E n) ((Ev l E Y n).obj B)) :
    IsIso (finiteProperMap l E b g n N B) := by
  rw [finiteProperMap_eq_rightAdjointProjectionMap l E b g n (levelTensorPullbackIso l E b g n)
    (levelTensorPullbackIso_hom_app l E b g n)]
  obtain ⟨α, mX, mY, H⟩ := h
  exact isIso_rightAdjointProjectionMap_levelAdjunction l E f n _ α mX mY H hN hB

end AlgebraicGeometry.ProEtale.SpTowerProjection
