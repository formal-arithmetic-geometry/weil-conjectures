/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassPullback
public import WeilConjectures.AlgebraicGeometry.Finite.FiniteRootSiteComparison
public import WeilConjectures.AlgebraicGeometry.Sites.RootsOfUnityPullback

/-!
# Restriction of compared étale roots

For `f : X ⟶ Y` and an étale root of unity `z` on `Y`, the restriction `restrictRoot` of the
pro-étale root compared from `z` (through `cartierRootsIso`) is the root compared from the étale
pullback of `z` along `f` (through `upperStarRootsOfUnitySheafToRootsOfUnitySheaf`).

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerClasses.restrictRoot_cartierRootsIso_unit`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

open Scheme

/-- **Restriction of compared étale roots.** The restriction along `f` of the pro-étale root
compared from an étale root `z` on `Y` is the pro-étale root compared from the étale pullback of
`z` along `f`. -/
theorem restrictRoot_cartierRootsIso_unit (l : ℕ) [Fact l.Prime] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (n : ℕ) (hY : IsUnit ((l ^ (n + 1) : ℕ) : Γ(Y, ⊤))) (hX : IsUnit ((l ^ (n + 1) : ℕ) : Γ(X, ⊤)))
    (U : Y.Etale) (z : (Y.rootsOfUnitySheaf (l ^ (n + 1))).obj.obj (op U)) :
    restrictRoot l f n (op ((toProEt Y).obj U))
        ((cartierRootsIso Y (l ^ (n + 1)) (pow_pos (Fact.out : l.Prime).pos _) hY).hom.hom.app
          (op ((toProEt Y).obj U))
          (((comparisonAdjunction AddCommGrpCat.{u + 1} Y).unit.app
            (Y.rootsOfUnitySheaf (l ^ (n + 1)))).hom.app (op U) z)) =
      (cartierRootsIso X (l ^ (n + 1)) (pow_pos (Fact.out : l.Prime).pos _) hX).hom.hom.app
        (op ((toProEt X).obj ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)))
        (((comparisonAdjunction AddCommGrpCat.{u + 1} X).unit.app
          (X.rootsOfUnitySheaf (l ^ (n + 1)))).hom.app
          (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U))
          (((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).homEquiv _ _
            (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (l ^ (n + 1)) f)).hom.app
              (op U) z)) := by
  obtain ⟨-, -, -, hunit, -⟩ := finiteRootSiteComparison (ULift.{u + 1} (ZMod 1))
  have hk : ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).homEquiv _ _
      (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (l ^ (n + 1)) f)) ≫
        (Etale.lowerStar AddCommGrpCat.{u + 1} f).map (kernel.ι _) =
      kernel.ι _ ≫ gmSheafToLowerStarGmSheaf f := by
    rw [← Adjunction.homEquiv_naturality_right, upperStarRootsOfUnitySheafToRootsOfUnitySheaf_ι,
      Adjunction.homEquiv_naturality_left, upperStarGmSheafToGmSheaf, Equiv.apply_symm_apply]
  have hk' := congrArg (fun g ↦ g.hom.app (op U) z) hk
  have hY' := hunit _ (pow_pos (Fact.out : l.Prime).pos _) Y hY (op U)
    (op ((toProEt Y).obj U)) (𝟙 _) z
  have hX' := hunit _ (pow_pos (Fact.out : l.Prime).pos _) X hX
    (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U))
    (op ((toProEt X).obj ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U))) (𝟙 _)
    (((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).homEquiv _ _
      (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (l ^ (n + 1)) f)).hom.app (op U) z)
  simp only [op_id, CategoryTheory.Functor.map_id] at hY' hX'
  have : Mono (proEtaleRootsOfUnityInclusion X (l ^ (n + 1))) := by
    dsimp [proEtaleRootsOfUnityInclusion]
    infer_instance
  have : Mono (proEtaleRootsOfUnityInclusion X (l ^ (n + 1))).hom :=
    (sheafToPresheaf _ _).map_mono _
  apply (AddCommGrpCat.mono_iff_injective
    ((proEtaleRootsOfUnityInclusion X (l ^ (n + 1))).hom.app _)).mp inferInstance
  apply ULift.ext
  apply Additive.toMul.injective
  apply Units.ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at hk'
  have hs := congrArg (fun y ↦ Additive.toMul y.down)
    ((existsUnique_proEtaleRootsOfUnitySections Y (l ^ (n + 1))
      (op ((toProEt Y).obj U))).exists.choose_spec
      ((cartierRootsIso Y (l ^ (n + 1)) (pow_pos (Fact.out : l.Prime).pos _) hY).hom.hom.app
          (op ((toProEt Y).obj U))
          (((comparisonAdjunction AddCommGrpCat.{u + 1} Y).unit.app
            (Y.rootsOfUnitySheaf (l ^ (n + 1)))).hom.app (op U) z)))
  simp only [toMul_ofMul] at hs
  erw [hY'] at hs
  rw [restrictRoot, ← (existsUnique_proEtaleRootsOfUnitySections _ _ _).exists.choose_spec]
  erw [AddEquiv.apply_symm_apply, hX', hk']
  refine (congrArg (Γ.map (pullback.fst ((toProEt Y).obj U).hom f).op).hom
    (congrArg Units.val hs)).trans ?_
  rfl

end AlgebraicGeometry.ProEtale.SpTowerClasses
