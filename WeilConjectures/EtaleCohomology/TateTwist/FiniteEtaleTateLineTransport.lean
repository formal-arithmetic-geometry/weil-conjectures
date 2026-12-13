/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineSheafIso
public import WeilConjectures.EtaleCohomology.TateTwist.FiniteKummerLevelBaseChange
public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteP1Arrows
public import WeilConjectures.EtaleCohomology.Purity.Smooth.Conventions

/-!
# The pullback of the Tate object as a twist transport

Let `Λ` be a commutative ring of characteristic `n ≠ 0`. The identification
`Lf^* Λ_Y(1) ≅ Λ_X(1)` of the Tate twist datum (`AlgebraicGeometry.Etale.hasTateTwist`), read
through `Λ(1) ≅ μₙ ⊗ Λ` (`AlgebraicGeometry.Etale.tateObjectOneIsoFiniteEtaleTateLine`), is the
line comparison of a twist transport (`AlgebraicGeometry.Etale.OrdinaryFiniteTwistTransport`): it
sends `ζ ⊗ a` to `f^* ζ ⊗ a`.

## Main definitions

- `AlgebraicGeometry.Etale.upperStarFiniteEtaleTateLineIso`: the comparison
  `f^*(μₙ ⊗ Λ) ≅ μₙ ⊗ Λ` induced by `f^* μₙ ⟶ μₙ`.
- `AlgebraicGeometry.Etale.finiteEtaleTateLineTwistTransport`: the twist transport made of these
  comparisons.

## Main statements

- `AlgebraicGeometry.Etale.exists_ordinaryFiniteTwistTransport_tateObjectOneIso`
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

/-- If `T ≫ b.hom = F.map a.hom ≫ c ≫ d` for isomorphisms `a` and `b`, then
`F.map a.inv ≫ T = c ≫ d ≫ b.inv`. -/
lemma _root_.CategoryTheory.Iso.map_inv_comp_eq_of_comp_hom_eq {C D : Type*} [Category* C]
    [Category* D] (F : C ⥤ D) {A A' : C} (a : A ≅ A') {B B' E : D} (b : B ≅ B')
    (T : F.obj A ⟶ B) (c : F.obj A' ⟶ E) (d : E ⟶ B')
    (h : T ≫ b.hom = F.map a.hom ≫ c ≫ d) :
    F.map a.inv ≫ T = c ≫ d ≫ b.inv := by
  rw [← cancel_mono b.hom, Category.assoc, h]
  simp

section Transport

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- A generator `a ⊗ ζ` of the finite étale Tate line is `a • (1 ⊗ ζ)`. -/
lemma finiteEtaleTateOneGenerator_eq_smul (N : ℕ) (T : Scheme.{u}) (hA : (N : Λ) = 0)
    (W : T.Etaleᵒᵖ) (a : Λ) (z : (T.rootsOfUnitySheaf N).obj.obj W) :
    finiteEtaleTateOneGenerator Λ N T hA W a z =
      a • finiteEtaleTateOneGenerator Λ N T hA W 1 z := by
  unfold finiteEtaleTateOneGenerator
  refine (congrArg ((toSheafify T.smallEtaleTopology (finiteEtaleMuModulePresheaf T N ⋙
    ModuleCat.extendScalars (finiteEtaleTwistScalar N Λ hA))).app W) ?_).trans
    (_root_.map_smul _ a _)
  simpa only [mul_one] using
    (ModuleCat.ExtendScalars.smul_tmul (finiteEtaleTwistScalar N Λ hA)
      (M := finiteEtaleMuModuleObj T N W) a 1 z).symm

/-- The generators `1 ⊗ ζ` of the finite étale Tate line are the values of
`AlgebraicGeometry.Etale.ordinaryFiniteRootMap`. -/
lemma ordinaryFiniteRootMap_app (N : ℕ) (T : Scheme.{u}) (hA : (N : Λ) = 0)
    (W : T.Etaleᵒᵖ) (z : (T.rootsOfUnitySheaf N).obj.obj W) :
    (ordinaryFiniteRootMap Λ N hA T).hom.app W z = finiteEtaleTateOneGenerator Λ N T hA W 1 z :=
  rfl

variable {Λ} in
/-- When `n = ringChar Λ ≠ 0` is invertible on `Y`, the comparison `f^* Λ_Y(1) ⟶ Λ_X(1)` of Tate
sheaves is an isomorphism. -/
lemma isIso_upperStarTateSheafToTateSheaf_of_isUnit [NeZero (ringChar Λ)] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hY : IsUnit ((ringChar Λ : ℕ) : Γ(Y, ⊤))) :
    IsIso (upperStarTateSheafToTateSheaf Λ f) := by
  have := isIso_upperStarRootsOfUnitySheafToRootsOfUnitySheaf_of_isUnit (ringChar Λ) f hY
  dsimp only [upperStarTateSheafToTateSheaf]
  infer_instance

/-- The comparison `f^*(μₙ ⊗ Λ) ≅ μₙ ⊗ Λ` of finite étale Tate lines, `n = ringChar Λ`, induced by
the comparison `f^* μₙ ⟶ μₙ` (`AlgebraicGeometry.Etale.upperStarTateSheafToTateSheaf`). -/
noncomputable def upperStarFiniteEtaleTateLineIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIso (upperStarTateSheafToTateSheaf Λ f)] :
    (upperStar (ModuleCat.{u + 1} Λ) f).obj
        (Y.finiteEtaleTateLine (ringChar Λ) Λ ringChar.Nat.cast_ringChar) ≅
      X.finiteEtaleTateLine (ringChar Λ) Λ ringChar.Nat.cast_ringChar :=
  (upperStar (ModuleCat.{u + 1} Λ) f).mapIso
      (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ Y).symm ≪≫
    asIso (upperStarTateSheafToTateSheaf Λ f) ≪≫ extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ X

/-- The comparison `f^*(μₙ ⊗ Λ) ≅ μₙ ⊗ Λ` sends `1 ⊗ ζ` to `1 ⊗ f^* ζ`, as a map of sheaves of
abelian groups on `Y`. -/
lemma ordinaryFiniteRootMap_comp_homEquiv_upperStarFiniteEtaleTateLineIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsIso (upperStarTateSheafToTateSheaf Λ f)] :
    ordinaryFiniteRootMap Λ (ringChar Λ) ringChar.Nat.cast_ringChar Y ≫
        (moduleAbelianForget Λ Y).map
          ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).homEquiv _ _
            (upperStarFiniteEtaleTateLineIso Λ f).hom) =
      (upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).homEquiv _ _
          (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) f) ≫
        (lowerStar AddCommGrpCat.{u + 1} f).map
          (ordinaryFiniteRootMap Λ (ringChar Λ) ringChar.Nat.cast_ringChar X) := by
  have h : (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ Y).hom ≫
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).homEquiv _ _
        (upperStarFiniteEtaleTateLineIso Λ f).hom =
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).homEquiv _ _
        (upperStarTateSheafToTateSheaf Λ f ≫
          (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ X).hom) := by
    rw [← Adjunction.homEquiv_naturality_left, upperStarFiniteEtaleTateLineIso]
    simp
    rfl
  rw [← unit_comp_extendScalarsRootsOfUnityIsoFiniteEtaleTateLine_hom Λ Y,
    ← unit_comp_extendScalarsRootsOfUnityIsoFiniteEtaleTateLine_hom Λ X, Category.assoc,
    ← Functor.map_comp, h, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    upperStarTateSheafToTateSheaf]
  unfold tateSheaf
  have h2 := unit_app_upperStarExtendScalarsIso Λ f (Y.rootsOfUnitySheaf (ringChar Λ))
  have hRg {A B : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (g : A ⟶ B) :
      (moduleAbelianForget Λ Y).map ((lowerStar (ModuleCat.{u + 1} Λ) f).map g) =
        (lowerStar AddCommGrpCat.{u + 1} f).map ((moduleAbelianForget Λ X).map g) := rfl
  have hn := (extendScalarsAdjunction Λ X).unit.naturality
    (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) f)
  simp only [Functor.id_map, Functor.comp_map] at hn
  simp only [Functor.map_comp, Category.assoc] at h2 ⊢
  rw [reassoc_of% h2]
  congr 1
  simp only [hRg, ← Functor.map_comp]
  congr 1
  simp only [Functor.map_comp, ← reassoc_of% hn]

variable {Λ} in
/-- The comparison `f^*(μₙ ⊗ Λ) ≅ μₙ ⊗ Λ` sends `a ⊗ ζ` to `a ⊗ f^* ζ`. -/
lemma upperStarFiniteEtaleTateLineIso_generator {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIso (upperStarTateSheafToTateSheaf Λ f)] (W : Y.Etaleᵒᵖ) (a : Λ)
    (z : (Y.rootsOfUnitySheaf (ringChar Λ)).obj.obj W) :
    ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).homEquiv _ _
      (upperStarFiniteEtaleTateLineIso Λ f).hom).hom.app W
        (finiteEtaleTateOneGenerator Λ (ringChar Λ) Y ringChar.Nat.cast_ringChar W a z) =
      finiteEtaleTateOneGenerator Λ (ringChar Λ) X ringChar.Nat.cast_ringChar
        ((MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ f).op.obj W) a
        (((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).homEquiv _ _
          (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) f)).hom.app W z) := by
  rw [finiteEtaleTateOneGenerator_eq_smul, _root_.map_smul,
    finiteEtaleTateOneGenerator_eq_smul Λ _ X, ← ordinaryFiniteRootMap_app,
    ← ordinaryFiniteRootMap_app]
  congr 1
  exact congrArg (fun φ ↦ φ.hom.app W z)
    (ordinaryFiniteRootMap_comp_homEquiv_upperStarFiniteEtaleTateLineIso Λ f)

variable [NeZero (ringChar Λ)]

/-- The twist transport whose roots comparisons are `f^* μₙ ≅ μₙ` and whose line comparisons
are `AlgebraicGeometry.Etale.upperStarFiniteEtaleTateLineIso`, `n = ringChar Λ`. -/
noncomputable def finiteEtaleTateLineTwistTransport :
    OrdinaryFiniteTwistTransport Λ (ringChar Λ) ringChar.Nat.cast_ringChar where
  roots f hY :=
    haveI := isIso_upperStarRootsOfUnitySheafToRootsOfUnitySheaf_of_isUnit _ f hY
    asIso (upperStarRootsOfUnitySheafToRootsOfUnitySheaf _ f)
  line f hY :=
    haveI := isIso_upperStarTateSheafToTateSheaf_of_isUnit f hY
    upperStarFiniteEtaleTateLineIso Λ f
  roots_normalization f _ := (upperStarRootsOfUnitySheafToRootsOfUnitySheaf_ι _ f).symm
  line_normalization f hY :=
    haveI := isIso_upperStarTateSheafToTateSheaf_of_isUnit f hY
    upperStarFiniteEtaleTateLineIso_generator f

lemma finiteEtaleTateLineTwistTransport_line {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hY : IsUnit ((ringChar Λ : ℕ) : Γ(Y, ⊤))) :
    haveI := isIso_upperStarTateSheafToTateSheaf_of_isUnit f hY
    (finiteEtaleTateLineTwistTransport Λ).line f hY = upperStarFiniteEtaleTateLineIso Λ f :=
  rfl

/-- The identification `Lf^* Λ_Y(1) ≅ Λ_X(1)` of the Tate twist datum, read through
`Λ(1) ≅ μₙ ⊗ Λ`, is `AlgebraicGeometry.Etale.upperStarFiniteEtaleTateLineIso` placed in degree
zero. -/
lemma leftDerivedUpperStarTateTwistObjectIso_hom_comp_tateObjectOneIsoFiniteEtaleTateLine_hom
    {X Y : Scheme.{u}} [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] (f : X ⟶ Y)
    [IsIso (upperStarTateSheafToTateSheaf Λ f)] :
    (leftDerivedUpperStarTateTwistObjectIso Λ f 1).hom ≫
        (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).hom =
      (upperStar (ModuleCat.{u + 1} Λ) f).leftDerivedFunctor.map
          (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).hom ≫
        (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ) f).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map (upperStarFiniteEtaleTateLineIso Λ f).hom := by
  have hτ (Z : Scheme.{u}) [HasInvertibleExponent Λ Z] :
      (tateObjectOneIsoFiniteEtaleTateLine Λ (X := Z) (ringChar Λ)).hom =
        (tateTwistObjectOneIso Z Λ).hom ≫ (DerivedCategory.singleFunctor _ 0).map
          (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ Z).hom := by
    rw [← Iso.inv_comp_eq, tateTwistObjectOneIso_inv_comp_tateObjectOneIsoFiniteEtaleTateLine_hom]
  have hn := (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ) f).hom.naturality
    (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ Y).hom
  simp only [Functor.comp_map] at hn
  rw [hτ X, hτ Y, ← reassoc_of% leftDerivedUpperStar_map_tateTwistObjectOneIso,
    upperStarFiniteEtaleTateLineIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, Functor.map_comp,
    Category.assoc, reassoc_of% hn]
  simp [upperStarTateSheafToTateSheaf]
end Transport

/-- There is a twist transport whose line comparisons are the identifications
`Lf^* Λ_Y(1) ≅ Λ_X(1)` of the Tate twist datum, read through `Λ(1) ≅ μₙ ⊗ Λ`. -/
theorem exists_ordinaryFiniteTwistTransport_tateObjectOneIso (Λ : Type (u + 1)) [CommRing Λ]
    [Finite Λ] [NeZero (ringChar Λ)] :
    ∃ t : OrdinaryFiniteTwistTransport Λ (ringChar Λ) ringChar.Nat.cast_ringChar,
      ∀ {X Y : Scheme.{u}} [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] (f : X ⟶ Y)
        (hY : IsUnit ((ringChar Λ : ℕ) : Γ(Y, ⊤))),
        (ordinaryFinitePullback Λ f).map
            (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv ≫
          (leftDerivedUpperStarTateObjectIso f 1).hom =
        (ordinaryFiniteSinglePullbackIso Λ f).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map (t.line f hY).hom ≫
          (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv := by
  refine ⟨finiteEtaleTateLineTwistTransport Λ, fun {X Y} _ _ f hY ↦ ?_⟩
  have := isIso_upperStarTateSheafToTateSheaf_of_isUnit f hY
  exact Iso.map_inv_comp_eq_of_comp_hom_eq (ordinaryFinitePullback Λ f)
    (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ))
    (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ))
    (leftDerivedUpperStarTateObjectIso f 1).hom
    ((ordinaryFiniteSinglePullbackIso Λ f).hom.app _)
    ((DerivedCategory.singleFunctor _ 0).map ((finiteEtaleTateLineTwistTransport Λ).line f hY).hom)
    (leftDerivedUpperStarTateTwistObjectIso_hom_comp_tateObjectOneIsoFiniteEtaleTateLine_hom Λ f)

end AlgebraicGeometry.Etale
