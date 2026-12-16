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
public import WeilConjectures.TateTwist.EtaleTateSheafPow
/-!
# The finite étale Tate line comparison as a twist transport

Let `Λ` be a commutative ring of characteristic `n ≠ 0`. For `f : X ⟶ Y`, the comparison
`f^* μₙ ⟶ μₙ` induces a comparison `f^*(μₙ ⊗ Λ) ≅ μₙ ⊗ Λ` of finite étale Tate lines
(`AlgebraicGeometry.Etale.upperStarFiniteEtaleTateLineIso`), sending `ζ ⊗ a` to `f^* ζ ⊗ a`.
These comparisons form a twist transport
(`AlgebraicGeometry.Etale.finiteEtaleTateLineTwistTransport`), and they read the identification
`Lf^* Λ_Y(1) ≅ Λ_X(1)` of the Tate twist datum through `Λ(1) ≅ μₙ ⊗ Λ`.

## Main definitions

- `AlgebraicGeometry.Etale.upperStarFiniteEtaleTateLineIso`: the comparison
  `f^*(μₙ ⊗ Λ) ≅ μₙ ⊗ Λ` induced by `f^* μₙ ⟶ μₙ`.
- `AlgebraicGeometry.Etale.finiteEtaleTateLineTwistTransport`: the twist transport made of these
  comparisons.

## Main statements

- `leftDerivedUpperStarTateTwistObjectIso_hom_comp_tateObjectOneIsoFiniteEtaleTateLine_hom`:
  `Lf^* Λ_Y(1) ≅ Λ_X(1)` is `upperStarFiniteEtaleTateLineIso` placed in degree zero.

## Implementation details

`AlgebraicGeometry.Etale.comp_tateObjectOneIso_hom_eq_of_functors` is stated for arbitrary
functors in place of the single-degree embeddings and the pullbacks, which keeps its kernel check
small.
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
  have hr (T : Scheme.{u}) (W : T.Etaleᵒᵖ)
      (z : (T.rootsOfUnitySheaf (ringChar Λ)).obj.obj W) :
      (ordinaryFiniteRootMap Λ (ringChar Λ) ringChar.Nat.cast_ringChar T).hom.app W z =
        finiteEtaleTateOneGenerator Λ (ringChar Λ) T ringChar.Nat.cast_ringChar W 1 z :=
    rfl
  rw [finiteEtaleTateOneGenerator_eq_smul, _root_.map_smul,
    finiteEtaleTateOneGenerator_eq_smul Λ _ X, ← hr, ← hr]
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
    haveI := isIso_upperStarTateSheafToTateSheaf_of_isUnit Λ f hY
    upperStarFiniteEtaleTateLineIso Λ f
  roots_normalization f _ := (upperStarRootsOfUnitySheafToRootsOfUnitySheaf_ι _ f).symm
  line_normalization f hY :=
    haveI := isIso_upperStarTateSheafToTateSheaf_of_isUnit Λ f hY
    upperStarFiniteEtaleTateLineIso_generator f

lemma finiteEtaleTateLineTwistTransport_line {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hY : IsUnit ((ringChar Λ : ℕ) : Γ(Y, ⊤))) :
    haveI := isIso_upperStarTateSheafToTateSheaf_of_isUnit Λ f hY
    (finiteEtaleTateLineTwistTransport Λ).line f hY = upperStarFiniteEtaleTateLineIso Λ f :=
  rfl

/-- The compatibility of the Tate twist datum with `Λ(1) ≅ (μₙ ⊗ Λ)[0]` (see
`AlgebraicGeometry.Etale.upperStarFiniteEtaleTateLineIso`), for arbitrary functors `S_Y`, `S_X`,
`U`, `L` in place of the single-degree embeddings, the pullback and the derived pullback, and a
natural transformation `c : S_Y ⋙ L ⟶ U ⋙ S_X` compatible with `Λ(1) ≅ (Λ ⊗ μₙ)[0]`, and a line
comparison `ψ` given through `φ : U (Λ ⊗ μₙ) ⟶ Λ ⊗ μₙ`. -/
theorem comp_tateObjectOneIso_hom_eq_of_functors {X Y : Scheme.{u}} [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ Y]
    (SY : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤
      DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (SX : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤
      DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (U : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) ⥤
      DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (c : SY ⋙ L ⟶ U ⋙ SX)
    (σY : tateTwistObject Λ Y 1 ≅
      SY.obj ((extendScalars Λ Y).obj (Y.rootsOfUnitySheaf (ringChar Λ))))
    (σX : tateTwistObject Λ X 1 ≅
      SX.obj ((extendScalars Λ X).obj (X.rootsOfUnitySheaf (ringChar Λ))))
    (τY : tateObject Λ Y 1 ≅ SY.obj (Y.finiteEtaleTateLine (ringChar Λ) Λ
      (CharP.cast_eq_zero Λ (ringChar Λ))))
    (τX : tateObject Λ X 1 ≅ SX.obj (X.finiteEtaleTateLine (ringChar Λ) Λ
      (CharP.cast_eq_zero Λ (ringChar Λ))))
    (hY : σY.inv ≫ τY.hom = SY.map (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ Y).hom)
    (hX : σX.inv ≫ τX.hom = SX.map (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ X).hom)
    (T : L.obj (tateTwistObject Λ Y 1) ⟶ tateTwistObject Λ X 1)
    (φ : (extendScalars Λ Y ⋙ U).obj (Y.rootsOfUnitySheaf (ringChar Λ)) ⟶
      (extendScalars Λ X).obj (X.rootsOfUnitySheaf (ringChar Λ)))
    (hB : L.map σY.hom ≫ c.app _ ≫ SX.map φ = T ≫ σX.hom)
    (ψ : U.obj (Y.finiteEtaleTateLine (ringChar Λ) Λ ringChar.Nat.cast_ringChar) ⟶
      X.finiteEtaleTateLine (ringChar Λ) Λ ringChar.Nat.cast_ringChar)
    (hψ : ψ = U.map (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ Y).inv ≫ φ ≫
      (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ X).hom) :
    T ≫ τX.hom = L.map τY.hom ≫ c.app _ ≫ SX.map ψ := by
  have hY' : τY.hom = σY.hom ≫ SY.map (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ Y).hom :=
    (Iso.inv_comp_eq σY).1 hY
  have hX' : τX.hom = σX.hom ≫ SX.map (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ X).hom :=
    (Iso.inv_comp_eq σX).1 hX
  subst hψ
  rw [hY', hX', ← reassoc_of% hB]
  have hn := c.naturality (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ Y).hom
  simp only [Functor.comp_map] at hn
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hn]
  simp only [← SX.map_comp, ← U.map_comp_assoc, Iso.hom_inv_id, U.map_id, Category.id_comp]

omit [NeZero (ringChar Λ)] in
/-- `AlgebraicGeometry.Etale.upperStarFiniteEtaleTateLineIso` through the comparison
`f^*(Λ ⊗ μₙ) ⟶ Λ ⊗ f^* μₙ ⟶ Λ ⊗ μₙ`. -/
theorem upperStarFiniteEtaleTateLineIso_hom_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIso (upperStarTateSheafToTateSheaf Λ f)] :
    (upperStarFiniteEtaleTateLineIso Λ f).hom =
      (upperStar (ModuleCat.{u + 1} Λ) f).map
          (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ Y).inv ≫
        ((upperStarExtendScalarsIso Λ f).hom.app (Y.rootsOfUnitySheaf (ringChar Λ)) ≫
          (extendScalars Λ X).map (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) f)) ≫
        (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ X).hom :=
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
          (DerivedCategory.singleFunctor _ 0).map (upperStarFiniteEtaleTateLineIso Λ f).hom :=
  comp_tateObjectOneIso_hom_eq_of_functors Λ _ _ _ _ _ _ _ _ _
    (tateTwistObjectOneIso_inv_comp_tateObjectOneIsoFiniteEtaleTateLine_hom Λ)
    (tateTwistObjectOneIso_inv_comp_tateObjectOneIsoFiniteEtaleTateLine_hom Λ)
    _ _ (leftDerivedUpperStar_map_tateTwistObjectOneIso Λ f) _
    (upperStarFiniteEtaleTateLineIso_hom_eq Λ f)
end Transport

end AlgebraicGeometry.Etale
