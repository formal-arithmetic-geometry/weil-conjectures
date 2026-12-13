/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.AffineLineTrace
public import WeilConjectures.SixFunctors.Etale.Derived.VerdierBidualityField
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.OpenClosedTriangle

/-!
# The trace map of the affine line is an isomorphism

For a finite coefficient ring `Λ` whose exponent is invertible on `S`, the trace map
`Tr_p : Rp_! Λ(1)[2] ⟶ Λ_S` of the affine line `p : 𝔸¹_S ⟶ S`
(`AlgebraicGeometry.Etale.affineLineTrace`) is an isomorphism.

Write `p = j ≫ q` for the open immersion `j : 𝔸¹_S ⟶ ℙ¹_S` and the projection
`q : ℙ¹_S ⟶ S`, and `x : ∞ ⟶ ℙ¹_S` for the section at infinity. With `K = Λ_{ℙ¹_S}(1)[2]`,
`Rq_*` of the open–closed triangle `j_! j^* K ⟶ K ⟶ Rx_* Lx^* K ⟶` is distinguished. Its middle
term decomposes as `Rq_* K ≅ Λ_S(1)[2] ⊕ Λ_S`
(`AlgebraicGeometry.Etale.isIso_projectiveLineDecompositionMap`), and the first summand maps
isomorphically onto the third term `R(x ≫ q)_* L(x ≫ q)^* Λ_S(1)[2]`, since `x ≫ q` is an
isomorphism. Hence the first term `Rq_* j_! j^* K` is identified with the second summand `Λ_S`
by the second component of the inverse of the decomposition, which is the trace `Tr_q` of the
projective line (`AlgebraicGeometry.Etale.projectiveLineTrace`).

## Main statements

- `CategoryTheory.Pretriangulated.isIso_mor₁_comp_inv_comp_biprod_snd`: in a distinguished
  triangle `A ⟶ B ⟶ C ⟶`, if `B ≅ M ⊞ N` with `M` mapping isomorphically onto `C`, then
  `A ⟶ B ≅ M ⊞ N ⟶ N` is an isomorphism.
- `AlgebraicGeometry.Etale.isIso_affineLineTraceOfCompactification`,
  `AlgebraicGeometry.Etale.isIso_affineLineTrace`: the trace map of the affine line is an
  isomorphism.
-/

@[expose] public section

universe u

open CategoryTheory Limits Pretriangulated

open scoped CategoryTheory.Functor

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `A ⟶ B ⟶ C ⟶ A⟦1⟧` be a distinguished triangle and `d : M ⊞ N ≅ B` a decomposition of
its middle term such that `M ⟶ B ⟶ C` is an isomorphism. Then the composite
`A ⟶ B ≅ M ⊞ N ⟶ N` is an isomorphism. -/
lemma isIso_mor₁_comp_inv_comp_biprod_snd {T : Triangle C} (hT : T ∈ distTriang C) {M N : C}
    [HasBinaryBiproduct M N] [HasBinaryBiproduct N M] (d : M ⊞ N ⟶ T.obj₂) [IsIso d]
    (h : IsIso (biprod.inl ≫ d ≫ T.mor₂)) :
    IsIso (T.mor₁ ≫ inv d ≫ biprod.snd) := by
  set v := biprod.inl ≫ d ≫ T.mor₂ with hv
  have hv₁ : biprod.inl ≫ d ≫ T.mor₂ ≫ inv v = 𝟙 M := by
    simpa only [hv, Category.assoc] using IsIso.hom_inv_id v
  have hv₂ : inv v ≫ biprod.inl ≫ d ≫ T.mor₂ = 𝟙 _ := by
    simpa only [hv, Category.assoc] using IsIso.inv_hom_id v
  have h₁₂ := comp_distTriang_mor_zero₁₂ T hT
  have h₂₃ := comp_distTriang_mor_zero₂₃ T hT
  have h₃ : T.mor₃ = 0 := by
    rw [← Category.id_comp T.mor₃, ← hv₂]
    simp only [Category.assoc, h₂₃, comp_zero]
  let β : T.obj₂ ⟶ N ⊞ M := biprod.lift (inv d ≫ biprod.snd) (T.mor₂ ≫ inv v)
  have hβ : IsIso β := by
    have hdβ : IsIso (d ≫ β) := by
      refine ⟨biprod.desc (biprod.inr - (biprod.inr ≫ d ≫ T.mor₂ ≫ inv v) ≫ biprod.inl)
        biprod.inl, ?_, ?_⟩
      · ext <;> simp [β, hv₁]
      · ext <;> simp [β, hv₁]
    exact IsIso.of_isIso_comp_left d β
  let φ : T ⟶ binaryBiproductTriangle N M :=
    Triangle.homMk _ _ (T.mor₁ ≫ inv d ≫ biprod.snd) β (inv v)
      (by
        dsimp [binaryBiproductTriangle]
        ext
        · simp [β]
        · simp [β, reassoc_of% h₁₂])
      (by simp [binaryBiproductTriangle, β])
      (by simp [binaryBiproductTriangle, h₃])
  exact isIso₁_of_isIso₂₃ φ hT (binaryBiproductTriangle_distinguished N M) hβ
    (inferInstanceAs (IsIso (inv v)))

end CategoryTheory.Pretriangulated

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ] (S : Scheme.{u}) [HasInvertibleExponent Λ S]

/-- The trace map `Rq_* j_! Λ(1)[2] ⟶ Λ_S` of the compactification `𝔸¹_S ⊆ ℙ¹_S`
(`AlgebraicGeometry.Etale.affineLineTraceOfCompactification`) is an isomorphism. -/
theorem isIso_affineLineTraceOfCompactification :
    IsIso (affineLineTraceOfCompactification Λ S) := by
  set j := AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S
  set q := ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S
  set x := ProjectiveSpace.lineInfinityι S
  have : HasInvertibleExponent Λ ℙ(Option (ULift.{u} (Fin 1)); S) := .of_hom q
  have w : j ≫ q = 𝔸(ULift.{u} (Fin 1); S) ↘ S := AffineSpace.toRelativeProjectiveSpace_over _ _
  have : QuasiCompact (j ≫ q) := by
    rw [w]
    infer_instance
  have : QuasiCompact j := .of_comp _ q
  obtain ⟨δ, hT⟩ := exists_distTriang_openPieceCounit_closedPieceUnit (Λ := Λ) j x
    (ProjectiveSpace.range_lineInfinityι_eq_compl_range_toRelativeProjectiveSpace S)
    ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)
  have hT' := (R((q)_*[ModuleCat.{u + 1} Λ])).map_distinguished _ hT
  have := isIso_projectiveLineDecompositionMap Λ S
  -- the first summand maps isomorphically to the third term
  have hσ : IsIso (biprod.inl ≫ projectiveLineDecompositionMap Λ S ≫
      (R((q)_*[ModuleCat.{u + 1} Λ])).map (closedPieceUnit x
        ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧))) := by
    have := isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isUniversalHomeomorphism Λ
      (x ≫ q) ((tateObject Λ S 1)⟦(2 : ℤ)⟧)
    have hu := Adjunction.isIso_unit_app_comp_map_unit_app_of_iso
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) x)
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (x ≫ q))
      (leftDerivedUpperStarComp _ x q (x ≫ q) rfl) ((tateObject Λ S 1)⟦(2 : ℤ)⟧)
    rw [projectiveLineDecompositionMap_eq, biprod.inl_desc_assoc, Category.assoc,
      ← Functor.map_comp, closedPieceUnit, ← Adjunction.unit_naturality, Functor.map_comp,
      ← Category.assoc]
    infer_instance
  have key := isIso_mor₁_comp_inv_comp_biprod_snd hT' (projectiveLineDecompositionMap Λ S) hσ
  simp only [Functor.mapTriangle_obj, Triangle.mk_mor₁, Triangle.mk_obj₂] at key
  have htr : projectiveLineTrace Λ S = inv (projectiveLineDecompositionMap Λ S) ≫ biprod.snd :=
    rfl
  rw [affineLineTraceOfCompactification, Functor.map_comp, Category.assoc, htr]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance key

/-- **The trace map of the affine line is an isomorphism**: `Tr_p : Rp_! Λ(1)[2] ⟶ Λ_S`
(`AlgebraicGeometry.Etale.affineLineTrace`). -/
instance isIso_affineLineTrace : IsIso (affineLineTrace Λ S) := by
  have := isIso_affineLineTraceOfCompactification Λ S
  rw [affineLineTrace]
  infer_instance

end Etale

end AlgebraicGeometry
