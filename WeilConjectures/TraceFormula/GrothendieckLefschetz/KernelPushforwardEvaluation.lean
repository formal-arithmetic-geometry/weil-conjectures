/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.EvaluationPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforward

/-!
# The kernel pushforward exchanges the evaluation kernels

For a proper morphism `f : T ⟶ X` over `s = Spec Ω` and `M ∈ D(T, Λ)`, the kernel pushforward
`ρ_f : Rq_* (M ⊠ 𝔻_T M) ⟶ Rf_* M ⊠ 𝔻_X (Rf_* M)` followed by the evaluation kernel of `Rf_* M` is
the pushforward along `q = f × f` of the evaluation kernel of `M` followed by the trace of `f` on
the diagonals
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPushforward_comp_evaluationKernel`).

The proof restricts the Künneth map of `q` to the diagonals, where it is the cup product of the
direct image along `f`
(`CohomologicalCorrespondence.prodMapKunnethMap_comp_map_homEquiv_diagonal`, a case of
`CohomologicalCorrespondence.kunnethMapOfSquares_comp_map_homEquiv_diagonal_of_comp`),
and uses that the Verdier-dual pushforward `χ_f` is the tensor–Hom transpose of the cup product
followed by the evaluation and the trace of `f`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

omit [Finite Λ] in
/-- Postcomposing the transpose of a composite with the images of two morphisms. -/
private lemma homEquiv_comp_comp_map_comp_map {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) {A : 𝒞} {B C D E : 𝒟} (x : F.obj A ⟶ B) (y : B ⟶ C)
    (z : C ⟶ D) (t : D ⟶ E) :
    adj.homEquiv _ _ (x ≫ y) ≫ G.map z ≫ G.map t = adj.homEquiv _ _ (x ≫ y ≫ z ≫ t) := by
  rw [← G.map_comp, ← Adjunction.homEquiv_naturality_right, Category.assoc]

namespace CohomologicalCorrespondence

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} {f : T ⟶ X}

omit [Finite Λ] in
/-- The diagonals are compatible with the product map, with the diagonals of target
`pullback.diagonalObj`. -/
lemma diagonal_comp_prodMap' (hf : f ≫ a = aT) :
    pullback.diagonal aT ≫ prodMap a aT hf = f ≫ pullback.diagonal a := by
  ext <;> simp

omit [Finite Λ] in
/-- **The Künneth map of `f × f` on the diagonal**: the Künneth map
`Rf_* A ⊠ Rf_* B ⟶ Rq_* (A ⊠ B)` followed by the direct image of the transpose of
`LΔ_T^* (A ⊠ B) ≅ A ⊗ B` is the transpose of `LΔ_X^* (Rf_* A ⊠ Rf_* B) ≅ Rf_* A ⊗ Rf_* B`
followed by the cup product of the direct image, read through `Rq_* RΔ_{T*} ≅ RΔ_{X*} Rf_*`. -/
theorem prodMapKunnethMap_comp_map_homEquiv_diagonal (hf : f ≫ a = aT)
    (A B : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    prodMapKunnethMap hf A B ≫
      (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (pullback.diagonal aT)).homEquiv
          (externalProduct (ModuleCat.{u + 1} Λ) aT aT A B) (A ⊗ B)
          (diagonalUpperStarExternalProductIso aT A B).hom) ≫
      (diagonalLowerStarIsoOfComp Λ (diagonal_comp_prodMap' hf)).hom.app (A ⊗ B) =
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (pullback.diagonal a)).homEquiv
        (externalProduct (ModuleCat.{u + 1} Λ) a a
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A) ((R((f)_*[ModuleCat.{u + 1} Λ])).obj B))
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj (A ⊗ B))
      ((diagonalUpperStarExternalProductIso a _ _).hom ≫
        rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f A B) :=
  kunnethMapOfSquares_comp_map_homEquiv_diagonal_of_comp _ _ (diagonal_comp_prodMap' hf) A B

omit [Finite Λ] in
/-- Naturality of `LΔ^* (M ⊠ N) ≅ M ⊗ N` in the second variable. -/
@[reassoc]
lemma diagonalUpperStarExternalProductIso_hom_naturality_right
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {N N' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (g : N ⟶ N') :
    (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).map
        (((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).obj _).map
            ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map g) :
          externalProduct (ModuleCat.{u + 1} Λ) a a M N ⟶
            externalProduct (ModuleCat.{u + 1} Λ) a a M N') ≫
        (diagonalUpperStarExternalProductIso a M N').hom =
      (diagonalUpperStarExternalProductIso a M N).hom ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj M).map g := by
  have h := diagonalUpperStarExternalProductIso_hom_naturality (a := a) (𝟙 M) g
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app] at h
  erw [Category.id_comp, Category.id_comp] at h
  exact h

/-- The evaluation of `K` precomposed with a tensor–Hom transpose. -/
lemma map_homEquiv_comp_verdierDualEvaluation [HasCompactification a]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {Z : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj K).obj Z ⟶ dualizingComplex Λ a) :
    ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj K).map
        ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) K).homEquiv _ _ φ) ≫
      verdierDualEvaluation Λ a K = φ :=
  ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) K).homEquiv_counit _ _ _).symm.trans
    (Equiv.symm_apply_apply _ _)

variable [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT]
  [LocallyOfFiniteType aT] [QuasiCompact aT] [IsProper f] (hf : f ≫ a = aT)
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The evaluation kernel of `Rf_* M` precomposed with `1 ⊠ χ_f` is the transpose of the cup
product of the direct image followed by the evaluation and the trace of `f`. -/
lemma map_verdierDualPushforwardMap_comp_evaluationKernel :
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualPushforwardMap hf M)) ≫
      evaluationKernel a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (pullback.diagonal a)).homEquiv _ _
      ((diagonalUpperStarExternalProductIso a _ _).hom ≫
        rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M ((verdierDual Λ aT).obj (op M)) ≫
        (R((f)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ aT M) ≫
        dualizingComplexTrace Λ f a hf) := by
  rw [evaluationKernel]
  refine (Adjunction.homEquiv_naturality_left _ _ _).symm.trans ?_
  rw [diagonalUpperStarExternalProductIso_hom_naturality_right_assoc, verdierDualPushforwardMap,
    map_homEquiv_comp_verdierDualEvaluation]
  rfl

/-- The trace of `f` on the diagonals is the comparison `Rq_* RΔ_{T*} ≅ RΔ_{X*} Rf_*` followed by
`RΔ_{X*} τ_f`. -/
lemma diagonalPushforwardTrace_eq :
    diagonalPushforwardTrace hf =
      (diagonalLowerStarIsoOfComp Λ (diagonal_comp_prodMap' hf)).hom.app _ ≫
        (R((productDiagonal a)_*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf) := by
  simp only [diagonalPushforwardTrace, dualizingComplexTraceSquare, diagonalLowerStarIsoOfComp,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]

/-- The Künneth map of `f × f` followed by the pushforward of the evaluation kernel of `M` and
the trace of `f` on the diagonals is the transpose of the cup product of the direct image
followed by the evaluation and the trace of `f`. -/
lemma prodMapKunnethMap_comp_map_evaluationKernel :
    prodMapKunnethMap hf M ((verdierDual Λ aT).obj (op M)) ≫
      (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map (evaluationKernel aT M) ≫
      diagonalPushforwardTrace hf =
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (pullback.diagonal a)).homEquiv _ _
      ((diagonalUpperStarExternalProductIso a _ _).hom ≫
        rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M ((verdierDual Λ aT).obj (op M)) ≫
        (R((f)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ aT M) ≫
        dualizingComplexTrace Λ f a hf) := by
  have hD := (diagonalLowerStarIsoOfComp Λ (diagonal_comp_prodMap' hf)).hom.naturality
    (verdierDualEvaluation Λ aT M)
  simp only [Functor.comp_map] at hD
  rw [diagonalPushforwardTrace_eq, evaluationKernel, Adjunction.homEquiv_naturality_right,
    Functor.map_comp, Category.assoc, reassoc_of% hD,
    reassoc_of% (prodMapKunnethMap_comp_map_homEquiv_diagonal hf M
      ((verdierDual Λ aT).obj (op M)))]
  exact homEquiv_comp_comp_map_comp_map _ _ _ _ _

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- **The kernel pushforward exchanges the evaluation kernels**:
`e_{Rf_* M} ∘ ρ_f = RΔ_* τ_f ∘ Rq_* e_M`, read through `Rq_* RΔ_{T*} ≅ RΔ_{X*} Rf_*`. -/
theorem kernelPushforward_comp_evaluationKernel :
    kernelPushforward hf M ≫ evaluationKernelProd a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
      (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map (evaluationKernelProd aT M) ≫
        diagonalPushforwardTrace hf := by
  rw [evaluationKernelProd, evaluationKernelProd, kernelPushforward, Category.assoc,
    IsIso.inv_comp_eq, map_verdierDualPushforwardMap_comp_evaluationKernel,
    prodMapKunnethMap_comp_map_evaluationKernel]

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
