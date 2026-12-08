/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.External
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPoint
public import WeilConjectures.Tactic.ExactModProofs

/-!
# Evaluation kernels pushed forward to the point

Let `Ω` be a field, `Λ` a finite ring, `X` a proper `Ω`-scheme with structure morphism `a`,
`s = Spec Ω` and `K ∈ Dctf(X, Λ)`. This file defines the *Künneth map to the point*
`Ra_! K ⊠ 𝔻_s (Ra_! K) ⟶ R(a × a)_* (K ⊠ 𝔻_X K)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethPushforwardMap`) and states that it
exchanges the evaluation kernels of `K` and of `Ra_! K`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethPushforwardMap_comp_map_evaluationKernel_comp_trace`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

attribute [local instance high] SymmetricCategory.toBraidedCategory

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

omit [Finite Λ] in
/-- Precomposition and postcomposition of an adjoint morphism. -/
private lemma comp_comp_homEquiv_comp_map {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {F : 𝒞 ⥤ 𝒟}
    {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) {A₀ A₁ A : 𝒞} {B B' : 𝒟} (x : A₀ ⟶ A₁) (y : A₁ ⟶ A)
    (f : F.obj A ⟶ B) (g : B ⟶ B') :
    x ≫ y ≫ adj.homEquiv _ _ f ≫ G.map g = adj.homEquiv _ _ (F.map (x ≫ y) ≫ f ≫ g) := by
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, Category.assoc]

omit [Finite Λ] in
/-- Two morphisms in each variable of a bifunctor, composed alternately. -/
private lemma bifunctor_map_app_comp_map {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    (T : 𝒞 ⥤ 𝒟 ⥤ ℰ) {A A' A'' : 𝒞} {B B' B'' : 𝒟} (a : A ⟶ A') (a' : A' ⟶ A'')
    (b : B ⟶ B') (b' : B' ⟶ B'') :
    (T.map a).app B ≫ (T.obj A').map b ≫ (T.map a').app B' ≫ (T.obj A'').map b' =
      (T.map (a ≫ a')).app B ≫ (T.obj A'').map (b ≫ b') := by
  rw [(T.map a').naturality_assoc]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

variable (a) in
/-- The product map `a × a : X ×_s X ⟶ s ×_s s`. -/
noncomputable abbrev prodMapStructure :
    pullback a a ⟶ pullback (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))) :=
  pullback.map a a (𝟙 _) (𝟙 _) a a (𝟙 _) (by simp) (by simp)

omit [IsProper a] in
/-- The structure morphism of `X ×_s X` factors through `a × a : X ×_s X ⟶ s ×_s s`. -/
lemma structureMorphismProduct_eq_prodMapStructure_comp :
    structureMorphismProduct a =
      prodMapStructure a ≫ structureMorphismProduct (𝟙 (Spec (.of Ω))) := by
  simp [structureMorphismProduct]

instance : IsProper (prodMapStructure a) := by
  have : IsProper (prodMapStructure a ≫ structureMorphismProduct (𝟙 (Spec (.of Ω)))) := by
    rw [← structureMorphismProduct_eq_prodMapStructure_comp]
    infer_instance
  exact IsProper.of_comp (prodMapStructure a) (structureMorphismProduct (𝟙 (Spec (.of Ω))))

variable (a K) in
/-- The *Verdier-duality exchange* `𝔻_s (Ra_! K) ⟶ Ra_* 𝔻_X K` of the proper `a : X ⟶ s`: the
inverse of the tensor–Hom exchange `Ra_* RHom(K, Ra^! ω_s) ≅ RHom(Ra_! K, ω_s)` followed by
`Ra^! ω_s ≅ ω_X`. -/
noncomputable def verdierDualExchangeMap :
    (verdierDual Λ (𝟙 (Spec (.of Ω)))).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) ⟶
      (R((a)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K)) :=
  ((derivedHomRightDerivedLowerShriekIsoOfFinite Λ a).inv.app (op K)).app
      (dualizingComplex Λ (𝟙 (Spec (.of Ω)))) ≫
    (R((a)_*[ModuleCat.{u + 1} Λ])).map (((RHom(X)[ModuleCat.{u + 1} Λ]).obj (op K)).map
      ((rightDerivedUpperShriekDualizingComplexIso Λ a (𝟙 _)
        (rightDerivedLowerShriekCompIso Λ a (𝟙 _))).hom ≫
        eqToHom (dualizingComplex_eq_of_eq Λ (Category.comp_id a))))

variable (a K) in
/-- The *Künneth map to the point* `Ra_! K ⊠ 𝔻_s (Ra_! K) ⟶ R(a × a)_* (K ⊠ 𝔻_X K)`: the
identification `Ra_! ≅ Ra_*` on the first factor, the Verdier-duality exchange on the second
factor and the Künneth map `Ra_* K ⊠ Ra_* 𝔻_X K ⟶ R(a × a)_* (K ⊠ 𝔻_X K)`. -/
noncomputable def kunnethPushforwardMap :
    externalProduct (ModuleCat.{u + 1} Λ) (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
        ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ⟶
      (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).obj
        (externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :=
  ((derivedTensor (ModuleCat.{u + 1} Λ) _).map
      ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app
          K))).app _ ≫
    ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj _).map
      ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).map
        (verdierDualExchangeMap a K)) ≫
    kunnethMapOfSquares (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.fst a a)
      (pullback.snd a a) (pullback.fst _ _) (pullback.snd _ _) a a (by simp) (by simp) K _

omit [IsProper a] in
/-- The diagonal of `X` followed by `a × a` is `a` followed by the diagonal of `s`. -/
lemma diagonal_comp_prodMapStructure :
    pullback.diagonal a ≫ prodMapStructure a = a ≫ pullback.diagonal (𝟙 (Spec (.of Ω))) := by
  ext <;> simp [-pullback.fst_comp_eq_toBase, -pullback.snd_comp_eq_toBase]

variable (a) in
/-- The comparison `R(a × a)_* RΔ_{X*} ≅ RΔ_{s*} Ra_*` of direct images through
`Δ_X ≫ (a × a) = a ≫ Δ_s`. -/
noncomputable def diagonalLowerStarIso :
    R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ]) ⋙
        R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ]) ≅
      R((a)_*[ModuleCat.{u + 1} Λ]) ⋙
        R((pullback.diagonal (𝟙 (Spec (.of Ω))))_*[ModuleCat.{u + 1} Λ]) :=
  rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ diagonal_comp_prodMapStructure ≪≫
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ rfl).symm

omit [IsProper a] in
/-- The restriction `LΔ^* Lp^* M ⟶ L(𝟙)^* M ⟶ M` to the diagonal of a pullback along a
projection `p` with `Δ ≫ p = 𝟙`. -/
private noncomputable def diagonalRestrictApp (p : pullback a a ⟶ X)
    (hp : pullback.diagonal a ≫ p = 𝟙 X)
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).obj
        ((L((p)^*[ModuleCat.{u + 1} Λ])).obj M) ⟶ M :=
  (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal a) p (𝟙 X)
    hp.symm).inv.app M ≫ (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app M

omit [IsProper a] [Finite Λ] in
@[reassoc]
private lemma diagonalRestrictApp_naturality (p : pullback a a ⟶ X)
    (hp : pullback.diagonal a ≫ p = 𝟙 X)
    {M M' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (f : M ⟶ M') :
    (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).map
        ((L((p)^*[ModuleCat.{u + 1} Λ])).map f) ≫ diagonalRestrictApp p hp M' =
      diagonalRestrictApp p hp M ≫ f := by
  rw [diagonalRestrictApp, diagonalRestrictApp, ← Functor.comp_map, NatTrans.naturality_assoc,
    NatTrans.naturality, Functor.id_map, Category.assoc]

omit [IsProper a] [Finite Λ] in
/-- Naturality of the identification `LΔ^* (M ⊠ N) ≅ M ⊗ N` of the restriction of an external
product to the diagonal. -/
@[reassoc]
lemma diagonalUpperStarExternalProductIso_hom_naturality
    {M M' N N' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : M ⟶ M') (g : N ⟶ N') :
    (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).map
        (((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).map
            ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).map f)).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).obj _).map
            ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map g) :
          externalProduct (ModuleCat.{u + 1} Λ) a a M N ⟶
            externalProduct (ModuleCat.{u + 1} Λ) a a M' N') ≫
        (diagonalUpperStarExternalProductIso a M' N').hom =
      (diagonalUpperStarExternalProductIso a M N).hom ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).map f).app N ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj M').map g := by
  have key : (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).map
        (((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).map
            ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).map f)).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).obj _).map
            ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map g)) ≫
      (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) (pullback.diagonal a) _ _).hom ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
        (diagonalRestrictApp (pullback.fst a a) (by simp) M')).app _ ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj M').map
        (diagonalRestrictApp (pullback.snd a a) (by simp) N') =
      (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) (pullback.diagonal a) _ _).hom ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
        (diagonalRestrictApp (pullback.fst a a) (by simp) M)).app _ ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj M).map
        (diagonalRestrictApp (pullback.snd a a) (by simp) N) ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).map f).app N ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj M').map g := by
    rw [Functor.map_comp, Category.assoc, leftDerivedUpperStarTensorIso_hom_naturality_right_assoc,
      leftDerivedUpperStarTensorIso_hom_naturality_left_assoc]
    simp only [bifunctor_map_app_comp_map, diagonalRestrictApp_naturality]
  rw [diagonalUpperStarExternalProductIso, diagonalUpperStarExternalProductIso]
  unfold diagonalRestrictApp at key
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  simpa only [Category.assoc] using key

variable (a) in
/-- The *lax monoidal map* `Ra_* A ⊗ Ra_* B ⟶ Ra_* (A ⊗ B)` of the direct image: the transpose of
`La^* (Ra_* A ⊗ Ra_* B) ≅ La^* Ra_* A ⊗ La^* Ra_* B ⟶ A ⊗ B`, the tensor comparison followed by
the counits. -/
noncomputable def lowerStarTensorMap
    (A B : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R((a)_*[ModuleCat.{u + 1} Λ])).obj A ⊗ (R((a)_*[ModuleCat.{u + 1} Λ])).obj B ⟶
      (R((a)_*[ModuleCat.{u + 1} Λ])).obj (A ⊗ B) :=
  (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).homEquiv _ _
    ((leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) a _ _).hom ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app A)).app _ ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj A).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app B))

/-- **The Künneth map on the diagonal**: the Künneth map
`Ra_* A ⊠ Ra_* B ⟶ R(a × a)_* (A ⊠ B)` followed by the direct image of the transpose of
`LΔ_X^* (A ⊠ B) ≅ A ⊗ B` is the transpose of `LΔ_s^* (Ra_* A ⊠ Ra_* B) ≅ Ra_* A ⊗ Ra_* B`
followed by the lax monoidal map, read through `R(a × a)_* RΔ_{X*} ≅ RΔ_{s*} Ra_*`. -/
theorem kunnethMapOfSquares_comp_map_homEquiv_diagonal
    (A B : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    kunnethMapOfSquares (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.fst a a)
        (pullback.snd a a) (pullback.fst _ _) (pullback.snd _ _) a a (by simp) (by simp) A B ≫
      (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (pullback.diagonal a)).homEquiv
          (externalProduct (ModuleCat.{u + 1} Λ) a a A B) (A ⊗ B)
          (diagonalUpperStarExternalProductIso a A B).hom) ≫
      (diagonalLowerStarIso a).hom.app (A ⊗ B) =
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (pullback.diagonal (𝟙 (Spec (.of Ω))))).homEquiv
        (externalProduct (ModuleCat.{u + 1} Λ) (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))
          ((R((a)_*[ModuleCat.{u + 1} Λ])).obj A) ((R((a)_*[ModuleCat.{u + 1} Λ])).obj B))
        ((R((a)_*[ModuleCat.{u + 1} Λ])).obj (A ⊗ B))
      ((diagonalUpperStarExternalProductIso (𝟙 (Spec (.of Ω))) _ _).hom ≫
        lowerStarTensorMap a A B) := by
  sorry

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- **Verdier duality defined by the trace**: the evaluation of `Ra_! K` is
`Ra_! K ⊗ 𝔻_s Ra_! K ⟶ Ra_* K ⊗ Ra_* 𝔻_X K ⟶ Ra_* (K ⊗ 𝔻_X K) ⟶ Ra_* ω_X ⟶ ω_s`, the identification
`Ra_! ≅ Ra_*` and the Verdier-duality exchange, the lax monoidal map, the evaluation of `K` and
the trace of `a`. -/
theorem verdierDualEvaluation_rightDerivedLowerShriek
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    ((derivedTensor (ModuleCat.{u + 1} Λ) _).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app
          K)).app _ ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj _).map (verdierDualExchangeMap a K) ≫
      lowerStarTensorMap a K ((verdierDual Λ a).obj (op K)) ≫
      (R((a)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K) ≫
      dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a) =
    verdierDualEvaluation Λ (𝟙 _) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) := by
  sorry

/-- **Evaluation, pushed forward to the point**: the evaluation kernel of `Ra_! K` is the Künneth
map to the point followed by the pushforward along `a × a` of the evaluation kernel `e_K` and the
trace `τ_a : Ra_* ω_X ⟶ ω_s`, read through `R(a × a)_* RΔ_{X*} ≅ RΔ_{s*} Ra_*`. -/
theorem kunnethPushforwardMap_comp_map_evaluationKernel_comp_trace
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    kunnethPushforwardMap a K ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map (evaluationKernel a K) ≫
        (diagonalLowerStarIso a).hom.app _ ≫
        (R((pullback.diagonal (𝟙 (Spec (.of Ω))))_*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a)) =
      evaluationKernel (𝟙 _) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) := by
  have hev := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
    (pullback.diagonal a)).homEquiv_naturality_right
      (diagonalUpperStarExternalProductIso a K ((verdierDual Λ a).obj (op K))).hom
      (verdierDualEvaluation Λ a K)
  have hD := (diagonalLowerStarIso (Λ := Λ) a).hom.naturality (verdierDualEvaluation Λ a K)
  simp only [Functor.comp_map] at hD
  rw [evaluationKernel, evaluationKernel, hev, Functor.map_comp, Category.assoc, reassoc_of% hD,
    ← Category.assoc (kunnethPushforwardMap a K), kunnethPushforwardMap]
  simp only [Category.assoc]
  rw [reassoc_of% (kunnethMapOfSquares_comp_map_homEquiv_diagonal (a := a) K
    ((verdierDual Λ a).obj (op K))), ← Functor.map_comp]
  refine (comp_comp_homEquiv_comp_map (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
    (pullback.diagonal (𝟙 (Spec (.of Ω))))) _ _ _ _).trans ?_
  simp only [Category.assoc]
  rw [diagonalUpperStarExternalProductIso_hom_naturality_assoc]
  exact_mod_proofs congrArg (fun t ↦ (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
    (pullback.diagonal (𝟙 (Spec (.of Ω))))).homEquiv _ _
      ((diagonalUpperStarExternalProductIso (𝟙 (Spec (.of Ω))) _ _).hom ≫ t))
    (verdierDualEvaluation_rightDerivedLowerShriek (a := a) hK)

/-- **Evaluation, pushed forward to the point**: the Künneth map to the point, followed by the
pushforward along `a × a` of the evaluation kernel `e_K`, the trace of the diagonal of `X` and
the trace of `a × a`, is the evaluation kernel of `Ra_! K` followed by the trace of the diagonal
of `s`. -/
theorem kunnethPushforwardMap_comp_map_evaluationKernel
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    kunnethPushforwardMap a K ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map
          (evaluationKernel a K ≫ diagonalTrace a) ≫
        dualizingComplexTrace Λ (prodMapStructure a) (structureMorphismProduct (𝟙 _))
          structureMorphismProduct_eq_prodMapStructure_comp.symm =
      evaluationKernel (𝟙 _) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫ diagonalTrace (𝟙 _) := by
  have h₁ := map_dualizingComplexTrace_comp_dualizingComplexTrace Λ (pullback.diagonal a)
    (prodMapStructure a) _ diagonal_comp_prodMapStructure
    structureMorphismProduct_eq_prodMapStructure_comp.symm
    (diagonal_comp_structureMorphismProduct (a := a))
    (by rw [Category.assoc, diagonal_comp_structureMorphismProduct, Category.comp_id])
  have h₂ := map_dualizingComplexTrace_comp_dualizingComplexTrace Λ a
    (pullback.diagonal (𝟙 (Spec (.of Ω)))) _ rfl
    (diagonal_comp_structureMorphismProduct (a := 𝟙 (Spec (.of Ω)))) (Category.comp_id a)
    (by rw [Category.assoc, diagonal_comp_structureMorphismProduct, Category.comp_id])
  rw [← kunnethPushforwardMap_comp_map_evaluationKernel_comp_trace hK]
  simp only [Functor.map_comp, Category.assoc, diagonalTrace, diagonalLowerStarIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app]
  rw [h₁, h₂, Iso.inv_hom_id_app_assoc]

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
