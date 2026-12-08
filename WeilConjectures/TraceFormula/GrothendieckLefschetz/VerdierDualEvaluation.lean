/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.PoincareIdentification
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.EvaluationPushforward
public import WeilConjectures.Tactic.ExactModProofs

/-!
# Verdier duality of a proper direct image and the evaluation kernels

Let `Ω` be a field, `Λ` a finite ring, `X` a proper `Ω`-scheme with structure morphism `a`,
`s = Spec Ω` and `K ∈ D(X, Λ)`. Verdier duality for the proper `a` is defined through the trace
`τ_a : Ra_* ω_X ⟶ ω_s`, so it identifies the evaluation of `Ra_! K` with the direct image of the
evaluation of `K` followed by `τ_a`
(`CohomologicalCorrespondence.verdierDualEvaluation_rightDerivedLowerShriek`):
`Ra_! K ⊗ 𝔻_s Ra_! K ⟶ Ra_* K ⊗ Ra_* 𝔻_X K ⟶ Ra_* (K ⊗ 𝔻_X K) ⟶ Ra_* ω_X ⟶ ω_s` is the
evaluation. Together with the restriction of the Künneth map to the diagonals
(`CohomologicalCorrespondence.kunnethMapOfSquares_comp_map_homEquiv_diagonal`)
this shows that the Künneth map to the point `ρ : Ra_! K ⊠ 𝔻_s (Ra_! K) ⟶ Rq_* (K ⊠ 𝔻_X K)`,
`q = a × a`, exchanges the evaluation kernels
(`CohomologicalCorrespondence.kunnethPushforwardMap_comp_map_evaluationKernel`).

## Implementation details

The evaluation of `Ra_! K` is the inverse of the tensor–Hom exchange followed by the exchange
pairing (`AlgebraicGeometry.Etale.uncurry_derivedHomLowerShriekIsoOfAdjunction_hom_app_app`), and
the mixed-support cup product of the pairing is the cup product of the direct image
(`AlgebraicGeometry.Etale.mixedSupportCupProduct_comp_lowerShriekIsoLowerStar`). The assembly is
an abstract statement about a bifunctor, all of whose arguments are unified from the goal. To
keep the kernel checks cheap, the steps are stated with the evaluation
`AlgebraicGeometry.Etale.derivedHomEvaluation`, whose source is spelled through the derived
tensor product as a bifunctor, and `RHom(K, φ)` is written through `RHom(-, -).flip`, the
spelling of the Verdier dual.
-/

@[expose] public section

universe u' u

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
/-- Pushing a commutative square forward along `F` and composing with `τ`, for a natural
transformation `ι : F ⟶ G`. -/
private lemma map_comp_map_comp_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F G : 𝒞 ⥤ 𝒟)
    (ι : F ⟶ G) {A B C E : 𝒞} {W : 𝒟} (x : A ⟶ B) (y : B ⟶ C) (z : A ⟶ E) (φ : E ⟶ C)
    (τ : F.obj C ⟶ W) (c : G.obj E ⟶ W) (hxy : x ≫ y = z ≫ φ) (hτ : F.map φ ≫ τ = ι.app E ≫ c)
    (hn : F.map z ≫ ι.app E = ι.app A ≫ G.map z) :
    F.map x ≫ F.map y ≫ τ = ι.app A ≫ G.map z ≫ c := by
  rw [← F.map_comp_assoc, hxy, F.map_comp_assoc, hτ, reassoc_of% hn]

omit [Finite Λ] in
/-- An abstract form of the Verdier-duality evaluation of a direct image: for a bifunctor `T`, a
composite through `T` of morphisms in each variable, a lax monoidal map `μ₁` and a map `r` is
`ev`, as soon as `μ₁` is natural in the second variable, `r` is compatible with the cup product
`cup` and `ev` factors through `cup`. -/
private lemma map_app_comp_obj_map_comp_eq {𝒟 : Type*} [Category 𝒟] (T : 𝒟 ⥤ 𝒟 ⥤ 𝒟)
    {P P' Q Z' D' M₀ M W J : 𝒟} (i : P ⟶ P') (e : Q ⟶ Z') (ψ : Z' ⟶ D')
    (μ₁ : (T.obj P').obj D' ⟶ M) (r : M ⟶ W) (μ₀ : (T.obj P').obj Z' ⟶ M₀) (s : M₀ ⟶ M)
    (j : M₀ ⟶ J) (c : J ⟶ W) (cup : (T.obj P).obj Z' ⟶ J) (ev : (T.obj P).obj Q ⟶ W)
    (h₁ : (T.obj P').map ψ ≫ μ₁ = μ₀ ≫ s) (h₂ : s ≫ r = j ≫ c)
    (h₃ : (T.map i).app Z' ≫ μ₀ ≫ j = cup) (hev : ev = (T.obj P).map e ≫ cup ≫ c) :
    (T.map i).app Q ≫ (T.obj P').map (e ≫ ψ) ≫ μ₁ ≫ r = ev := by
  rw [hev, ← h₃, Functor.map_comp, Category.assoc, reassoc_of% h₁, h₂,
    ← (T.map i).naturality_assoc]
  simp only [Category.assoc]

section Generic

variable (𝒜 : Type u') [Category.{u + 1} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{u + 1} 𝒜]
  [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜] [SymmetricCategory 𝒜] [MonoidalClosed 𝒜]
  [Abelian.HasFunctorialFlatResolution 𝒜]
  {F𝒜 : 𝒜 → 𝒜 → Type (u + 1)} {C𝒜 : 𝒜 → Type (u + 1)}
  [∀ X Y, FunLike (F𝒜 X Y) (C𝒜 X) (C𝒜 Y)] [ConcreteCategory.{u + 1} 𝒜 F𝒜]
  [Etale.UpperStarPreservesFlat 𝒜] [(CategoryTheory.forget 𝒜).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u + 1, u + 1} (CategoryTheory.forget 𝒜)]
  [∀ Z : Scheme.{u}, Z.smallEtaleTopology.HasSheafCompose (CategoryTheory.forget 𝒜)]

/-- The evaluation `K ⊗ RHom(K, N) ⟶ N`, the counit of the tensor–Hom adjunction, with the
derived tensor product spelled as a bifunctor. -/
noncomputable def derivedHomEvaluation {X : Scheme.{u}}
    (K N : DerivedCategory (Sheaf X.smallEtaleTopology 𝒜)) :
    ((derivedTensor 𝒜 X).obj K).obj (((RHom(X)[𝒜]).obj (op K)).obj N) ⟶ N :=
  (derivedTensorHomAdjunction 𝒜 K).counit.app N

/-- The evaluation of `Ra_! M` is the inverse of the tensor–Hom exchange
`Ra_* RHom(M, G N) ≅ RHom(Ra_! M, N)` followed by the exchange pairing. -/
private lemma ihom_ev_app_rightDerivedLowerShriek_eq {X Y : Scheme.{u}} (a : X ⟶ Y)
    [HasCompactification a] [IsIso (projectionMap 𝒜 a)]
    {G : DerivedCategory (Sheaf Y.smallEtaleTopology 𝒜) ⥤
      DerivedCategory (Sheaf X.smallEtaleTopology 𝒜)} (adj : R(a)_![𝒜] ⊣ G)
    (M : DerivedCategory (Sheaf X.smallEtaleTopology 𝒜))
    (N : DerivedCategory (Sheaf Y.smallEtaleTopology 𝒜)) :
    (ihom.ev ((R(a)_![𝒜]).obj M)).app N =
      (R(a)_![𝒜]).obj M ◁
          ((derivedHomLowerShriekIsoOfAdjunction 𝒜 a adj).app (op M)).inv.app N ≫
        mixedSupportCupProduct 𝒜 a M _ ≫ (R(a)_![𝒜]).map (derivedHomEvaluation 𝒜 M (G.obj N)) ≫
          adj.counit.app N := by
  change _ = _ ≫ exchangePairing 𝒜 a adj M N
  rw [← uncurry_derivedHomLowerShriekIsoOfAdjunction_hom_app_app]
  erw [← MonoidalClosed.uncurry_natural_left, Iso.inv_hom_id_app]
  exact (MonoidalClosed.uncurry_id_eq_ev _ _).symm

/-- The cup product of the direct image, read through `Ra_! ≅ Ra_*`, is the mixed-support cup
product. -/
private lemma rightDerivedLowerStarCupProduct_comp_inv {X Y : Scheme.{u}} (a : X ⟶ Y)
    [IsProper a] (K L : DerivedCategory (Sheaf X.smallEtaleTopology 𝒜)) :
    ((derivedTensor 𝒜 Y).map ((rightDerivedLowerShriekIsoRightDerivedLowerStar 𝒜 a).hom.app
          K)).app _ ≫
        rightDerivedLowerStarCupProduct 𝒜 a K L ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar 𝒜 a).inv.app _ =
      mixedSupportCupProduct 𝒜 a K L := by
  rw [← reassoc_of% (mixedSupportCupProduct_comp_lowerShriekIsoLowerStar 𝒜 a K L),
    Iso.hom_inv_id_app, Category.comp_id]

end Generic

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

section ProperInstance

/- The identification `Ra_! ≅ Ra_*` is stated with the compactification `a` of the proper `a`,
while the generic statements on `Ra_!` are instantiated with the compactification found by
instance search; they are made to agree, so that the kernel does not compare the two. -/
attribute [local instance 2000] AlgebraicGeometry.HasCompactification.of_isProper

/-- The evaluation of `K` read through `RHom(K, φ)`. -/
private lemma whiskerLeft_map_comp_verdierDualEvaluation
    {ω : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : ω ⟶ dualizingComplex Λ a) :
    K ◁ ((RHom(X)[ModuleCat.{u + 1} Λ]).flip.map φ).app (op K) ≫ verdierDualEvaluation Λ a K =
      derivedHomEvaluation _ K ω ≫ φ :=
  (ihom.ev K).naturality φ

/-- The trace of `a` read through `Ra^! ω_s ≅ ω_X` is `Ra_* ≅ Ra_!` followed by the counit of
`Ra_! ⊣ Ra^!`. -/
private lemma map_comp_dualizingComplexTrace :
    (R((a)_*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekDualizingComplexIso Λ a (𝟙 _)
          (rightDerivedLowerShriekCompIso Λ a (𝟙 _))).hom ≫
          eqToHom (dualizingComplex_eq_of_eq Λ (Category.comp_id a))) ≫
        dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a) =
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).inv.app _ ≫
        (rightDerivedUpperShriekAdjunction Λ a).counit.app
          (dualizingComplex Λ (𝟙 (Spec (.of Ω)))) := by
  rw [dualizingComplexTrace, ← Functor.map_comp_assoc, Category.assoc, eqToHom_trans]
  simp only [eqToHom_refl, Category.comp_id]
  rw [(rightDerivedLowerShriekIsoRightDerivedLowerStar _ a).inv.naturality_assoc,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

set_option hygiene false in
/-- The identification `Ra_! ≅ Ra_*`. -/
local notation "Iₐ" => rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a

set_option hygiene false in
/-- The dualizing complex `ω_s` of the point. -/
local notation "ωₛ" => dualizingComplex Λ (𝟙 (Spec (.of Ω)))

set_option hygiene false in
/-- The object `RHom(K, Ra^! ω_s)`. -/
local notation "Zₐ" => ((RHom(X)[ModuleCat.{u + 1} Λ]).obj (op K)).obj ((R(a)^![Λ]).obj ωₛ)

set_option hygiene false in
/-- The identification `Ra^! ω_s ≅ ω_X`. -/
local notation "φₐ" => (rightDerivedUpperShriekDualizingComplexIso Λ a (𝟙 _)
  (rightDerivedLowerShriekCompIso Λ a (𝟙 _))).hom ≫
    eqToHom (dualizingComplex_eq_of_eq Λ (Category.comp_id a))

/-- The cup product of the direct image is natural with respect to `RHom(K, φ)`. -/
private lemma map_map_comp_rightDerivedLowerStarCupProduct :
    ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj ((R((a)_*[ModuleCat.{u + 1} Λ])).obj K)).map
        ((R((a)_*[ModuleCat.{u + 1} Λ])).map
          (((RHom(X)[ModuleCat.{u + 1} Λ]).flip.map (φₐ)).app (op K))) ≫
      rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a K ((verdierDual Λ a).obj (op K)) =
    rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a K Zₐ ≫
      (R((a)_*[ModuleCat.{u + 1} Λ])).map
        (K ◁ ((RHom(X)[ModuleCat.{u + 1} Λ]).flip.map (φₐ)).app (op K)) :=
  rightDerivedLowerStarCupProduct_naturality_right K _

/-- Naturality of `Ra_* ≅ Ra_!` at the evaluation. -/
private lemma map_derivedHomEvaluation_comp_inv_app :
    (R((a)_*[ModuleCat.{u + 1} Λ])).map (derivedHomEvaluation _ K ((R(a)^![Λ]).obj ωₛ)) ≫
      (Iₐ).inv.app ((R(a)^![Λ]).obj ωₛ) =
    (Iₐ).inv.app (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj K).obj Zₐ) ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map (derivedHomEvaluation _ K ((R(a)^![Λ]).obj ωₛ)) :=
  (Iₐ).inv.naturality _

/-- The direct image of the evaluation of `K` read through `RHom(K, φ)`. -/
private lemma map_whiskerLeft_comp_map_verdierDualEvaluation :
    (R((a)_*[ModuleCat.{u + 1} Λ])).map
        (K ◁ ((RHom(X)[ModuleCat.{u + 1} Λ]).flip.map (φₐ)).app (op K)) ≫
      (R((a)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K) =
    (R((a)_*[ModuleCat.{u + 1} Λ])).map (derivedHomEvaluation _ K ((R(a)^![Λ]).obj ωₛ)) ≫
      (R((a)_*[ModuleCat.{u + 1} Λ])).map (φₐ) :=
  (Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (whiskerLeft_map_comp_verdierDualEvaluation (φₐ))).trans (Functor.map_comp _ _ _))

/-- The direct image of the evaluation of `K` followed by the trace of `a` is `Ra_* ≅ Ra_!`
followed by the evaluation and the counit of `Ra_! ⊣ Ra^!`. -/
private lemma map_whiskerLeft_comp_map_verdierDualEvaluation_comp_trace :
    (R((a)_*[ModuleCat.{u + 1} Λ])).map
        (K ◁ ((RHom(X)[ModuleCat.{u + 1} Λ]).flip.map (φₐ)).app (op K)) ≫
      (R((a)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K) ≫
      dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a) =
    (Iₐ).inv.app (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj K).obj Zₐ) ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map (derivedHomEvaluation _ K ((R(a)^![Λ]).obj ωₛ)) ≫
      (rightDerivedUpperShriekAdjunction Λ a).counit.app ωₛ := by
  rw [reassoc_of% map_whiskerLeft_comp_map_verdierDualEvaluation, map_comp_dualizingComplexTrace,
    reassoc_of% map_derivedHomEvaluation_comp_inv_app]

/-- The cup product of the direct image, read through `Ra_! ≅ Ra_*`, is the mixed-support cup
product. -/
private lemma map_app_comp_rightDerivedLowerStarCupProduct_comp_inv_app :
    ((derivedTensor (ModuleCat.{u + 1} Λ) _).map ((Iₐ).hom.app K)).app
        ((R((a)_*[ModuleCat.{u + 1} Λ])).obj Zₐ) ≫
      rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a K Zₐ ≫
        (Iₐ).inv.app (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj K).obj Zₐ) =
    mixedSupportCupProduct (ModuleCat.{u + 1} Λ) a K Zₐ := by
  exact rightDerivedLowerStarCupProduct_comp_inv _ a K _

/-- The evaluation of `Ra_! K` is the inverse of the tensor–Hom exchange followed by the
mixed-support cup product, the evaluation of `K` and the counit of `Ra_! ⊣ Ra^!`. -/
private lemma verdierDualEvaluation_rightDerivedLowerShriek_eq_exchange :
    verdierDualEvaluation Λ (𝟙 _) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) =
      ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).map
          (((derivedHomRightDerivedLowerShriekIsoOfFinite Λ a).inv.app (op K)).app ωₛ) ≫
        mixedSupportCupProduct (ModuleCat.{u + 1} Λ) a K Zₐ ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map (derivedHomEvaluation _ K ((R(a)^![Λ]).obj ωₛ)) ≫
        (rightDerivedUpperShriekAdjunction Λ a).counit.app ωₛ := by
  have := isIso_projectionMap_of_finite Λ a
  exact ihom_ev_app_rightDerivedLowerShriek_eq (ModuleCat.{u + 1} Λ) a
    (rightDerivedUpperShriekAdjunction Λ a) K ωₛ

/-- `CohomologicalCorrespondence.verdierDualEvaluation_rightDerivedLowerShriek`, with the
compactification of `a` given by `a` itself. -/
private theorem verdierDualEvaluation_rightDerivedLowerShriek_aux :
    ((derivedTensor (ModuleCat.{u + 1} Λ) _).map ((Iₐ).hom.app K)).app _ ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj _).map (verdierDualExchangeMap a K) ≫
      rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a K ((verdierDual Λ a).obj (op K)) ≫
      (R((a)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K) ≫
      dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a) =
    verdierDualEvaluation Λ (𝟙 _) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) :=
  map_app_comp_obj_map_comp_eq (derivedTensor (ModuleCat.{u + 1} Λ) _) _ _ _ _ _ _ _ _ _ _ _
    map_map_comp_rightDerivedLowerStarCupProduct
    map_whiskerLeft_comp_map_verdierDualEvaluation_comp_trace
    map_app_comp_rightDerivedLowerStarCupProduct_comp_inv_app
    verdierDualEvaluation_rightDerivedLowerShriek_eq_exchange

end ProperInstance

/-- **Verdier duality defined by the trace**: the evaluation of `Ra_! K` is
`Ra_! K ⊗ 𝔻_s Ra_! K ⟶ Ra_* K ⊗ Ra_* 𝔻_X K ⟶ Ra_* (K ⊗ 𝔻_X K) ⟶ Ra_* ω_X ⟶ ω_s`, the identification
`Ra_! ≅ Ra_*` and the Verdier-duality exchange, the cup product of the direct image, the evaluation
of `K` and the trace of `a`. -/
theorem verdierDualEvaluation_rightDerivedLowerShriek :
    ((derivedTensor (ModuleCat.{u + 1} Λ) _).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app
          K)).app _ ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj _).map (verdierDualExchangeMap a K) ≫
      rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a K ((verdierDual Λ a).obj (op K)) ≫
      (R((a)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K) ≫
      dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a) =
    verdierDualEvaluation Λ (𝟙 _) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) := by
  cast_proofs verdierDualEvaluation_rightDerivedLowerShriek_aux (a := a) (K := K)

/-- **Evaluation, pushed forward to the point**: the evaluation kernel of `Ra_! K` is the Künneth
map to the point followed by the pushforward along `a × a` of the evaluation kernel `e_K` and the
trace `τ_a : Ra_* ω_X ⟶ ω_s`, read through `R(a × a)_* RΔ_{X*} ≅ RΔ_{s*} Ra_*`. -/
theorem kunnethPushforwardMap_comp_map_evaluationKernel_comp_trace :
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
    (verdierDualEvaluation_rightDerivedLowerShriek (a := a) (K := K))

/-- **Evaluation, pushed forward to the point**: the Künneth map to the point, followed by the
pushforward along `a × a` of the evaluation kernel `e_K`, the trace of the diagonal of `X` and
the trace of `a × a`, is the evaluation kernel of `Ra_! K` followed by the trace of the diagonal
of `s`. -/
theorem kunnethPushforwardMap_comp_map_evaluationKernel :
    kunnethPushforwardMap a K ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map
          (evaluationKernel a K ≫ diagonalTrace a) ≫
        dualizingComplexTrace Λ (prodMapStructure a) (structureMorphismProduct (𝟙 _))
          structureMorphismProduct_eq_prodMapStructure_comp.symm =
      evaluationKernel (𝟙 _) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫ diagonalTrace (𝟙 _) := by
  have h₁ := map_dualizingComplexTrace_comp_dualizingComplexTrace Λ (pullback.diagonal a)
    (prodMapStructure a) _ rfl structureMorphismProduct_eq_prodMapStructure_comp.symm
    (diagonal_comp_structureMorphismProduct (a := a))
    (by rw [Category.assoc, ← structureMorphismProduct_eq_prodMapStructure_comp,
      diagonal_comp_structureMorphismProduct])
  have h₂ := map_dualizingComplexTrace_comp_dualizingComplexTrace Λ a
    (pullback.diagonal (𝟙 (Spec (.of Ω)))) _ diagonal_comp_prodMapStructure.symm
    (diagonal_comp_structureMorphismProduct (a := 𝟙 (Spec (.of Ω)))) (Category.comp_id a)
    (by rw [Category.assoc, ← structureMorphismProduct_eq_prodMapStructure_comp,
      diagonal_comp_structureMorphismProduct])
  rw [← kunnethPushforwardMap_comp_map_evaluationKernel_comp_trace (a := a) (K := K)]
  simp only [Functor.map_comp, Category.assoc, diagonalTrace, diagonalLowerStarIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app]
  rw [h₁, h₂, Iso.inv_hom_id_app_assoc]

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
