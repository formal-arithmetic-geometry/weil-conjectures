/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Triangulated.RowAdditivity
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.EvaluationKernelNaturality
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.SupportedClassNaturality

/-!
# Additivity of trace classes along a distinguished triangle, finite coefficients

Let `c = (C, c₁, c₂, u)` be a cohomological correspondence on `K ∈ Dctf(X, Λ)` with support
`s = (c₁, c₂) : C ⟶ X ×_s X`, and `K' ⟶ K ⟶ K'' ⟶ K'⟦1⟧` a distinguished triangle of objects of
`Dctf(X, Λ)` with coefficient maps `u'`, `u''` on `K'`, `K''` which form with `u` a morphism of
the triangles `Lc₂^* (-)` and `Rc₁^! (-)`. If the four corner morphism groups vanish

* `Rs_! Λ_C ⟶ (K'' ⊠ 𝔻 K')⟦-1⟧`, `K' ⊠ 𝔻 K ⟶ (K'' ⊠ 𝔻 K')⟦-1⟧`, `K ⊠ 𝔻 K'' ⟶ (K'' ⊠ 𝔻 K')⟦-1⟧`,
* `(K' ⊠ 𝔻 K'')⟦1⟧ ⟶ RΔ_* ω_X`,

then the trace classes are additive, `Tr_c(u) = Tr_c(u') + Tr_c(u'')`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_eq_add_of_distTriang`).

## Main statements

- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_eq_add_of_distTriang`.

## Implementation details

The trace class is the image of `e_K ∘ σ_K(u)` under an additive map
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_eq_traceClassOfKernel`). As for
`ℚ̄_ℓ`-coefficients (`ProEtale.CondensedRing.Correspondence.traceClass_eq_add_of_distTriang`),
the triangulated lemma `CategoryTheory.Pretriangulated.comp_eq_add_of_distTriang` is applied to the
three rows `K' ⊠ N ⟶ K ⊠ N ⟶ K'' ⊠ N` for `N = 𝔻 K, 𝔻 K', 𝔻 K''`, with the dinaturality of the
evaluation kernel (`AlgebraicGeometry.Etale.externalProductMap_comp_evaluationKernel`) and the
naturality of the supported classes
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.supportedClass_naturality`). This avoids
the filtered derived category of Varshavsky, Prop. 1.5.10.

## References

* Y. Varshavsky, *Lefschetz–Verdier trace formula and a generalization of a theorem of Fujiwara*,
  Prop. 1.5.10; SGA 5, III 4.13.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- For a functor `V = H(-, ω)` with `H` the internal hom of a monoidal preadditive closed category,
`V` sends zero morphisms to zero. The functors are variables, so that the lemma can be instantiated
in the spelling of the derived categories of étale sheaves. -/
private lemma map_op_zero_aux {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [MonoidalCategory 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalClosed 𝒞] (H : 𝒞ᵒᵖ ⥤ 𝒞 ⥤ 𝒞)
    (hH : H = MonoidalClosed.internalHom) (ω : 𝒞) (V : 𝒞ᵒᵖ ⥤ 𝒞) (hV : V = H.flip.obj ω)
    (K₁ K₂ : 𝒞) : V.map (0 : K₁ ⟶ K₂).op = 0 := by
  subst hV hH
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry ((MonoidalClosed.pre (0 : K₁ ⟶ K₂)).app _) = _
  rw [MonoidalClosed.uncurry_pre, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  refine Eq.symm ((MonoidalClosed.uncurry_eq _).trans ?_)
  exact (congrArg (· ≫ _) (MonoidalPreadditive.whiskerLeft_zero (X := unop (op K₁)))).trans
    zero_comp

/-- **Additivity of trace classes along a distinguished triangle**: for a distinguished triangle
`K' ⟶ K ⟶ K'' ⟶ K'⟦1⟧` in `Dctf(X, Λ)` and coefficient maps `u'`, `u''` on `K'`, `K''` forming
with the coefficient map `u` of `c` a morphism of triangles, if the four corner morphism groups
`h₁`–`h₄` vanish then `Tr_c(u) = Tr_c(u') + Tr_c(u'')`. -/
theorem traceClass_eq_add_of_distTriang (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    {K' K'' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hK' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K')
    (hK'' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K'')
    {ε : K' ⟶ K} {η : K ⟶ K''} {δ : K'' ⟶ K'⟦(1 : ℤ)⟧} (hT : Triangle.mk ε η δ ∈ distTriang _)
    (u' : (D((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K' ⟶ (R(c.c₁)^![Λ]).obj K')
    (u'' : (D((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K'' ⟶ (R(c.c₁)^![Λ]).obj K'')
    (hu' : (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).map ε ≫ c.coeff =
      (c.withCoeff K' u').coeff ≫ (R(c.c₁)^![Λ]).map ε)
    (hu'' : (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).map η ≫ (c.withCoeff K'' u'').coeff =
      c.coeff ≫ (R(c.c₁)^![Λ]).map η)
    (h₁ : ∀ φ : (R(c.support)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ _) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a K'' ((verdierDual Λ a).obj (op K')))⟦(-1 : ℤ)⟧,
        φ = 0)
    (h₂ : ∀ φ : externalProduct (ModuleCat.{u + 1} Λ) a a K' ((verdierDual Λ a).obj (op K)) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a K'' ((verdierDual Λ a).obj (op K')))⟦(-1 : ℤ)⟧,
        φ = 0)
    (h₃ : ∀ φ : externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K'')) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a K'' ((verdierDual Λ a).obj (op K')))⟦(-1 : ℤ)⟧,
        φ = 0)
    (h₄ : ∀ φ : (externalProduct (ModuleCat.{u + 1} Λ) a a K'
        ((verdierDual Λ a).obj (op K'')))⟦(1 : ℤ)⟧ ⟶
      (R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a), φ = 0) :
    c.traceClass hK =
      @HAdd.hAdd (BorelMooreSection Λ c.fixedSchemeHom) _ _ instHAdd
        ((c.withCoeff K' u').traceClass hK') ((c.withCoeff K'' u'').traceClass hK'') := by
  rw [traceClass_eq_traceClassOfKernel, traceClass_eq_traceClassOfKernel,
    traceClass_eq_traceClassOfKernel]
  refine (congrArg c.traceClassOfKernel ?_).trans (map_add c.traceClassOfKernel _ _)
  have hεη : ε ≫ η = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hDcomp : (verdierDual Λ a).map η.op ≫ (verdierDual Λ a).map ε.op = 0 := by
    rw [← Functor.map_comp, ← op_comp, hεη]
    exact map_op_zero_aux RHom(X)[ModuleCat.{u + 1} Λ] (by rfl) _ (verdierDual Λ a) (by rfl) K' K''
  have hσ₁ := c.supportedClass_naturality hK' hK ε u' c.u hu'
  have hσ₂ := c.supportedClass_naturality hK hK'' η c.u u'' hu''
  obtain ⟨_, h₀'⟩ := exists_distTriang_externalProductMap a a hT
    ((verdierDual Λ a).obj (op K))
  obtain ⟨_, h₁'⟩ := exists_distTriang_externalProductMap a a hT
    ((verdierDual Λ a).obj (op K'))
  obtain ⟨_, h₂'⟩ := exists_distTriang_externalProductMap a a hT
    ((verdierDual Λ a).obj (op K''))
  exact comp_eq_add_of_distTriang h₀' h₁' h₂' _ _ _ _ _
    (externalProductMap_exchange a a ε _) (externalProductMap_exchange a a η _)
    (externalProductMap_exchange a a η _)
    (by rw [← externalProductMap_comp, Category.comp_id, hDcomp, externalProductMap_zero_right])
    (by rw [← externalProductMap_comp, Category.comp_id, hDcomp, externalProductMap_zero_right])
    _ _ _ (externalProductMap_comp_evaluationKernel a ε)
    (externalProductMap_comp_evaluationKernel a η).symm _ _ _ hσ₁ hσ₂.symm h₁ h₂ h₃ h₄

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
