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
# The Künneth map to the point

Let `Ω` be a field, `Λ` a finite ring, `X` a proper `Ω`-scheme with structure morphism `a`,
`s = Spec Ω`, `q = a × a : X ×_s X ⟶ s ×_s s` and `K ∈ Dctf(X, Λ)`. This file defines the
*Künneth map to the point* `ρ : Ra_! K ⊠ 𝔻_s (Ra_! K) ⟶ Rq_* (K ⊠ 𝔻_X K)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethPushforwardMap`), built from
`Ra_! ≅ Ra_*`, the Verdier-duality exchange `𝔻_s Ra_! K ⟶ Ra_* 𝔻_X K`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.verdierDualExchangeMap`) and the Künneth
map, and shows that the Künneth map restricted to the diagonals is the cup product
`Ra_* A ⊗ Ra_* B ⟶ Ra_* (A ⊗ B)` of the direct image
(`CohomologicalCorrespondence.kunnethMapOfSquares_comp_map_homEquiv_diagonal`), a coherence of
the composition isomorphisms of the derived pullbacks with their tensor comparisons. The cup
product is the `μ` of `CategoryTheory.Adjunction.rightAdjointLaxMonoidal`
(`CohomologicalCorrespondence.rightDerivedLowerStarCupProduct_eq_μ`).

That `ρ` exchanges the evaluation kernels is shown in
`WeilConjectures.TraceFormula.GrothendieckLefschetz.VerdierDualEvaluation`.

## Implementation details

The objects of `D(X ×_s X)` appear spelled both through `pullback a a` and through
`pullback.diagonalObj a`. To keep the kernel checks cheap, the final step of the Künneth
coherence is an abstract statement about functors and bifunctors
(`tensorComparison_comp_eq_of_eq`), all of whose arguments are unified from the goal; the
restriction maps of the diagonal are wrapped in the private definition `diagonalRestrictApp`.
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
/-- Postcomposing the transpose of a composite with the image of a morphism. -/
private lemma homEquiv_comp_comp_map {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {F : 𝒞 ⥤ 𝒟}
    {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) {A : 𝒞} {B C D : 𝒟} (x : F.obj A ⟶ B) (y : B ⟶ C) (z : C ⟶ D) :
    adj.homEquiv _ _ (x ≫ y) ≫ G.map z = adj.homEquiv _ _ (x ≫ y ≫ z) := by
  rw [← Adjunction.homEquiv_naturality_right, Category.assoc]

omit [Finite Λ] in
/-- Two morphisms in each variable of a bifunctor, composed alternately. -/
private lemma bifunctor_map_app_comp_map {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    (T : 𝒞 ⥤ 𝒟 ⥤ ℰ) {A A' A'' : 𝒞} {B B' B'' : 𝒟} (a : A ⟶ A') (a' : A' ⟶ A'')
    (b : B ⟶ B') (b' : B' ⟶ B'') :
    (T.map a).app B ≫ (T.obj A').map b ≫ (T.map a').app B' ≫ (T.obj A'').map b' =
      (T.map (a ≫ a')).app B ≫ (T.obj A'').map (b ≫ b') := by
  rw [(T.map a').naturality_assoc]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

omit [Finite Λ] in
/-- Transposing a composite of two adjoint morphisms through a composite of left adjoints. -/
private lemma map_comp_map_map_comp_compIso_hom_comp_counit {𝒞 𝒟 ℰ : Type*} [Category 𝒞]
    [Category 𝒟] [Category ℰ] {F₁ : 𝒞 ⥤ 𝒟} {G₁ : 𝒟 ⥤ 𝒞} (adj₁ : F₁ ⊣ G₁) {F₂ : 𝒟 ⥤ ℰ}
    {G₂ : ℰ ⥤ 𝒟} (adj₂ : F₂ ⊣ G₂) {F : 𝒞 ⥤ ℰ} (e : F ≅ F₁ ⋙ F₂) {M : 𝒞} {Q : 𝒟} {T : ℰ}
    (κ : M ⟶ G₁.obj Q) (η : Q ⟶ G₂.obj T) :
    F.map κ ≫ F.map (G₁.map η) ≫ e.hom.app _ ≫ F₂.map (adj₁.counit.app _) ≫
        adj₂.counit.app T =
      e.hom.app M ≫ F₂.map ((adj₁.homEquiv _ _).symm κ) ≫ (adj₂.homEquiv _ _).symm η := by
  have h := e.hom.naturality (κ ≫ G₁.map η)
  simp only [Functor.comp_map] at h
  rw [← F.map_comp_assoc, reassoc_of% h]
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have hc := adj₁.counit.naturality η
  simp only [Functor.comp_map, Functor.id_map] at hc
  rw [← F₂.map_comp_assoc (F₁.map (G₁.map η)), hc, F₂.map_comp_assoc]

omit [Finite Λ] in
/-- Transposing an adjoint morphism through a composite of left adjoints. -/
private lemma map_compIso_hom_comp_counit {𝒞 𝒟 ℰ : Type*} [Category 𝒞]
    [Category 𝒟] [Category ℰ] {F₁ : 𝒞 ⥤ 𝒟} {G₁ : 𝒟 ⥤ 𝒞} (adj₁ : F₁ ⊣ G₁) {F₂ : 𝒟 ⥤ ℰ}
    {G₂ : ℰ ⥤ 𝒟} (adj₂ : F₂ ⊣ G₂) {F : 𝒞 ⥤ ℰ} (e : F ≅ F₁ ⋙ F₂) {M : 𝒞} {T : ℰ}
    (κ : M ⟶ G₁.obj (G₂.obj T)) :
    F.map κ ≫ e.hom.app _ ≫ F₂.map (adj₁.counit.app _) ≫ adj₂.counit.app T =
      e.hom.app M ≫ F₂.map ((adj₁.homEquiv _ _).symm κ) ≫ adj₂.counit.app T := by
  have h := e.hom.naturality κ
  simp only [Functor.comp_map] at h
  rw [reassoc_of% h, ← F₂.map_comp_assoc, Adjunction.homEquiv_counit]

omit [Finite Λ] in
/-- The transpose of the Künneth map of squares. -/
private lemma homEquiv_symm_kunnethMapOfSquares {W P X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    (h : W ⟶ P) (q₁ : W ⟶ X₁) (q₂ : W ⟶ X₂) (π₁ : P ⟶ Y₁) (π₂ : P ⟶ Y₂) (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (w₁ : h ≫ π₁ = q₁ ≫ f₁) (w₂ : h ≫ π₂ = q₂ ≫ f₂)
    (M₁ : DerivedCategory (Sheaf X₁.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (M₂ : DerivedCategory (Sheaf X₂.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).homEquiv _ _).symm
        (kunnethMapOfSquares (ModuleCat.{u + 1} Λ) h q₁ q₂ π₁ π₂ f₁ f₂ w₁ w₂ M₁ M₂) =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) h).app _).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) W).map
          (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) h q₁ π₁ f₁ w₁ M₁)).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) W).obj _).map
          (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) h q₂ π₂ f₂ w₂ M₂) := by
  rw [kunnethMapOfSquares, Equiv.symm_apply_apply]

omit [Finite Λ] in
/-- Two composites of three morphisms in each variable of a bifunctor agree as soon as they agree
in each variable. -/
private lemma bifunctor_comp₃_eq_of_eq {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    (T : 𝒞 ⥤ 𝒟 ⥤ ℰ) {Z : ℰ} {K₁ K₁' K₁'' J₁ I₁ A : 𝒞} {K₂ K₂' K₂'' J₂ I₂ B : 𝒟}
    (t : Z ⟶ (T.obj K₁).obj K₂) (c₁ : K₁ ⟶ K₁') (x₁ : K₁' ⟶ K₁'') (r₁ : K₁'' ⟶ A)
    (c₂ : K₂ ⟶ K₂') (x₂ : K₂' ⟶ K₂'') (r₂ : K₂'' ⟶ B)
    (d₁ : K₁ ⟶ J₁) (y₁ : J₁ ⟶ I₁) (z₁ : I₁ ⟶ A) (d₂ : K₂ ⟶ J₂) (y₂ : J₂ ⟶ I₂) (z₂ : I₂ ⟶ B)
    (h₁ : c₁ ≫ x₁ ≫ r₁ = d₁ ≫ y₁ ≫ z₁) (h₂ : c₂ ≫ x₂ ≫ r₂ = d₂ ≫ y₂ ≫ z₂) :
    t ≫ (T.map c₁).app K₂ ≫ (T.obj K₁').map c₂ ≫ (T.map x₁).app K₂' ≫ (T.obj K₁'').map x₂ ≫
        (T.map r₁).app K₂'' ≫ (T.obj A).map r₂ =
      t ≫ (T.map d₁).app K₂ ≫ (T.obj J₁).map d₂ ≫ (T.map y₁).app J₂ ≫ (T.obj I₁).map y₂ ≫
        (T.map z₁).app I₂ ≫ (T.obj A).map z₂ := by
  rw [bifunctor_map_app_comp_map, bifunctor_map_app_comp_map, bifunctor_map_app_comp_map,
    bifunctor_map_app_comp_map]
  simp only [h₁, h₂]

omit [Finite Λ] in
/-- An abstract form of the restriction of the Künneth map to the diagonals: two composites of
tensor comparisons and morphisms in each variable agree as soon as the comparisons are compatible
and the composites agree in each variable. -/
private lemma tensorComparison_comp_eq_of_eq {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟]
    [Category ℰ] (LΔ : 𝒞 ⥤ 𝒟) (La : ℰ ⥤ 𝒟) (TP : 𝒞 ⥤ 𝒞 ⥤ 𝒞) (TX : 𝒟 ⥤ 𝒟 ⥤ 𝒟)
    (TS : ℰ ⥤ ℰ ⥤ ℰ)
    (tΔ : ∀ K M : 𝒞, LΔ.obj ((TP.obj K).obj M) ⟶ (TX.obj (LΔ.obj K)).obj (LΔ.obj M))
    (ta : ∀ K M : ℰ, La.obj ((TS.obj K).obj M) ⟶ (TX.obj (La.obj K)).obj (La.obj M))
    (nΔl : ∀ {K K' : 𝒞} (f : K ⟶ K') (M : 𝒞),
      LΔ.map ((TP.map f).app M) ≫ tΔ K' M = tΔ K M ≫ (TX.map (LΔ.map f)).app _)
    (nΔr : ∀ (K : 𝒞) {M M' : 𝒞} (f : M ⟶ M'),
      LΔ.map ((TP.obj K).map f) ≫ tΔ K M' = tΔ K M ≫ (TX.obj _).map (LΔ.map f))
    (nal : ∀ {K K' : ℰ} (f : K ⟶ K') (M : ℰ),
      La.map ((TS.map f).app M) ≫ ta K' M = ta K M ≫ (TX.map (La.map f)).app _)
    (nar : ∀ (K : ℰ) {M M' : ℰ} (f : M ⟶ M'),
      La.map ((TS.obj K).map f) ≫ ta K M' = ta K M ≫ (TX.obj _).map (La.map f))
    {W : 𝒟} {Q P₁ P₂ P₁' P₂' : 𝒞} {Q' S₁ S₂ S₁' S₂' : ℰ} {A B C₁ C₂ : 𝒟}
    (e₁ : W ⟶ LΔ.obj Q) (tq : Q ⟶ (TP.obj P₁).obj P₂) (b₁ : P₁ ⟶ P₁') (b₂ : P₂ ⟶ P₂')
    (r₁ : LΔ.obj P₁' ⟶ A) (r₂ : LΔ.obj P₂' ⟶ B)
    (e₂ : W ⟶ La.obj Q') (ts : Q' ⟶ (TS.obj S₁).obj S₂) (b₁' : S₁ ⟶ S₁') (b₂' : S₂ ⟶ S₂')
    (r₁' : La.obj S₁' ⟶ A) (r₂' : La.obj S₂' ⟶ B)
    (tc : W ⟶ (TX.obj C₁).obj C₂) (g₁ : C₁ ⟶ LΔ.obj P₁) (g₂ : C₂ ⟶ LΔ.obj P₂)
    (k₁ : C₁ ⟶ La.obj S₁) (k₂ : C₂ ⟶ La.obj S₂)
    (hc₁ : e₁ ≫ LΔ.map tq ≫ tΔ P₁ P₂ = tc ≫ (TX.map g₁).app C₂ ≫ (TX.obj _).map g₂)
    (hc₂ : e₂ ≫ La.map ts ≫ ta S₁ S₂ = tc ≫ (TX.map k₁).app C₂ ≫ (TX.obj _).map k₂)
    (h₁ : g₁ ≫ LΔ.map b₁ ≫ r₁ = k₁ ≫ La.map b₁' ≫ r₁')
    (h₂ : g₂ ≫ LΔ.map b₂ ≫ r₂ = k₂ ≫ La.map b₂' ≫ r₂') :
    e₁ ≫ LΔ.map tq ≫ LΔ.map ((TP.map b₁).app P₂) ≫ LΔ.map ((TP.obj P₁').map b₂) ≫
        tΔ P₁' P₂' ≫ (TX.map r₁).app (LΔ.obj P₂') ≫ (TX.obj A).map r₂ =
      e₂ ≫ La.map ts ≫ La.map ((TS.map b₁').app S₂) ≫ La.map ((TS.obj S₁').map b₂') ≫
        ta S₁' S₂' ≫ (TX.map r₁').app (La.obj S₂') ≫ (TX.obj A).map r₂' := by
  rw [reassoc_of% (nΔr P₁' b₂), reassoc_of% (nΔl b₁ P₂), reassoc_of% hc₁,
    reassoc_of% (nar S₁' b₂'), reassoc_of% (nal b₁' S₂), reassoc_of% hc₂]
  exact bifunctor_comp₃_eq_of_eq TX tc _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂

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
/-- The Verdier-duality exchange of `a` is the component at `K` of the Verdier-duality exchange
isomorphism `AlgebraicGeometry.Etale.verdierDualRightDerivedLowerShriekIso` of `a` over `s`,
followed by `ω_{a ≫ 𝟙} = ω_a`. -/
lemma verdierDualExchangeMap_eq :
    have := isIso_projectionMap_of_finite Λ a
    verdierDualExchangeMap a K =
      (verdierDualRightDerivedLowerShriekIso Λ a (𝟙 _)
          (rightDerivedLowerShriekCompIso Λ a (𝟙 _))).hom.app (op K) ≫
        (R((a)_*[ModuleCat.{u + 1} Λ])).map (((RHom(X)[ModuleCat.{u + 1} Λ]).obj (op K)).map
          (eqToHom (dualizingComplex_eq_of_eq Λ (Category.comp_id a)))) := by
  intro _
  rw [verdierDualExchangeMap, Functor.map_comp, Functor.map_comp, ← Category.assoc]
  rfl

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
  rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ rfl ≪≫
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) a (pullback.diagonal (𝟙 _)) _
      diagonal_comp_prodMapStructure.symm).symm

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
private lemma diagonalRestrictApp_unfold (p : pullback a a ⟶ X)
    (hp : pullback.diagonal a ≫ p = 𝟙 X)
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    diagonalRestrictApp p hp M =
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal a) p (𝟙 X)
        hp.symm).inv.app M ≫ (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app M :=
  rfl

omit [IsProper a] [Finite Λ] in
private lemma diagonalRestrictApp_eq (p : pullback a a ⟶ X)
    (hp : pullback.diagonal a ≫ p = 𝟙 X)
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    diagonalRestrictApp p hp M =
      (leftDerivedUpperStarCompSectionIso (ModuleCat.{u + 1} Λ) (pullback.diagonal a) p
        hp).hom.app M :=
  rfl

omit [IsProper a] [Finite Λ] in
/-- The counit of the base change in a factor of the Künneth map, restricted to the diagonals:
`LΔ_X^*` of `L(a × a)^* Lπ^* Ra_* A ⟶ Lp^* A`, read at the diagonal, is the restriction to the
diagonal of `s` followed by the counit of `La^* ⊣ Ra_*`. -/
private lemma map_tensorBaseChangeCounitApp_comp_diagonalRestrictApp (p : pullback a a ⟶ X)
    (π : pullback (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))) ⟶ Spec (.of Ω))
    (hp : pullback.diagonal a ≫ p = 𝟙 X) (hπ : pullback.diagonal (𝟙 (Spec (.of Ω))) ≫ π = 𝟙 _)
    (w : prodMapStructure a ≫ π = p ≫ a)
    (A : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal a)
        (prodMapStructure a)).hom.app ((L((π)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((a)_*[ModuleCat.{u + 1} Λ])).obj A)) ≫
      (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).map
        (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMapStructure a) p π a w A) ≫
      diagonalRestrictApp p hp A =
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) a (pullback.diagonal (𝟙 (Spec (.of Ω))))
        _ diagonal_comp_prodMapStructure).hom.app _ ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        (diagonalRestrictApp (a := 𝟙 (Spec (.of Ω))) π hπ ((R((a)_*[ModuleCat.{u + 1} Λ])).obj A)) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app A := by
  have S := leftDerivedUpperStar_map_comp_compSectionIso (ModuleCat.{u + 1} Λ) a π p
    (prodMapStructure a) (pullback.diagonal (𝟙 _)) (pullback.diagonal a) w
    diagonal_comp_prodMapStructure hπ hp ((R((a)_*[ModuleCat.{u + 1} Λ])).obj A)
  have N : (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).map
        ((L((p)^*[ModuleCat.{u + 1} Λ])).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app A)) ≫
        diagonalRestrictApp p hp A =
      diagonalRestrictApp p hp ((L((a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((a)_*[ModuleCat.{u + 1} Λ])).obj A)) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app A :=
    diagonalRestrictApp_naturality p hp _
  simp only [Functor.map_comp, Category.assoc] at S
  rw [tensorBaseChangeCounitApp]
  simp only [Functor.map_comp, Category.assoc]
  rw [N, diagonalRestrictApp_eq, diagonalRestrictApp_eq, reassoc_of% S]
  simp only [Iso.hom_inv_id_app_assoc]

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

omit [Finite Λ] in
/-- The monoidality of the composition isomorphism `L(g₁ ≫ g₂)^* ≅ Lg₂^* ⋙ Lg₁^*`, written with
the derived tensor product. -/
@[reassoc]
private lemma leftDerivedUpperStarComp_hom_app_comp_tensorIso {T S R : Scheme.{u}} (g₁ : T ⟶ S)
    (g₂ : S ⟶ R) (g₁₂ : T ⟶ R) (hg : g₁₂ = g₁ ≫ g₂)
    (K M : DerivedCategory (Sheaf R.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g₁ g₂ g₁₂ hg).hom.app
        (((derivedTensor (ModuleCat.{u + 1} Λ) R).obj K).obj M) ≫
      (L((g₁)^*[ModuleCat.{u + 1} Λ])).map
        (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) g₂ K M).hom ≫
      (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) g₁ _ _).hom =
    (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) g₁₂ K M).hom ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) T).map
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g₁ g₂ g₁₂ hg).hom.app K)).app _ ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) T).obj _).map
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g₁ g₂ g₁₂ hg).hom.app M) := by
  have h := leftDerivedUpperStarTensorComparison_comp (ModuleCat.{u + 1} Λ) g₁ g₂ g₁₂ hg K M
  rw [MonoidalCategory.tensorHom_def] at h
  exact h.symm

omit [IsProper a] [Finite Λ] in
/-- The cup product of the direct image is the transpose of
`La^* (Ra_* A ⊗ Ra_* B) ≅ La^* Ra_* A ⊗ La^* Ra_* B ⟶ A ⊗ B`, the tensor comparison followed by
the counits. -/
private lemma rightDerivedLowerStarCupProduct_eq_homEquiv {X S : Scheme.{u}} {a : X ⟶ S}
    (A B : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a A B =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).homEquiv _ _
        ((leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) a _ _).hom ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
            ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app A)).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj A).map
            ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app B)) :=
  homEquiv_comp_comp_map _ _ _ _

omit [IsProper a] [Finite Λ] in
/-- The transpose of the cup product of the direct image. -/
private lemma map_rightDerivedLowerStarCupProduct_comp_counit {X S : Scheme.{u}} {a : X ⟶ S}
    (A B : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((a)^*[ModuleCat.{u + 1} Λ])).map
        (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a A B) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app (A ⊗ B) =
      (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) a _ _).hom ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app A)).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj A).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app B) := by
  refine ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).homEquiv_counit
    (g := rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a A B)).symm.trans ?_
  rw [rightDerivedLowerStarCupProduct_eq_homEquiv]
  exact Equiv.symm_apply_apply _ _

omit [IsProper a] [Finite Λ] in
/-- The cup product of the direct image is the `μ` of the lax monoidal structure
`CategoryTheory.Adjunction.rightAdjointLaxMonoidal` of the right adjoint of the monoidal functor
`La^*`. -/
lemma rightDerivedLowerStarCupProduct_eq_μ
    (A B : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    letI := leftDerivedUpperStarMonoidal (ModuleCat.{u + 1} Λ) a
    letI := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).rightAdjointLaxMonoidal
    rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a A B =
      Functor.LaxMonoidal.μ (R((a)_*[ModuleCat.{u + 1} Λ])) A B := by
  let := leftDerivedUpperStarMonoidal (ModuleCat.{u + 1} Λ) a
  let := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).rightAdjointLaxMonoidal
  rw [Adjunction.rightAdjointLaxMonoidal_μ, rightDerivedLowerStarCupProduct_eq_homEquiv,
    MonoidalCategory.tensorHom_def]
  rfl

omit [IsProper a] [Finite Λ] in
/-- Naturality of the cup product of the direct image in the second variable. -/
@[reassoc]
lemma rightDerivedLowerStarCupProduct_naturality_right
    (A : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {B B' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (g : B ⟶ B') :
    (R((a)_*[ModuleCat.{u + 1} Λ])).obj A ◁ (R((a)_*[ModuleCat.{u + 1} Λ])).map g ≫
        rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a A B' =
      rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a A B ≫
        (R((a)_*[ModuleCat.{u + 1} Λ])).map (A ◁ g) := by
  let := leftDerivedUpperStarMonoidal (ModuleCat.{u + 1} Λ) a
  let := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).rightAdjointLaxMonoidal
  rw [rightDerivedLowerStarCupProduct_eq_μ, rightDerivedLowerStarCupProduct_eq_μ]
  exact Functor.LaxMonoidal.μ_natural_right _ _ _

omit [IsProper a] [Finite Λ] in
/-- **The Künneth map on the diagonal**: the Künneth map
`Ra_* A ⊠ Ra_* B ⟶ R(a × a)_* (A ⊠ B)` followed by the direct image of the transpose of
`LΔ_X^* (A ⊠ B) ≅ A ⊗ B` is the transpose of `LΔ_s^* (Ra_* A ⊠ Ra_* B) ≅ Ra_* A ⊗ Ra_* B`
followed by the cup product of the direct image, read through
`R(a × a)_* RΔ_{X*} ≅ RΔ_{s*} Ra_*`. -/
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
        rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a A B) := by
  rw [← cancel_mono ((rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) a
    (pullback.diagonal (𝟙 _)) _ diagonal_comp_prodMapStructure.symm).hom.app (A ⊗ B))]
  simp only [diagonalLowerStarIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  apply ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
    (pullback.diagonal a ≫ prodMapStructure a)).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    map_rightDerivedLowerStarCompIsoOfComp_hom_app_comp_counit]
  rw [map_comp_map_map_comp_compIso_hom_comp_counit, map_compIso_hom_comp_counit]
  simp only [homEquiv_symm_kunnethMapOfSquares]
  unfold externalProduct
  simp only [Equiv.symm_apply_apply, Functor.map_comp, Category.assoc]
  rw [map_rightDerivedLowerStarCupProduct_comp_counit]
  unfold diagonalUpperStarExternalProductIso
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  simp only [← diagonalRestrictApp_unfold (pullback.fst a a) (by simp) A,
    ← diagonalRestrictApp_unfold (pullback.snd a a) (by simp) B,
    ← diagonalRestrictApp_unfold (a := 𝟙 (Spec (.of Ω))) (pullback.fst _ _) (by simp)
      ((R((a)_*[ModuleCat.{u + 1} Λ])).obj A),
    ← diagonalRestrictApp_unfold (a := 𝟙 (Spec (.of Ω))) (pullback.snd _ _) (by simp)
      ((R((a)_*[ModuleCat.{u + 1} Λ])).obj B)]
  simp only [← leftDerivedUpperStarTensorIso_hom, Functor.map_comp, Category.assoc]
  exact tensorComparison_comp_eq_of_eq _ _ _ _ _
    (fun K M ↦ (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) _ K M).hom)
    (fun K M ↦ (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) _ K M).hom)
    (fun f M ↦ leftDerivedUpperStarTensorIso_hom_naturality_left _ f M)
    (fun K _ _ f ↦ leftDerivedUpperStarTensorIso_hom_naturality_right _ K f)
    (fun f M ↦ leftDerivedUpperStarTensorIso_hom_naturality_left _ f M)
    (fun K _ _ f ↦ leftDerivedUpperStarTensorIso_hom_naturality_right _ K f)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (leftDerivedUpperStarComp_hom_app_comp_tensorIso _ _ _ _ _ _)
    (leftDerivedUpperStarComp_hom_app_comp_tensorIso _ _ _ _ _ _)
    (map_tensorBaseChangeCounitApp_comp_diagonalRestrictApp _ _ _ _ _ _)
    (map_tensorBaseChangeCounitApp_comp_diagonalRestrictApp _ _ _ _ _ _)


/-! ### The Künneth map of a product map on the diagonal -/

section ProductMap

variable {Y T : Scheme.{u}} {b : Y ⟶ Spec (.of Ω)} {bT : T ⟶ Spec (.of Ω)} {f : T ⟶ Y}
  {q : pullback bT bT ⟶ pullback b b}

omit [Finite Λ] in
/-- The counit of the base change in a factor of the Künneth map of a product map `q = f × f`,
restricted to the diagonals: `LΔ_T^*` of `Lq^* Lπ^* Rf_* A ⟶ Lp^* A`, read at the diagonal, is the
restriction to the diagonal of `Y` followed by the counit of `Lf^* ⊣ Rf_*`. -/
private lemma map_tensorBaseChangeCounitApp_comp_diagonalRestrictApp_of_comp
    (hq : pullback.diagonal bT ≫ q = f ≫ pullback.diagonal b)
    (p : pullback bT bT ⟶ T) (π : pullback b b ⟶ Y)
    (hp : pullback.diagonal bT ≫ p = 𝟙 T) (hπ : pullback.diagonal b ≫ π = 𝟙 Y)
    (w : q ≫ π = p ≫ f)
    (A : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal bT) q).hom.app
        ((L((π)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A)) ≫
      (L((pullback.diagonal bT)^*[ModuleCat.{u + 1} Λ])).map
        (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) q p π f w A) ≫
      diagonalRestrictApp p hp A =
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f (pullback.diagonal b)
        (pullback.diagonal bT ≫ q) hq).hom.app _ ≫
      (L((f)^*[ModuleCat.{u + 1} Λ])).map
        (diagonalRestrictApp (a := b) π hπ ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A)) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).counit.app A := by
  have S := leftDerivedUpperStar_map_comp_compSectionIso (ModuleCat.{u + 1} Λ) f π p
    q (pullback.diagonal b) (pullback.diagonal bT) w hq hπ hp
    ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A)
  have N : (L((pullback.diagonal bT)^*[ModuleCat.{u + 1} Λ])).map
        ((L((p)^*[ModuleCat.{u + 1} Λ])).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).counit.app A)) ≫
        diagonalRestrictApp p hp A =
      diagonalRestrictApp p hp ((L((f)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A)) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).counit.app A :=
    diagonalRestrictApp_naturality p hp _
  simp only [Functor.map_comp, Category.assoc] at S
  rw [tensorBaseChangeCounitApp]
  simp only [Functor.map_comp, Category.assoc]
  rw [N, diagonalRestrictApp_eq, diagonalRestrictApp_eq, reassoc_of% S]
  simp only [Iso.hom_inv_id_app_assoc]

variable (Λ) in
/-- The comparison `Rq_* RΔ_{T*} ≅ RΔ_{Y*} Rf_*` of direct images through
`Δ_T ≫ q = f ≫ Δ_X`. -/
noncomputable def diagonalLowerStarIsoOfComp
    (hq : pullback.diagonal bT ≫ q = f ≫ pullback.diagonal b) :
    R((pullback.diagonal bT)_*[ModuleCat.{u + 1} Λ]) ⋙ R((q)_*[ModuleCat.{u + 1} Λ]) ≅
      R((f)_*[ModuleCat.{u + 1} Λ]) ⋙ R((pullback.diagonal b)_*[ModuleCat.{u + 1} Λ]) :=
  rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ rfl ≪≫
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f (pullback.diagonal b)
      (pullback.diagonal bT ≫ q) hq.symm).symm

omit [Finite Λ] in
/-- The transpose of the Künneth map of a product map, with the derived tensor product on
`pullback bT bT`. -/
private lemma homEquiv_symm_kunnethMapOfSquares_of_comp
    (hq₁ : q ≫ pullback.fst b b = pullback.fst bT bT ≫ f)
    (hq₂ : q ≫ pullback.snd b b = pullback.snd bT bT ≫ f)
    (A B : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q).homEquiv
        (((derivedTensor (ModuleCat.{u + 1} Λ) (pullback b b)).obj
            ((L((pullback.fst b b)^*[ModuleCat.{u + 1} Λ])).obj
              ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A))).obj
          ((L((pullback.snd b b)^*[ModuleCat.{u + 1} Λ])).obj
            ((R((f)_*[ModuleCat.{u + 1} Λ])).obj B)))
        (((derivedTensor (ModuleCat.{u + 1} Λ) (pullback bT bT)).obj
            ((L((pullback.fst bT bT)^*[ModuleCat.{u + 1} Λ])).obj A)).obj
          ((L((pullback.snd bT bT)^*[ModuleCat.{u + 1} Λ])).obj B))).symm
        (kunnethMapOfSquares (ModuleCat.{u + 1} Λ) q (pullback.fst bT bT) (pullback.snd bT bT)
          (pullback.fst b b) (pullback.snd b b) f f hq₁ hq₂ A B) =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) q).app _).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback bT bT)).map
          (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) q (pullback.fst bT bT)
            (pullback.fst b b) f hq₁ A)).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback bT bT)).obj _).map
          (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) q (pullback.snd bT bT)
            (pullback.snd b b) f hq₂ B) :=
  homEquiv_symm_kunnethMapOfSquares _ _ _ _ _ _ _ _ _ _ _

omit [Finite Λ] in
/-- **The Künneth map of a product map on the diagonal**: for `q : T ×_s T ⟶ Y ×_s Y` over `f`
in both factors, with `Δ_T ≫ q = f ≫ Δ_X`, the Künneth map `Rf_* A ⊠ Rf_* B ⟶ Rq_* (A ⊠ B)`
followed by the direct image of the transpose of `LΔ_T^* (A ⊠ B) ≅ A ⊗ B` is the transpose of
`LΔ_X^* (Rf_* A ⊠ Rf_* B) ≅ Rf_* A ⊗ Rf_* B` followed by the cup product of the direct image,
read through `Rq_* RΔ_{T*} ≅ RΔ_{Y*} Rf_*`. -/
theorem kunnethMapOfSquares_comp_map_homEquiv_diagonal_of_comp
    (hq₁ : q ≫ pullback.fst b b = pullback.fst bT bT ≫ f)
    (hq₂ : q ≫ pullback.snd b b = pullback.snd bT bT ≫ f)
    (hq : pullback.diagonal bT ≫ q = f ≫ pullback.diagonal b)
    (A B : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    kunnethMapOfSquares (ModuleCat.{u + 1} Λ) q (pullback.fst bT bT) (pullback.snd bT bT)
        (pullback.fst b b) (pullback.snd b b) f f hq₁ hq₂ A B ≫
      (R((q)_*[ModuleCat.{u + 1} Λ])).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (pullback.diagonal bT)).homEquiv
          (externalProduct (ModuleCat.{u + 1} Λ) bT bT A B) (A ⊗ B)
          (diagonalUpperStarExternalProductIso bT A B).hom) ≫
      (diagonalLowerStarIsoOfComp Λ hq).hom.app (A ⊗ B) =
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (pullback.diagonal b)).homEquiv
        (externalProduct (ModuleCat.{u + 1} Λ) b b
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A) ((R((f)_*[ModuleCat.{u + 1} Λ])).obj B))
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj (A ⊗ B))
      ((diagonalUpperStarExternalProductIso b _ _).hom ≫
        rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f A B) := by
  rw [← cancel_mono ((rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f
    (pullback.diagonal b) _ hq.symm).hom.app (A ⊗ B))]
  simp only [diagonalLowerStarIsoOfComp, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  apply ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
    (pullback.diagonal bT ≫ q)).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    map_rightDerivedLowerStarCompIsoOfComp_hom_app_comp_counit]
  rw [map_comp_map_map_comp_compIso_hom_comp_counit, map_compIso_hom_comp_counit]
  simp only [homEquiv_symm_kunnethMapOfSquares_of_comp]
  unfold externalProduct
  simp only [Equiv.symm_apply_apply, Functor.map_comp, Category.assoc]
  rw [map_rightDerivedLowerStarCupProduct_comp_counit]
  unfold diagonalUpperStarExternalProductIso
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  simp only [← diagonalRestrictApp_unfold (pullback.fst bT bT) (by simp) A,
    ← diagonalRestrictApp_unfold (pullback.snd bT bT) (by simp) B,
    ← diagonalRestrictApp_unfold (a := b) (pullback.fst _ _) (by simp)
      ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A),
    ← diagonalRestrictApp_unfold (a := b) (pullback.snd _ _) (by simp)
      ((R((f)_*[ModuleCat.{u + 1} Λ])).obj B)]
  simp only [← leftDerivedUpperStarTensorIso_hom, Functor.map_comp, Category.assoc]
  -- the middle scheme is given as `pullback bT bT`: unified from `pullback.diagonal bT` it would
  -- be `pullback.diagonalObj bT`, and the kernel then times out on the final step
  have hc₁ := leftDerivedUpperStarComp_hom_app_comp_tensorIso (Λ := Λ) (S := pullback bT bT)
    (pullback.diagonal bT) q (pullback.diagonal bT ≫ q) rfl
    ((L((pullback.fst b b)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A))
    ((L((pullback.snd b b)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj B))
  exact tensorComparison_comp_eq_of_eq _ _ _ _ _
    (fun K M ↦ (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) _ K M).hom)
    (fun K M ↦ (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) _ K M).hom)
    (fun f M ↦ leftDerivedUpperStarTensorIso_hom_naturality_left _ f M)
    (fun K _ _ f ↦ leftDerivedUpperStarTensorIso_hom_naturality_right _ K f)
    (fun f M ↦ leftDerivedUpperStarTensorIso_hom_naturality_left _ f M)
    (fun K _ _ f ↦ leftDerivedUpperStarTensorIso_hom_naturality_right _ K f)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hc₁ (leftDerivedUpperStarComp_hom_app_comp_tensorIso _ _ _ _ _ _)
    (map_tensorBaseChangeCounitApp_comp_diagonalRestrictApp_of_comp hq _ _ _ _ _ _)
    (map_tensorBaseChangeCounitApp_comp_diagonalRestrictApp_of_comp hq _ _ _ _ _ _)

end ProductMap

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
