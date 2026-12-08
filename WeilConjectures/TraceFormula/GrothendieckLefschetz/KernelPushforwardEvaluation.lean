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

The proof restricts the Künneth map `Π_f` of `q` to the diagonals, where it is the cup product of
the direct image along `f`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.prodMapKunnethMap_comp_map_homEquiv_diagonal`),
the analogue for `f × f` of
`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethMapOfSquares_comp_map_homEquiv_diagonal`,
and uses that `χ_f` is the tensor–Hom transpose of the cup product followed by the evaluation and
the trace of `f`.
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
/-- Postcomposing the transpose of a composite with the images of two morphisms. -/
private lemma homEquiv_comp_comp_map_comp_map {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) {A : 𝒞} {B C D E : 𝒟} (x : F.obj A ⟶ B) (y : B ⟶ C)
    (z : C ⟶ D) (t : D ⟶ E) :
    adj.homEquiv _ _ (x ≫ y) ≫ G.map z ≫ G.map t = adj.homEquiv _ _ (x ≫ y ≫ z ≫ t) := by
  rw [← G.map_comp, homEquiv_comp_comp_map]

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


section Cup

variable {X Y : Scheme.{u}} {a : X ⟶ Y}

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

omit [Finite Λ] in
/-- The cup product of the direct image is the transpose of
`La^* (Ra_* A ⊗ Ra_* B) ≅ La^* Ra_* A ⊗ La^* Ra_* B ⟶ A ⊗ B`, the tensor comparison followed by
the counits. -/
private lemma rightDerivedLowerStarCupProduct_eq_homEquiv
    (A B : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a A B =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).homEquiv _ _
        ((leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) a _ _).hom ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
            ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app A)).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj A).map
            ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app B)) :=
  homEquiv_comp_comp_map _ _ _ _

omit [Finite Λ] in
/-- The transpose of the cup product of the direct image. -/
private lemma map_rightDerivedLowerStarCupProduct_comp_counit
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

end Cup

namespace CohomologicalCorrespondence

section Restrict

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)}

/-- The restriction `LΔ^* Lp^* M ⟶ L(𝟙)^* M ⟶ M` to the diagonal of a pullback along a
projection `p` with `Δ ≫ p = 𝟙`. -/
private noncomputable def diagonalRestrictApp (p : pullback a a ⟶ X)
    (hp : pullback.diagonal a ≫ p = 𝟙 X)
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).obj
        ((L((p)^*[ModuleCat.{u + 1} Λ])).obj M) ⟶ M :=
  (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal a) p (𝟙 X)
    hp.symm).inv.app M ≫ (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app M

omit [Finite Λ] in
@[reassoc]
private lemma diagonalRestrictApp_naturality (p : pullback a a ⟶ X)
    (hp : pullback.diagonal a ≫ p = 𝟙 X)
    {M M' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (f : M ⟶ M') :
    (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).map
        ((L((p)^*[ModuleCat.{u + 1} Λ])).map f) ≫ diagonalRestrictApp p hp M' =
      diagonalRestrictApp p hp M ≫ f := by
  rw [diagonalRestrictApp, diagonalRestrictApp, ← Functor.comp_map, NatTrans.naturality_assoc,
    NatTrans.naturality, Functor.id_map, Category.assoc]

omit [Finite Λ] in
private lemma diagonalRestrictApp_unfold (p : pullback a a ⟶ X)
    (hp : pullback.diagonal a ≫ p = 𝟙 X)
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    diagonalRestrictApp p hp M =
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal a) p (𝟙 X)
        hp.symm).inv.app M ≫ (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app M :=
  rfl

omit [Finite Λ] in
private lemma diagonalRestrictApp_eq (p : pullback a a ⟶ X)
    (hp : pullback.diagonal a ≫ p = 𝟙 X)
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    diagonalRestrictApp p hp M =
      (leftDerivedUpperStarCompSectionIso (ModuleCat.{u + 1} Λ) (pullback.diagonal a) p
        hp).hom.app M :=
  rfl


end Restrict

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} {f : T ⟶ X}

omit [Finite Λ] in
/-- The diagonals are compatible with the product map, with the diagonals of target
`pullback.diagonalObj`. -/
lemma diagonal_comp_prodMap' (hf : f ≫ a = aT) :
    pullback.diagonal aT ≫ prodMap a aT hf = f ≫ pullback.diagonal a := by
  ext <;> simp

omit [Finite Λ] in
/-- The counit of the base change in a factor of the Künneth map of `q = f × f`, restricted to the
diagonals: `LΔ_T^*` of `Lq^* Lπ^* Rf_* A ⟶ Lp^* A`, read at the diagonal, is the restriction to the
diagonal of `X` followed by the counit of `Lf^* ⊣ Rf_*`. -/
private lemma map_tensorBaseChangeCounitApp_comp_diagonalRestrictApp_prodMap (hf : f ≫ a = aT)
    (p : pullback aT aT ⟶ T) (π : pullback a a ⟶ X)
    (hp : pullback.diagonal aT ≫ p = 𝟙 T) (hπ : pullback.diagonal a ≫ π = 𝟙 X)
    (w : prodMap a aT hf ≫ π = p ≫ f)
    (A : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal aT)
        (prodMap a aT hf)).hom.app ((L((π)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A)) ≫
      (L((pullback.diagonal aT)^*[ModuleCat.{u + 1} Λ])).map
        (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) p π f w A) ≫
      diagonalRestrictApp p hp A =
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f (pullback.diagonal a)
        (pullback.diagonal aT ≫ prodMap a aT hf) (diagonal_comp_prodMap' hf)).hom.app _ ≫
      (L((f)^*[ModuleCat.{u + 1} Λ])).map
        (diagonalRestrictApp (a := a) π hπ ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A)) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).counit.app A := by
  have S := leftDerivedUpperStar_map_comp_compSectionIso (ModuleCat.{u + 1} Λ) f π p
    (prodMap a aT hf) (pullback.diagonal a) (pullback.diagonal aT) w
    (diagonal_comp_prodMap' hf) hπ hp ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A)
  have N : (L((pullback.diagonal aT)^*[ModuleCat.{u + 1} Λ])).map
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
/-- The comparison `Rq_* RΔ_{T*} ≅ RΔ_{X*} Rf_*` of direct images through
`Δ_T ≫ (f × f) = f ≫ Δ_X`, for `q = f × f`. -/
noncomputable def diagonalPushforwardIso (hf : f ≫ a = aT) :
    R((pullback.diagonal aT)_*[ModuleCat.{u + 1} Λ]) ⋙
        R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ]) ≅
      R((f)_*[ModuleCat.{u + 1} Λ]) ⋙ R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ]) :=
  rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ rfl ≪≫
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f (pullback.diagonal a)
      (pullback.diagonal aT ≫ prodMap a aT hf) (diagonal_comp_prodMap' hf).symm).symm

omit [Finite Λ] in
/-- The transpose of the Künneth map of `f × f`. -/
private lemma homEquiv_symm_prodMapKunnethMap (hf : f ≫ a = aT)
    (A B : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMap a aT hf)).homEquiv
        (externalProduct (ModuleCat.{u + 1} Λ) a a
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A) ((R((f)_*[ModuleCat.{u + 1} Λ])).obj B))
        (externalProduct (ModuleCat.{u + 1} Λ) aT aT A B)).symm (prodMapKunnethMap hf A B) =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) (prodMap a aT hf)).app _).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback aT aT)).map
          (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.fst aT aT)
            (pullback.fst a a) f (by simp) A)).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback aT aT)).obj _).map
          (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd aT aT)
            (pullback.snd a a) f (by simp) B) :=
  homEquiv_symm_kunnethMapOfSquares _ _ _ _ _ _ _ _ _ _ _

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
      (diagonalPushforwardIso Λ hf).hom.app (A ⊗ B) =
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (pullback.diagonal a)).homEquiv
        (externalProduct (ModuleCat.{u + 1} Λ) a a
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A) ((R((f)_*[ModuleCat.{u + 1} Λ])).obj B))
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj (A ⊗ B))
      ((diagonalUpperStarExternalProductIso a _ _).hom ≫
        rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f A B) := by
  rw [← cancel_mono ((rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f
    (pullback.diagonal a) _ (diagonal_comp_prodMap' hf).symm).hom.app (A ⊗ B))]
  simp only [diagonalPushforwardIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  apply ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
    (pullback.diagonal aT ≫ prodMap a aT hf)).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    map_rightDerivedLowerStarCompIsoOfComp_hom_app_comp_counit]
  rw [map_comp_map_map_comp_compIso_hom_comp_counit, map_compIso_hom_comp_counit]
  simp only [homEquiv_symm_prodMapKunnethMap]
  unfold externalProduct
  simp only [Equiv.symm_apply_apply, Functor.map_comp, Category.assoc]
  rw [map_rightDerivedLowerStarCupProduct_comp_counit]
  unfold diagonalUpperStarExternalProductIso
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  simp only [← diagonalRestrictApp_unfold (pullback.fst aT aT) (by simp) A,
    ← diagonalRestrictApp_unfold (pullback.snd aT aT) (by simp) B,
    ← diagonalRestrictApp_unfold (a := a) (pullback.fst _ _) (by simp)
      ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A),
    ← diagonalRestrictApp_unfold (a := a) (pullback.snd _ _) (by simp)
      ((R((f)_*[ModuleCat.{u + 1} Λ])).obj B)]
  simp only [← leftDerivedUpperStarTensorIso_hom, Functor.map_comp, Category.assoc]
  have hc₁ := leftDerivedUpperStarComp_hom_app_comp_tensorIso (Λ := Λ) (S := pullback aT aT)
    (pullback.diagonal aT) (prodMap a aT hf) (pullback.diagonal aT ≫ prodMap a aT hf) rfl
    ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj A))
    ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj B))
  exact tensorComparison_comp_eq_of_eq _ _ _ _ _
    (fun K M ↦ (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) _ K M).hom)
    (fun K M ↦ (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) _ K M).hom)
    (fun f M ↦ leftDerivedUpperStarTensorIso_hom_naturality_left _ f M)
    (fun K _ _ f ↦ leftDerivedUpperStarTensorIso_hom_naturality_right _ K f)
    (fun f M ↦ leftDerivedUpperStarTensorIso_hom_naturality_left _ f M)
    (fun K _ _ f ↦ leftDerivedUpperStarTensorIso_hom_naturality_right _ K f)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hc₁ (leftDerivedUpperStarComp_hom_app_comp_tensorIso _ _ _ _ _ _)
    (map_tensorBaseChangeCounitApp_comp_diagonalRestrictApp_prodMap _ _ _ _ _ _ _)
    (map_tensorBaseChangeCounitApp_comp_diagonalRestrictApp_prodMap _ _ _ _ _ _ _)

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

section Main

variable [HasInvertibleExponent Λ (Spec (.of Ω))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT] [QuasiCompact aT] [IsProper f]
  (hf : f ≫ a = aT) (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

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

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The trace of `f` on the diagonals is the comparison `Rq_* RΔ_{T*} ≅ RΔ_{X*} Rf_*` followed by
`RΔ_{X*} τ_f`. -/
lemma diagonalPushforwardTrace_eq :
    diagonalPushforwardTrace hf =
      (diagonalPushforwardIso Λ hf).hom.app _ ≫
        (R((productDiagonal a)_*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf) := by
  simp only [diagonalPushforwardTrace, dualizingComplexTraceSquare, diagonalPushforwardIso,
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
  have hD := (diagonalPushforwardIso Λ hf).hom.naturality (verdierDualEvaluation Λ aT M)
  simp only [Functor.comp_map] at hD
  rw [diagonalPushforwardTrace_eq, evaluationKernel, Adjunction.homEquiv_naturality_right,
    Functor.map_comp, Category.assoc, reassoc_of% hD,
    reassoc_of% (prodMapKunnethMap_comp_map_homEquiv_diagonal hf M
      ((verdierDual Λ aT).obj (op M))),
]
  exact homEquiv_comp_comp_map_comp_map _ _ _ _ _

/-- **The kernel pushforward exchanges the evaluation kernels**:
`e_{Rf_* M} ∘ ρ_f = RΔ_* τ_f ∘ Rq_* e_M`, read through `Rq_* RΔ_{T*} ≅ RΔ_{X*} Rf_*`. -/
theorem kernelPushforward_comp_evaluationKernel :
    kernelPushforward hf M ≫ evaluationKernelProd a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
      (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map (evaluationKernelProd aT M) ≫
        diagonalPushforwardTrace hf := by
  rw [evaluationKernelProd, evaluationKernelProd, kernelPushforward, Category.assoc,
    IsIso.inv_comp_eq, map_verdierDualPushforwardMap_comp_evaluationKernel,
    prodMapKunnethMap_comp_map_evaluationKernel]

end Main

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
