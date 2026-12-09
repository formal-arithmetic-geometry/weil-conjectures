/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Pairings through monoidal functors and adjunctions

Coherence lemmas for *pairings* `b ≫ α⁻¹ ≫ (β ▷ _) ≫ α ≫ (a ◁ μ_P) ≫ (a ◁ P(ev))`, which move the
first factor of `P K ⊗ (a ⊗ P E)` past `a` and pair `P K` with `P E` through a lax monoidal
functor `P`:

* `CategoryTheory.Functor.pairing_whiskerLeft_map_eq`: a pairing precomposed with `a ◁ P χ`;
* `CategoryTheory.Functor.map_μ_comp_map_cup_comp_baseChange`: a cup product `R N ⊗ R N' ⟶
  R (N ⊗ N')` of a right adjoint and two base change morphisms;
* `CategoryTheory.Adjunction.pairing_comp_kunneth`: a pairing in the source of a monoidal left
  adjoint `Q`, followed by a Künneth morphism, is the transpose of the pairing in the target;
* `CategoryTheory.Functor.map_pairing_comp_eq_transport`: the assembly of these statements
  along an isomorphism `H ≅ H'` and a square `H ⋙ P ⟶ G ⋙ F`.

They are the categorical part of the comparison of the test maps of a kernel and of its
pushforward along a proper morphism
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTest_map_comp_kernelPushforward`).

## Implementation details

The statements take the composites they compare (braidings, base change morphisms, Künneth
morphisms) as variables with equations, so that they can be instantiated with morphisms of
derived categories of étale sheaves which are only definitionally equal to the abstract
composites, without asking the kernel to unfold them.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

variable {𝒜 ℬ 𝒞 𝒞' : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒞']
  [MonoidalCategory 𝒜] [MonoidalCategory ℬ] [MonoidalCategory 𝒞] [MonoidalCategory 𝒞']

/-- A pairing through a lax monoidal functor `P`, precomposed with `a ◁ P χ`, is the pairing
with `φ` followed by `a ◁ P τ`, when `K ◁ χ ≫ ev = φ ≫ τ`. -/
lemma Functor.pairing_whiskerLeft_map_eq [BraidedCategory 𝒞] (P : 𝒜 ⥤ 𝒞) [P.LaxMonoidal]
    {Z : 𝒞} (a : 𝒞) {K E E' ω ω' : 𝒜} (χ : E ⟶ E') (ev : K ⊗ E' ⟶ ω') (φ : K ⊗ E ⟶ ω)
    (τ : ω ⟶ ω') (h : K ◁ χ ≫ ev = φ ≫ τ) (b : Z ⟶ P.obj K ⊗ (a ⊗ P.obj E))
    (y : a ⊗ P.obj E ⟶ a ⊗ P.obj E') (hy : y = a ◁ P.map χ) :
    b ≫ P.obj K ◁ y ≫ (α_ _ _ _).inv ≫ (β_ (P.obj K) a).hom ▷ P.obj E' ≫
        (α_ _ _ _).hom ≫ a ◁ μ P K E' ≫ a ◁ P.map ev =
      (b ≫ (α_ _ _ _).inv ≫ (β_ (P.obj K) a).hom ▷ P.obj E ≫ (α_ _ _ _).hom ≫
        a ◁ μ P K E ≫ a ◁ P.map φ) ≫ a ◁ P.map τ := by
  subst hy
  simp only [Category.assoc]
  congr 1
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, Category.assoc, ← P.map_comp, h, P.map_comp]

/-- A cup product `R N ⊗ R N' ⟶ R (N ⊗ N')` compatible with the counit of `Lf ⊣ R`, read through
`Q ∘ P₂` and `P₂' ∘ Lf` by isomorphisms `c₁`, `c₂` compatible with the comonoidal structures,
is compatible with the base change morphisms `Q P₂ R ⟶ P₂' Lf R ⟶ P₂'`. -/
lemma Functor.map_μ_comp_map_cup_comp_baseChange (P₂ : 𝒜 ⥤ 𝒞) [P₂.Monoidal] (Q : 𝒞 ⥤ 𝒞')
    [Q.Monoidal] (Lc : 𝒜 ⥤ 𝒞') [Lc.Monoidal] (Lf : 𝒜 ⥤ ℬ) [Lf.Monoidal] (P₂' : ℬ ⥤ 𝒞')
    [P₂'.Monoidal] {R : ℬ ⥤ 𝒜} (adj : Lf ⊣ R) (c₁ : Lc ≅ P₂ ⋙ Q) (c₂ : Lc ≅ Lf ⋙ P₂')
    (hc₁ : ∀ X Y : 𝒜, δ Lc X Y ≫ (c₁.hom.app X ⊗ₘ c₁.hom.app Y) =
      c₁.hom.app (X ⊗ Y) ≫ Q.map (δ P₂ X Y) ≫ δ Q _ _)
    (hc₂ : ∀ X Y : 𝒜, δ Lc X Y ≫ (c₂.hom.app X ⊗ₘ c₂.hom.app Y) =
      c₂.hom.app (X ⊗ Y) ≫ P₂'.map (δ Lf X Y) ≫ δ P₂' _ _)
    {N N' : ℬ} (cup : R.obj N ⊗ R.obj N' ⟶ R.obj (N ⊗ N'))
    (hcup : Lf.map cup ≫ adj.counit.app (N ⊗ N') =
      δ Lf _ _ ≫ adj.counit.app N ▷ Lf.obj (R.obj N') ≫ N ◁ adj.counit.app N') :
    Q.map (μ P₂ (R.obj N) (R.obj N') ≫ P₂.map cup) ≫ c₁.inv.app (R.obj (N ⊗ N')) ≫
        c₂.hom.app (R.obj (N ⊗ N')) ≫ P₂'.map (adj.counit.app (N ⊗ N')) =
      δ Q _ _ ≫ ((c₁.inv.app (R.obj N) ≫ c₂.hom.app (R.obj N) ≫ P₂'.map (adj.counit.app N)) ⊗ₘ
        (c₁.inv.app (R.obj N') ≫ c₂.hom.app (R.obj N') ≫ P₂'.map (adj.counit.app N'))) ≫
        μ P₂' N N' := by
  have h₁ : Q.map (μ P₂ (R.obj N) (R.obj N')) ≫ c₁.inv.app _ =
      δ Q _ _ ≫ (c₁.inv.app _ ⊗ₘ c₁.inv.app _) ≫ μ Lc _ _ := by
    rw [← cancel_epi (c₁.hom.app (R.obj N ⊗ R.obj N') ≫ Q.map (δ P₂ _ _)), Category.assoc,
      ← Q.map_comp_assoc, Functor.Monoidal.δ_μ, Q.map_id, Category.id_comp, Iso.hom_inv_id_app,
      Category.assoc, reassoc_of% (hc₁ _ _).symm]
    simp
  have h₂ : μ Lc (R.obj N) (R.obj N') ≫ c₂.hom.app _ =
      (c₂.hom.app _ ⊗ₘ c₂.hom.app _) ≫ μ P₂' _ _ ≫ P₂'.map (μ Lf _ _) := by
    rw [← cancel_epi (δ Lc _ _), Functor.Monoidal.δ_μ_assoc, reassoc_of% (hc₂ _ _)]
    simp [← P₂'.map_comp]
  have n₁ := c₁.inv.naturality cup
  have n₂ := c₂.hom.naturality cup
  simp only [Functor.comp_map] at n₁ n₂
  rw [Q.map_comp, Category.assoc, reassoc_of% n₁, reassoc_of% n₂, ← P₂'.map_comp, hcup,
    reassoc_of% h₁, reassoc_of% h₂]
  simp only [← P₂'.map_comp, Functor.Monoidal.μ_δ_assoc]
  rw [show adj.counit.app N ▷ Lf.obj (R.obj N') ≫ N ◁ adj.counit.app N' =
    adj.counit.app N ⊗ₘ adj.counit.app N' from (MonoidalCategory.tensorHom_def _ _).symm,
    ← μ_natural]
  simp only [tensorHom_comp_tensorHom_assoc]
  rfl

section Braided

variable [BraidedCategory 𝒞] [BraidedCategory 𝒞']

/-- An oplax monoidal functor compatible with the braidings carries the braid
`(a ⊗ e) ⊗ k ⟶ a ⊗ (k ⊗ e)` to the braid of the images. -/
lemma Functor.map_pairingBraid_comp_δ (Q : 𝒞 ⥤ 𝒞') [Q.OplaxMonoidal]
    (hβ : ∀ X Y : 𝒞, Q.map (β_ X Y).hom ≫ δ Q Y X = δ Q X Y ≫ (β_ _ _).hom) (a e k : 𝒞) :
    Q.map ((β_ (a ⊗ e) k).hom ≫ (α_ k a e).inv ≫ (β_ k a).hom ▷ e ≫ (α_ a k e).hom) ≫
        δ Q a (k ⊗ e) ≫ Q.obj a ◁ δ Q k e =
      δ Q (a ⊗ e) k ≫ δ Q a e ▷ Q.obj k ≫ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫
        (β_ _ _).hom ▷ _ ≫ (α_ _ _ _).hom := by
  simp only [Q.map_comp, Category.assoc]
  rw [← OplaxMonoidal.associativity, ← δ_natural_left_assoc, ← comp_whiskerRight_assoc, hβ,
    comp_whiskerRight_assoc, ← OplaxMonoidal.associativity_inv_assoc, reassoc_of% (hβ _ _),
    ← BraidedCategory.braiding_naturality_left_assoc]

omit [BraidedCategory 𝒞] in
/-- The braid `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Z ⊗ Y)` is natural. -/
lemma pairingBraid_naturality {X Y Z X' Y' Z' : 𝒞'} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (β_ (X' ⊗ Y') Z').hom ≫ (α_ Z' X' Y').inv ≫ (β_ Z' X').hom ▷ Y' ≫
        (α_ X' Z' Y').hom =
      (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv ≫ (β_ Z X).hom ▷ Y ≫ (α_ X Z Y).hom ≫
        (f ⊗ₘ (h ⊗ₘ g)) := by
  rw [BraidedCategory.braiding_naturality_assoc, associator_inv_naturality_assoc,
    reassoc_of% (show ((h ⊗ₘ f) ⊗ₘ g) ≫ (β_ Z' X').hom ▷ Y' =
        (β_ Z X).hom ▷ Y ≫ ((f ⊗ₘ h) ⊗ₘ g) by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        BraidedCategory.braiding_naturality, Category.id_comp, Category.comp_id]),
    associator_naturality]

/-- Let `Q ⊣ G` with `Q` monoidal and compatible with the braidings, and let `Pk`, `Pkω` and `pm`
be the transposes of Künneth and projection morphisms built from `t₁`, `t₂` and the counit. A
pairing in the source of `Q`, through the cup product `cup` and `ev`, followed by `Pkω`, is
`Pk ▷ _`, `pm` and `G` of the pairing in the target through `ev`. -/
lemma Adjunction.pairing_comp_kunneth (Q : 𝒞 ⥤ 𝒞') [Q.Monoidal] {G : 𝒞' ⥤ 𝒞}
    (adj : Q ⊣ G) (P₂ : 𝒜 ⥤ 𝒞) [P₂.Monoidal] (P₂' : ℬ ⥤ 𝒞') [P₂'.Monoidal] (R : ℬ ⥤ 𝒜)
    (hβ : ∀ X Y : 𝒞, Q.map (β_ X Y).hom ≫ δ Q Y X = δ Q X Y ≫ (β_ _ _).hom)
    {M D ω : ℬ} (ev : M ⊗ D ⟶ ω) (a : 𝒞) (a' : 𝒞') (t₁ : Q.obj a ⟶ a')
    (t₂ : ∀ N : ℬ, Q.obj (P₂.obj (R.obj N)) ⟶ P₂'.obj N)
    (ht₂ : Q.map (P₂.map (R.map ev)) ≫ t₂ ω = t₂ (M ⊗ D) ≫ P₂'.map ev)
    (cup : R.obj M ⊗ R.obj D ⟶ R.obj (M ⊗ D))
    (hcup : Q.map (μ P₂ _ _ ≫ P₂.map cup) ≫ t₂ (M ⊗ D) =
      δ Q _ _ ≫ (t₂ M ⊗ₘ t₂ D) ≫ μ P₂' M D)
    (Pk : a ⊗ P₂.obj (R.obj D) ⟶ G.obj (a' ⊗ P₂'.obj D))
    (hPk : (adj.homEquiv _ _).symm Pk = δ Q _ _ ≫ t₁ ▷ _ ≫ a' ◁ t₂ D)
    (Pkω : a ⊗ P₂.obj (R.obj ω) ⟶ G.obj (a' ⊗ P₂'.obj ω))
    (hPkω : (adj.homEquiv _ _).symm Pkω = δ Q _ _ ≫ t₁ ▷ _ ≫ a' ◁ t₂ ω)
    (pm : G.obj (a' ⊗ P₂'.obj D) ⊗ P₂.obj (R.obj M) ⟶
      G.obj ((a' ⊗ P₂'.obj D) ⊗ Q.obj (P₂.obj (R.obj M))))
    (hpm : (adj.homEquiv _ _).symm pm = δ Q _ _ ≫ adj.counit.app _ ▷ _)
    (b : (a ⊗ P₂.obj (R.obj D)) ⊗ P₂.obj (R.obj M) ⟶
      P₂.obj (R.obj M) ⊗ (a ⊗ P₂.obj (R.obj D))) (hb : b = (β_ _ _).hom)
    (b' : (a' ⊗ P₂'.obj D) ⊗ P₂'.obj M ⟶ P₂'.obj M ⊗ (a' ⊗ P₂'.obj D))
    (hb' : b' = (β_ _ _).hom) (y : a' ⊗ P₂'.obj D ⟶ a' ⊗ P₂'.obj D) (hy : y = 𝟙 _) :
    (b ≫ (α_ _ _ _).inv ≫ (β_ _ a).hom ▷ _ ≫ (α_ _ _ _).hom ≫ a ◁ μ P₂ _ _ ≫
        a ◁ P₂.map (cup ≫ R.map ev)) ≫ Pkω =
      Pk ▷ _ ≫ pm ≫ G.map ((a' ⊗ P₂'.obj D) ◁ t₂ M ≫ (b' ≫ P₂'.obj M ◁ y ≫
        (α_ _ _ _).inv ≫ (β_ _ a').hom ▷ _ ≫ (α_ _ _ _).hom ≫ a' ◁ μ P₂' M D ≫
        a' ◁ P₂'.map ev)) := by
  subst hb hb' hy
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_naturality_right_symm, hPkω, hpm]
  have hPk' : Q.map Pk ≫ adj.counit.app _ = δ Q _ _ ≫ t₁ ▷ _ ≫ a' ◁ t₂ D := by
    rw [← hPk, Adjunction.homEquiv_counit]
  have key : Q.map (μ P₂ _ _ ≫ P₂.map (cup ≫ R.map ev)) ≫ t₂ ω =
      δ Q _ _ ≫ (t₂ M ⊗ₘ t₂ D) ≫ μ P₂' M D ≫ P₂'.map ev := by
    rw [P₂.map_comp, ← Category.assoc (μ P₂ _ _), Q.map_comp, Category.assoc, ht₂,
      reassoc_of% hcup]
  have nat := pairingBraid_naturality t₁ (t₂ D) (t₂ M)
  simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc] at nat
  rw [← whiskerLeft_comp,
    show ∀ {W : 𝒞} (g : P₂.obj (R.obj M) ⊗ P₂.obj (R.obj D) ⟶ W),
      (β_ (a ⊗ P₂.obj (R.obj D)) (P₂.obj (R.obj M))).hom ≫ (α_ _ _ _).inv ≫
        (β_ _ a).hom ▷ _ ≫ (α_ _ _ _).hom ≫ a ◁ g =
      ((β_ (a ⊗ P₂.obj (R.obj D)) (P₂.obj (R.obj M))).hom ≫ (α_ _ _ _).inv ≫
        (β_ _ a).hom ▷ _ ≫ (α_ _ _ _).hom) ≫ a ◁ g from fun _ ↦ by simp only [Category.assoc],
    Q.map_comp, Category.assoc, ← δ_natural_right_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp, key, whiskerLeft_comp, ← whisker_exchange_assoc,
    reassoc_of% (Functor.map_pairingBraid_comp_δ Q hβ)]
  simp only [Category.assoc]
  rw [← δ_natural_left_assoc, ← comp_whiskerRight_assoc, hPk']
  simp only [whiskerLeft_id, Category.id_comp, comp_whiskerRight, Category.assoc,
    MonoidalCategory.tensorHom_def, whiskerLeft_comp]
  rw [reassoc_of% nat]
  simp only [whiskerLeft_comp, Category.assoc]

end Braided

/-- Let `kP` and `kPT` be pairings natural in their first variable, `χ` and `Pk` morphisms with
`kP χ = kPE ≫ τ` and `Pk` invertible, and let `τ` and `kPE` be compared with `kAT` and `kPT` by
`hC` and `hD` through the projection formula `PF`, the isomorphism `ι : H ≅ H'` and the square
`sq : H ⋙ P ⟶ G ⋙ F`. Then `P (kP (H' y ≫ Pk⁻¹ ≫ χ)) ≫ kA` is the transport of `kPT y`. -/
lemma Functor.map_pairing_comp_eq_transport {CQ CP CX CT : Type*} [Category* CQ]
    [Category* CP] [Category* CX] [Category* CT] (P : CP ⥤ CX) (H Hs : CQ ⥤ CP) (G : CQ ⥤ CT)
    (F : CT ⥤ CX)
    (sq : H ⋙ P ⟶ G ⋙ F) (ι : H ≅ Hs) (TP : CP ⥤ CP ⥤ CP) (TQ : CQ ⥤ CQ ⥤ CQ) (L : CP)
    {L' L'' : CQ} (c : L' ⟶ L'')
    (PF : ∀ W, (TP.obj (H.obj W)).obj L ⟶ H.obj ((TQ.obj W).obj L'))
    (hPF : ∀ {W W' : CQ} (z : W' ⟶ W),
      (TP.map (H.map z)).app L ≫ PF W = PF W' ≫ H.map ((TQ.map z).app L'))
    {V W : CQ} (y : W ⟶ V)
    (pm : (TP.obj (Hs.obj V)).obj L ⟶ Hs.obj ((TQ.obj V).obj L'))
    (hpm : PF V ≫ ι.hom.app _ = (TP.map (ι.hom.app V)).app L ≫ pm)
    {B B' E E₀ : CP} {K : CX} (Pk : B ⟶ Hs.obj V) [IsIso Pk] (χ : B ⟶ B')
    (kP : ∀ {Z : CP}, (Z ⟶ B') → ((TP.obj Z).obj L ⟶ E))
    (hkP : ∀ {Z Z' : CP} (z : Z' ⟶ Z) (x : Z ⟶ B'), kP (z ≫ x) = (TP.map z).app L ≫ kP x)
    (kPE : (TP.obj B).obj L ⟶ E₀) (τ : E₀ ⟶ E) (hB : kP χ = kPE ≫ τ)
    (kA : P.obj E ⟶ K) {Vω : CQ} {M : CT} (Pkω : E₀ ⟶ Hs.obj Vω) (kAT : G.obj Vω ⟶ M)
    (e : F.obj M ⟶ K)
    (kPT : ∀ {Z : CQ}, (Z ⟶ V) → ((TQ.obj Z).obj L'' ⟶ Vω))
    (hkPT : ∀ {Z Z' : CQ} (z : Z' ⟶ Z) (x : Z ⟶ V), kPT (z ≫ x) = (TQ.map z).app L'' ≫ kPT x)
    (hC : P.map τ ≫ kA = P.map (Pkω ≫ ι.inv.app Vω) ≫ sq.app Vω ≫ F.map kAT ≫ e)
    (hD : kPE ≫ Pkω = (TP.map Pk).app L ≫ pm ≫ Hs.map ((TQ.obj V).map c ≫ kPT (𝟙 V))) :
    P.map (kP (Hs.map y ≫ CategoryTheory.inv Pk ≫ χ)) ≫ kA =
      P.map ((TP.map (ι.inv.app W)).app L ≫ PF W) ≫ sq.app _ ≫
        F.map (G.map ((TQ.obj W).map c) ≫ G.map (kPT y) ≫ kAT) ≫ e := by
  have h₁ : kP (Hs.map y ≫ CategoryTheory.inv Pk ≫ χ) =
      (TP.map (Hs.map y ≫ CategoryTheory.inv Pk)).app L ≫ kPE ≫ τ := by
    rw [← Category.assoc, hkP, hB]
  have hpm' : pm = (TP.map (ι.inv.app V)).app L ≫ PF V ≫ ι.hom.app _ := by
    rw [hpm, ← NatTrans.comp_app_assoc, ← TP.map_comp, Iso.inv_hom_id_app, TP.map_id,
      NatTrans.id_app, Category.id_comp]
  have hX : (TP.map (Hs.map y ≫ CategoryTheory.inv Pk)).app L ≫ (TP.map Pk).app L ≫ pm =
      (TP.map (ι.inv.app W)).app L ≫ PF W ≫ H.map ((TQ.map y).app L') ≫ ι.hom.app _ := by
    rw [hpm', ← NatTrans.comp_app_assoc, ← TP.map_comp, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, ← NatTrans.comp_app_assoc, ← TP.map_comp, ι.inv.naturality, TP.map_comp,
      NatTrans.comp_app, Category.assoc, reassoc_of% (hPF y)]
  have hg : H.map ((TQ.map y).app L') ≫ ι.hom.app _ ≫
      Hs.map ((TQ.obj V).map c ≫ kPT (𝟙 V)) ≫ ι.inv.app Vω =
        H.map ((TQ.obj W).map c ≫ kPT y) := by
    rw [← ι.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id, ← H.map_comp,
      ← Category.assoc, ← (TQ.map y).naturality, Category.assoc, ← hkPT, Category.comp_id]
  have hs := sq.naturality ((TQ.obj W).map c ≫ kPT y)
  simp only [Functor.comp_map] at hs
  calc P.map (kP (Hs.map y ≫ CategoryTheory.inv Pk ≫ χ)) ≫ kA
      = P.map ((TP.map (Hs.map y ≫ CategoryTheory.inv Pk)).app L ≫ kPE ≫ Pkω ≫ ι.inv.app Vω) ≫
          sq.app Vω ≫ F.map kAT ≫ e := by
        rw [h₁]
        simp only [P.map_comp, Category.assoc]
        rw [hC]
        simp only [P.map_comp, Category.assoc]
    _ = P.map (((TP.map (ι.inv.app W)).app L ≫ PF W) ≫ H.map ((TQ.obj W).map c ≫ kPT y)) ≫
          sq.app Vω ≫ F.map kAT ≫ e := by
        rw [reassoc_of% hD, reassoc_of% hX, hg, Category.assoc]
    _ = _ := by
        rw [P.map_comp, Category.assoc, reassoc_of% hs]
        simp only [F.map_comp, G.map_comp, Category.assoc]

end CategoryTheory
