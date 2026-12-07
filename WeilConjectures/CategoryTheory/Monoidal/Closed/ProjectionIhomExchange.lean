/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# The exchange of an exceptional inverse image with internal homs along an equivalence

Let `G : D ⥤ C` be a monoidal functor between braided monoidal closed categories with a right
adjoint `G ⊣ R` whose unit is invertible, and let `F ⊣ U` be a second adjunction with
identifications `ι : F ≅ R` and `θ : U ≅ G` compatible with the counit of `F ⊣ U` and the unit of
`G ⊣ R`. This models the exceptional adjunction `Rf_! ⊣ Rf^!` along an isomorphism of schemes `f`,
with `Rf_! ≅ Rf_*` and `Rf^! ≅ Lf^*`.

A projection formula `e : M ⊗ F(-) ≅ F(G M ⊗ -)`, read through `ι` as the projection map of
`G ⊣ R`, induces the exchange isomorphism `χ : U RHom(M, N) ≅ RHom(G M, U N)` comparing the
right adjoints of `M ⊗ F(-)` and `F(G M ⊗ -)`. Through `θ`, it is the closed structure of the
monoidal functor `G` (`CategoryTheory.Adjunction.whiskerLeft_rightAdjointUniq_inv_app_comp_map_ev`).

Finally, `CategoryTheory.MonoidalClosed.tensorHom_curry'_comp_μ_comp_map` transports the mate of a
morphism along such an exchange map and a monoidal functor.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]

/-- The projection map `R X ⊗ M ⟶ R (X ⊗ G M)` of a right adjoint `R` of a monoidal functor `G`,
precomposed with the unit, is the image under `R` of the comonoidal structure of `G`. -/
@[reassoc]
lemma unit_app_whiskerRight_comp_homEquiv {G : D ⥤ C} [G.Monoidal] {R : C ⥤ D} (adj : G ⊣ R)
    (W M : D) :
    adj.unit.app W ▷ M ≫ adj.homEquiv _ _
        (δ G (R.obj (G.obj W)) M ≫ adj.counit.app (G.obj W) ▷ G.obj M) =
      adj.unit.app (W ⊗ M) ≫ R.map (δ G W M) := by
  have h : G.map (adj.unit.app W ▷ M) ≫ δ G (R.obj (G.obj W)) M ≫
      adj.counit.app (G.obj W) ▷ G.obj M = δ G W M := by
    erw [← δ_natural_left_assoc]
    rw [← comp_whiskerRight]
    erw [adj.left_triangle_components]
    rw [id_whiskerRight, Category.comp_id]
    rfl
  rw [adj.homEquiv_unit, ← adj.unit_naturality_assoc, ← R.map_comp]
  exact congrArg (fun x ↦ adj.unit.app (W ⊗ M) ≫ R.map x) h

end CategoryTheory.Adjunction

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]

/-- The projection map `R Z ⊗ M ⟶ R (Z ⊗ G M)` of a right adjoint `R` of a monoidal functor `G`
is natural in `Z`. -/
@[reassoc]
lemma homEquiv_δ_comp_counit_whiskerRight_naturality {G : D ⥤ C} [G.Monoidal] {R : C ⥤ D}
    (adj : G ⊣ R) {Z Z' : C} (g : Z ⟶ Z') (M : D) :
    adj.homEquiv _ _ (δ G (R.obj Z) M ≫ adj.counit.app Z ▷ G.obj M) ≫ R.map (g ▷ G.obj M) =
      R.map g ▷ M ≫ adj.homEquiv _ _ (δ G (R.obj Z') M ≫ adj.counit.app Z' ▷ G.obj M) := by
  rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left, Category.assoc,
    ← comp_whiskerRight, ← δ_natural_left_assoc, ← comp_whiskerRight]
  erw [adj.counit_naturality]
  rfl


variable [BraidedCategory C] [BraidedCategory D] [MonoidalClosed C] [MonoidalClosed D]

omit [MonoidalClosed C] in
/-- The key computation for `whiskerLeft_rightAdjointUniq_inv_app_comp_map_ev`: the candidate
`θ ≫ curry (μ ≫ G ev ≫ θ⁻¹)` for the exchange isomorphism is compatible with the counits. -/
lemma exchange_counit_aux (G : D ⥤ C) [G.Monoidal]
    (hG : ∀ X Y : D, μ G X Y ≫ G.map (β_ X Y).hom = (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X)
    {R : C ⥤ D} (adjG : G ⊣ R) [IsIso adjG.unit] {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    (ι : F ≅ R) (θ : U ≅ G)
    (hθ : ∀ B, adj.counit.app B ≫ adjG.unit.app B = ι.hom.app (U.obj B) ≫ R.map (θ.hom.app B))
    (M : D) (e : F ⋙ tensorLeft M ≅ tensorLeft (G.obj M) ⋙ F)
    (he : ∀ Z, e.hom.app Z ≫ ι.hom.app _ = (β_ M (F.obj Z)).hom ≫ ι.hom.app Z ▷ M ≫
      adjG.homEquiv _ _ (δ G (R.obj Z) M ≫ adjG.counit.app Z ▷ G.obj M) ≫
        R.map (β_ (G.obj M) Z).inv)
    (B : D) :
    e.hom.app (U.obj ((ihom M).obj B)) ≫
        F.map (G.obj M ◁ θ.hom.app ((ihom M).obj B) ≫ μ G M ((ihom M).obj B) ≫
          G.map ((ihom.ev M).app B) ≫ θ.inv.app B) ≫ adj.counit.app B =
      M ◁ adj.counit.app ((ihom M).obj B) ≫ (ihom.ev M).app B := by
  rw [← cancel_mono (adjG.unit.app B), Category.assoc, Category.assoc, hθ,
    ι.hom.naturality_assoc, ← R.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [reassoc_of% (he _)]
  have hb : δ G ((ihom M).obj B) M ≫ (β_ (G.obj M) (G.obj ((ihom M).obj B))).inv ≫
      μ G M ((ihom M).obj B) = G.map (β_ M ((ihom M).obj B)).inv := by
    rw [← cancel_mono (G.map (β_ M ((ihom M).obj B)).hom), Category.assoc, Category.assoc, hG,
      Iso.inv_hom_id_assoc, Functor.Monoidal.δ_μ, ← G.map_comp, Iso.inv_hom_id, G.map_id]
  erw [Category.comp_id]
  rw [← R.map_comp, ← BraidedCategory.braiding_inv_naturality_left_assoc,
    R.map_comp, homEquiv_δ_comp_counit_whiskerRight_naturality_assoc, ← comp_whiskerRight_assoc,
    ← hθ, comp_whiskerRight_assoc]
  erw [unit_app_whiskerRight_comp_homEquiv_assoc]
  dsimp only [Functor.id_obj]
  rw [← R.map_comp, reassoc_of% hb, ← G.map_comp, adjG.unit_naturality,
    ← BraidedCategory.braiding_naturality_right_assoc, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The exchange isomorphism along an equivalence is the closed structure.** Let `G : D ⥤ C`
be a braided monoidal functor with a right adjoint `G ⊣ R` with invertible unit, `F ⊣ U` an
adjunction with `ι : F ≅ R` and `θ : U ≅ G` compatible with the counit of `F ⊣ U` and the unit of
`G ⊣ R`, and `e : M ⊗ F(-) ≅ F(G M ⊗ -)` a projection formula which reads through `ι` as the
projection map of `G ⊣ R`. Then the exchange isomorphism `χ : U RHom(M, B) ≅ RHom(G M, U B)`
of the right adjoints of `M ⊗ F(-)` and `F(G M ⊗ -)` is, through `θ`, the closed structure of
`G`: `G M ⊗ RHom(G M, U B) --χ⁻¹--> G M ⊗ U RHom(M, B) ≅ G M ⊗ G RHom(M, B) ⟶ G B` is the
evaluation followed by `θ`. -/
lemma whiskerLeft_rightAdjointUniq_inv_app_comp_map_ev (G : D ⥤ C) [G.Monoidal]
    (hG : ∀ X Y : D, μ G X Y ≫ G.map (β_ X Y).hom = (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X)
    {R : C ⥤ D} (adjG : G ⊣ R) [IsIso adjG.unit] {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    (ι : F ≅ R) (θ : U ≅ G)
    (hθ : ∀ B, adj.counit.app B ≫ adjG.unit.app B = ι.hom.app (U.obj B) ≫ R.map (θ.hom.app B))
    (M : D) (e : F ⋙ tensorLeft M ≅ tensorLeft (G.obj M) ⋙ F)
    (he : ∀ Z, e.hom.app Z ≫ ι.hom.app _ = (β_ M (F.obj Z)).hom ≫ ι.hom.app Z ▷ M ≫
      adjG.homEquiv _ _ (δ G (R.obj Z) M ≫ adjG.counit.app Z ▷ G.obj M) ≫
        R.map (β_ (G.obj M) Z).inv)
    (B : D) :
    G.obj M ◁ (((adj.comp (ihom.adjunction M)).rightAdjointUniq
        (((ihom.adjunction (G.obj M)).comp adj).ofNatIsoLeft e.symm)).inv.app B ≫
          θ.hom.app ((ihom M).obj B)) ≫ μ G M ((ihom M).obj B) ≫ G.map ((ihom.ev M).app B) =
      (ihom.ev (G.obj M)).app (U.obj B) ≫ θ.hom.app B := by
  have hχ : ((adj.comp (ihom.adjunction M)).rightAdjointUniq
      (((ihom.adjunction (G.obj M)).comp adj).ofNatIsoLeft e.symm)).hom.app B =
        θ.hom.app ((ihom M).obj B) ≫ curry (μ G M ((ihom M).obj B) ≫
          G.map ((ihom.ev M).app B) ≫ θ.inv.app B) := by
    apply ((((ihom.adjunction (G.obj M)).comp adj).ofNatIsoLeft e.symm).homEquiv _ _).symm.injective
    rw [homEquiv_counit, homEquiv_counit, rightAdjointUniq_hom_app_counit]
    simp only [comp_counit_app, ofNatIsoLeft, Functor.comp_map]
    have hev : (tensorLeft (G.obj M)).map (θ.hom.app ((ihom M).obj B) ≫
        curry (μ G M ((ihom M).obj B) ≫ G.map ((ihom.ev M).app B) ≫ θ.inv.app B)) ≫
          (ihom.adjunction (G.obj M)).counit.app (U.obj B) =
        G.obj M ◁ θ.hom.app ((ihom M).obj B) ≫ μ G M ((ihom M).obj B) ≫
          G.map ((ihom.ev M).app B) ≫ θ.inv.app B := by
      erw [MonoidalCategory.whiskerLeft_comp_assoc]
      exact congrArg _ (whiskerLeft_curry_ihom_ev_app _ _ _)
    rw [NatTrans.comp_app, Functor.whiskerLeft_app, comp_counit_app, Iso.symm_inv]
    erw [e.hom.naturality_assoc]
    rw [Functor.comp_map, ← F.map_comp_assoc, hev]
    exact (exchange_counit_aux G hG adjG adj ι θ hθ M e he B).symm
  have h₂ : G.obj M ◁ θ.hom.app ((ihom M).obj B) ≫ μ G M ((ihom M).obj B) ≫
      G.map ((ihom.ev M).app B) =
        G.obj M ◁ ((adj.comp (ihom.adjunction M)).rightAdjointUniq
          (((ihom.adjunction (G.obj M)).comp adj).ofNatIsoLeft e.symm)).hom.app B ≫
          (ihom.ev (G.obj M)).app (U.obj B) ≫ θ.hom.app B := by
    rw [hχ, MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_curry_ihom_ev_app_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, h₂, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id_app, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end CategoryTheory.Adjunction

namespace CategoryTheory.MonoidalClosed

variable {S P : Type*} [Category S] [Category P] [MonoidalCategory S] [MonoidalCategory P]
  [MonoidalClosed S] [MonoidalClosed P]

/-- **Transport of a mate along a monoidal functor.** Let `L : P ⥤ S` be monoidal, `θ : U ≅ L`,
`κ : E ≅ RHom(A, B)` the transpose of a pairing `pairing : A ⊗ E ⟶ B`, and `χ' : RHom(L A, U B) ⟶
U RHom(A, B)` a map which, through `θ`, is compatible with the evaluations. Then for
`w : L A ⟶ U B`, pairing the transport `Λ ⟶ L E` of the mate of `w` along `χ'`, `U κ⁻¹` and `θ`
with `L A` through `L pairing` gives back `w`. -/
lemma tensorHom_curry'_comp_μ_comp_map (L : P ⥤ S) [L.Monoidal] {U : P ⥤ S} (θ : U ≅ L)
    {A B E : P} (κ : E ≅ (ihom A).obj B) (pairing : A ⊗ E ⟶ B)
    (hpairing : A ◁ κ.hom ≫ (ihom.ev A).app B = pairing)
    (χ' : (ihom (L.obj A)).obj (U.obj B) ⟶ U.obj ((ihom A).obj B))
    (h : L.obj A ◁ (χ' ≫ θ.hom.app _) ≫ μ L A _ ≫ L.map ((ihom.ev A).app B) =
      (ihom.ev _).app _ ≫ θ.hom.app B)
    {K K' : S} (e : L.obj A ≅ K) (w : L.obj A ⟶ U.obj B) (c : U.obj B ⟶ K') :
    (ρ_ K).inv ≫ (e.inv ⊗ₘ ((curry' w ≫ χ' ≫ U.map κ.inv) ≫ θ.hom.app E)) ≫ μ L A E ≫
      L.map pairing ≫ θ.inv.app B ≫ c = e.inv ≫ w ≫ c := by
  have hpairing' : A ◁ κ.inv ≫ pairing = (ihom.ev A).app B := by
    rw [← hpairing, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have h' : L.obj A ◁ χ' ≫ L.obj A ◁ θ.hom.app _ ≫ μ L A _ ≫ L.map ((ihom.ev A).app B) =
      (ihom.ev _).app _ ≫ θ.hom.app B := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    exact h
  rw [Category.assoc, Category.assoc, θ.hom.naturality, tensorHom_def, Category.assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc, ← L.map_comp_assoc, hpairing',
    reassoc_of% h', Iso.hom_inv_id_app_assoc,
    whiskerLeft_curry'_ihom_ev_app_assoc]
  rw [← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.MonoidalClosed
