/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SectionIntegral

/-!
# The integral of a transposed section as a trace

Let `F ⊣ G` and `S ⊣ R` be adjunctions between categories `𝒞` and `𝒟` with an identification
`I : S ≅ G` (the shape of `Lf^* ⊣ Rf_*`, `Rf_! ⊣ Rf^!` and `Rf_! ≅ Rf_*` for a proper morphism
`f`), and let `T_𝒞`, `T_𝒟` be bifunctors with a comparison `F (X ⊗ Y) ⟶ F X ⊗ F Y`, a symmetry
and a projection map `S Z ⊗ A ⟶ S (Z ⊗ F A)`. For adjunctions `A ⊗ - ⊣ [A, -]` and
`F A ⊗ - ⊣ [F A, -]` and an identification `R [A, B] ≅ [F A, R B]` transposed to the projection
map, the integral (`CategoryTheory.Adjunction.sectionIntegral`) of the transpose
`e ⟶ [F A, R B] ≅ R [A, B]` of `v : F A ⟶ R B` is, after uncurrying, the *trace*
`A ⊗ e ≅ A ⟶ G F A ≅ S F A ⟶ S R B ⟶ B` of `v`
(`CategoryTheory.Adjunction.map_sectionIntegral_comp_counit`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open Category

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G)
  {S : 𝒟 ⥤ 𝒞} (I : S ≅ G) (TC : 𝒞 ⥤ 𝒞 ⥤ 𝒞) (TD : 𝒟 ⥤ 𝒟 ⥤ 𝒟)
  (tc : ∀ X Y : 𝒞, F.obj ((TC.obj X).obj Y) ⟶ (TD.obj (F.obj X)).obj (F.obj Y))

/-- The projection map at the unit: if the projection map `π : S e ⊗ A ⟶ S (e ⊗ F A)` is, through
`I : S ≅ G`, the transpose of `F (G e ⊗ A) ⟶ F G e ⊗ F A ⟶ e ⊗ F A`, then
`A ⊗ e' ⟶ A ⊗ G F e' ⟶ A ⊗ G e ≅ A ⊗ S e ⟶ S e ⊗ A ⟶ S (e ⊗ F A) ⟶ S F A` is
`A ⊗ e' ⟶ A ⟶ G F A ≅ S F A`, as soon as the unit constraint `hunit` holds after `F`. -/
lemma map_unit_comp_projection_eq
    (tc_nat : ∀ {X X' : 𝒞} (g : X ⟶ X') (Y : 𝒞),
      F.map ((TC.map g).app Y) ≫ tc X' Y = tc X Y ≫ (TD.map (F.map g)).app (F.obj Y))
    {A eC : 𝒞} {eD : 𝒟} (ε : F.obj eC ⟶ eD) (bC : TC.obj A ⟶ TC.flip.obj A)
    (pm : (TC.obj (S.obj eD)).obj A ⟶ S.obj ((TD.obj eD).obj (F.obj A)))
    (hpm : pm ≫ I.hom.app _ = (TC.map (I.hom.app eD)).app A ≫
      adj.homEquiv _ _ (tc (G.obj eD) A ≫ (TD.map (adj.counit.app eD)).app (F.obj A)))
    (r : (TD.obj eD).obj (F.obj A) ⟶ F.obj A) (ρA : (TC.obj A).obj eC ⟶ A)
    (hunit : F.map (bC.app eC) ≫ tc eC A ≫ (TD.map ε).app (F.obj A) ≫ r = F.map ρA) :
    (TC.obj A).map (adj.unit.app eC ≫ G.map ε ≫ I.inv.app eD) ≫ bC.app (S.obj eD) ≫ pm ≫
        S.map r =
      ρA ≫ adj.unit.app A ≫ I.inv.app (F.obj A) := by
  rw [← cancel_mono (I.hom.app (F.obj A))]
  simp only [assoc, Iso.inv_hom_id_app]
  erw [comp_id]
  rw [I.hom.naturality, reassoc_of% hpm, Functor.map_comp, Functor.map_comp, assoc, assoc,
    bC.naturality_assoc, Functor.flip_obj_map, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, Functor.map_id, NatTrans.id_app, id_comp, ← Functor.map_comp_assoc,
    ← homEquiv_naturality_right, ← assoc]
  erw [← homEquiv_naturality_left]
  have hρ : ρA ≫ adj.unit.app A = adj.homEquiv _ _ (F.map ρA) := by
    rw [homEquiv_unit]
    exact adj.unit.naturality ρA
  rw [hρ]
  congr 1
  have h₁ := bC.naturality (adj.unit.app eC ≫ G.map ε)
  rw [Functor.flip_obj_map] at h₁
  rw [h₁, F.map_comp]
  simp only [assoc]
  rw [reassoc_of% (tc_nat (adj.unit.app eC ≫ G.map ε) A), ← NatTrans.comp_app_assoc, ← TD.map_comp,
    F.map_comp, assoc]
  erw [adj.counit.naturality, left_triangle_components_assoc]
  exact hunit

/-- **The integral of a transposed section is the trace**: for adjunctions `F ⊣ G`, `S ⊣ R`,
`I : S ≅ G`, `ε : F e' ≅ e`, adjunctions `A ⊗ - ⊣ [A, -]`, `F A ⊗ - ⊣ [F A, -]` and an
identification `D : R [A, B] ≅ [F A, R B]` which is transposed, through a symmetry `b_𝒞`, a
projection map `π` and a symmetry `b_𝒟`, to the evaluation (`hD`), the integral of the transpose
`e ⟶ [F A, R B] ≅ R [A, B]` of `ρ ≫ v` is transposed to `A ⊗ e' ⟶ A ⟶ G F A ≅ S F A ⟶ S R B ⟶ B`
(the unit constraint `hunit` and the description `hπ` of `π` through `I` being given). -/
theorem map_sectionIntegral_comp_counit {R : 𝒞 ⥤ 𝒟} (adjS : S ⊣ R)
    (tc_nat : ∀ {X X' : 𝒞} (g : X ⟶ X') (Y : 𝒞),
      F.map ((TC.map g).app Y) ≫ tc X' Y = tc X Y ≫ (TD.map (F.map g)).app (F.obj Y))
    {A eC : 𝒞} {eD : 𝒟} (ε : F.obj eC ≅ eD) {HA : 𝒞 ⥤ 𝒞} (adjA : TC.obj A ⊣ HA)
    {HFA : 𝒟 ⥤ 𝒟} (adjFA : TD.obj (F.obj A) ⊣ HFA) {B : 𝒞}
    (D : R.obj (HA.obj B) ≅ HFA.obj (R.obj B)) (v : F.obj A ⟶ R.obj B)
    (bC : TC.obj A ⟶ TC.flip.obj A) (bD : TD.flip.obj (F.obj A) ⟶ TD.obj (F.obj A))
    (pm : ∀ Z : 𝒟, (TC.obj (S.obj Z)).obj A ⟶ S.obj ((TD.obj Z).obj (F.obj A)))
    (pm_nat : ∀ {Z Z' : 𝒟} (g : Z ⟶ Z'),
      (TC.map (S.map g)).app A ≫ pm Z' = pm Z ≫ S.map ((TD.map g).app (F.obj A)))
    (hπ : pm eD ≫ I.hom.app _ = (TC.map (I.hom.app eD)).app A ≫
      adj.homEquiv _ _ (tc (G.obj eD) A ≫ (TD.map (adj.counit.app eD)).app (F.obj A)))
    (hD : (TC.obj A).map (S.map D.inv ≫ adjS.counit.app (HA.obj B)) ≫ adjA.counit.app B =
      bC.app _ ≫ pm _ ≫ S.map (bD.app _) ≫ S.map (adjFA.counit.app (R.obj B)) ≫
        adjS.counit.app B)
    (ρC : (TC.obj A).obj eC ⟶ A) (ρD : (TD.obj (F.obj A)).obj eD ⟶ F.obj A)
    (hunit : F.map (bC.app eC) ≫ tc eC A ≫ (TD.map ε.hom).app (F.obj A) ≫ bD.app eD ≫ ρD =
      F.map ρC) :
    (TC.obj A).map (sectionIntegral adj adjS I ε (adjFA.homEquiv _ _ (ρD ≫ v) ≫ D.inv)) ≫
        adjA.counit.app B =
      ρC ≫ adj.unit.app A ≫ I.inv.app (F.obj A) ≫ S.map v ≫ adjS.counit.app B := by
  have h₁ := bC.naturality (S.map (adjFA.homEquiv _ _ (ρD ≫ v)))
  have h₂ := bD.naturality (adjFA.homEquiv _ _ (ρD ≫ v))
  rw [Functor.flip_obj_map] at h₁
  rw [Functor.flip_obj_map] at h₂
  have h₄ : (TD.obj (F.obj A)).map (adjFA.homEquiv _ _ (ρD ≫ v)) ≫ adjFA.counit.app (R.obj B) =
      ρD ≫ v :=
    (adjFA.homEquiv_counit _ _ _).symm.trans ((adjFA.homEquiv _ _).symm_apply_apply _)
  rw [Functor.map_comp, assoc] at hD
  rw [sectionIntegral, homEquiv_counit]
  simp only [Functor.map_comp, assoc]
  rw [hD, reassoc_of% h₁, reassoc_of% (pm_nat _),
    ← S.map_comp_assoc, ← S.map_comp_assoc, assoc, reassoc_of% h₂, h₄]
  have h₃ := map_unit_comp_projection_eq adj I TC TD tc tc_nat ε.hom bC (pm eD) hπ
    (bD.app eD ≫ ρD) ρC (by simpa only [assoc] using hunit)
  simp only [Functor.map_comp, assoc] at h₃ ⊢
  rw [reassoc_of% h₃]

end CategoryTheory.Adjunction
