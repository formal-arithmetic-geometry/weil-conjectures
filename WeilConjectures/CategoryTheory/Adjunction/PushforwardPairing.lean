/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The pushforward pairing of an adjunction

For an adjunction `Lq ⊣ Rq`, tensor products on both sides with comparison maps
`Lq (X ⊗ Y) ⟶ Lq X ⊗ Lq Y`, a morphism `β : Lq A ⟶ B` and an adjunction `B ⊗ - ⊣ R_B`, the
*pushforward pairing* `A ⊗ Rq (R_B N) ⟶ M` of a morphism `ξ : Rq N ⟶ M`
(`CategoryTheory.Adjunction.pushforwardPairing`) transports the evaluation of `R_B` along `Rq`.
Transposes of pairings are compatible with it
(`CategoryTheory.Adjunction.comp_map_comp_homEquiv_pushforwardPairing`).
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Adjunction

/-- The *pushforward pairing* `A ⊗ Rq (R_B N) ⟶ M` of `ξ : Rq N ⟶ M`, for an adjunction
`Lq ⊣ Rq`, tensor products `T_S`, `T_P` with comparisons `tc : Lq (X ⊗ Y) ⟶ Lq X ⊗ Lq Y`, a
morphism `β : Lq A ⟶ B` and an adjunction `B ⊗ - ⊣ R_B`: the transpose along `Lq ⊣ Rq` of
`Lq (A ⊗ Rq R_B N) ⟶ Lq A ⊗ Lq Rq R_B N ⟶ B ⊗ R_B N ⟶ N`, followed by `ξ`. -/
def pushforwardPairing {𝒮 𝒟 : Type*} [Category 𝒮] [Category 𝒟] {Lq : 𝒮 ⥤ 𝒟} {Rq : 𝒟 ⥤ 𝒮}
    (adj : Lq ⊣ Rq) (TS : 𝒮 ⥤ 𝒮 ⥤ 𝒮) (TP : 𝒟 ⥤ 𝒟 ⥤ 𝒟)
    (tc : ∀ X Y : 𝒮, Lq.obj ((TS.obj X).obj Y) ⟶ (TP.obj (Lq.obj X)).obj (Lq.obj Y))
    {A : 𝒮} {B : 𝒟} (β : Lq.obj A ⟶ B) {RB : 𝒟 ⥤ 𝒟} (adjB : TP.obj B ⊣ RB) {N : 𝒟} {M : 𝒮}
    (ξ : Rq.obj N ⟶ M) : (TS.obj A).obj (Rq.obj (RB.obj N)) ⟶ M :=
  adj.homEquiv _ _ (tc A _ ≫ (TP.map β).app _ ≫ (TP.obj B).map (adj.counit.app _) ≫
    adjB.counit.app N) ≫ ξ

/-- If isomorphisms `κ_X`, `κ_S` are the transposes of pairings `pairX`, `pairS`, and `pairX`,
read through the transpose of `ρ` and transposed along `Lq ⊣ Rq`, followed by `ξ` is `pairS`,
then `ρ ≫ Rq κ_X` followed by the transpose of the pushforward pairing of `ξ` is `κ_S`. -/
lemma comp_map_comp_homEquiv_pushforwardPairing {𝒮 𝒟 : Type*} [Category 𝒮] [Category 𝒟]
    {Lq : 𝒮 ⥤ 𝒟} {Rq : 𝒟 ⥤ 𝒮} (adj : Lq ⊣ Rq) (TS : 𝒮 ⥤ 𝒮 ⥤ 𝒮) (TP : 𝒟 ⥤ 𝒟 ⥤ 𝒟)
    (tc : ∀ X Y : 𝒮, Lq.obj ((TS.obj X).obj Y) ⟶ (TP.obj (Lq.obj X)).obj (Lq.obj Y))
    (tc_nat : ∀ (X : 𝒮) {Y Y' : 𝒮} (f : Y ⟶ Y'),
      Lq.map ((TS.obj X).map f) ≫ tc X Y' = tc X Y ≫ (TP.obj _).map (Lq.map f))
    {A PS BS : 𝒮} {B PX BX : 𝒟} (β : Lq.obj A ⟶ B)
    {RA : 𝒮 ⥤ 𝒮} (adjA : TS.obj A ⊣ RA) {RB : 𝒟 ⥤ 𝒟} (adjB : TP.obj B ⊣ RB)
    (ρ : PS ⟶ Rq.obj PX) (κX : PX ≅ RB.obj BX) (κS : PS ≅ RA.obj BS) (ξ : Rq.obj BX ⟶ BS)
    (pairX : (TP.obj B).obj PX ⟶ BX) (pairS : (TS.obj A).obj PS ⟶ BS)
    (hX : (TP.obj B).map κX.hom ≫ adjB.counit.app BX = pairX)
    (hS : (TS.obj A).map κS.hom ≫ adjA.counit.app BS = pairS)
    (h : adj.homEquiv _ _ (tc A PS ≫ (TP.map β).app _ ≫ (TP.obj B).map ((adj.homEquiv _ _).symm ρ) ≫
      pairX) ≫ ξ = pairS) :
    ρ ≫ Rq.map κX.hom ≫ adjA.homEquiv _ _ (pushforwardPairing adj TS TP tc β adjB ξ) =
      κS.hom := by
  rw [pushforwardPairing, ← Category.assoc, ← Adjunction.homEquiv_naturality_left,
    ← (adjA.homEquiv _ _).apply_symm_apply κS.hom, Adjunction.homEquiv_counit, hS, ← h]
  congr 1
  rw [← Category.assoc, ← Adjunction.homEquiv_naturality_left]
  congr 2
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, reassoc_of% (tc_nat A (Rq.map κX.hom)),
    reassoc_of% (tc_nat A ρ), ← hX]
  have n₁ := (TP.map β).naturality (Lq.map ρ)
  have n₂ := (TP.map β).naturality (Lq.map (Rq.map κX.hom))
  have c := adj.counit.naturality κX.hom
  simp only [Functor.comp_map, Functor.id_map] at c
  have c' := congrArg (TP.obj B).map c
  simp only [Functor.map_comp] at c'
  rw [reassoc_of% n₂, reassoc_of% n₁, reassoc_of% c', Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc]

end CategoryTheory.Adjunction
