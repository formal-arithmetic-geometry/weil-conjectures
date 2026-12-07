/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Adjoints through a comparison of right adjoints of a composite

For adjunctions `S ⊣ U`, `T ⊣ H`, `T' ⊣ H'` and `e : S ⋙ T ≅ T' ⋙ S`, the comparison
`χ : H ⋙ U ≅ U ⋙ H'` of the right adjoints of `S ⋙ T` is computed on adjoints
(`CategoryTheory.Adjunction.homEquiv_symm_comp_rightAdjointUniq_inv`).
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Adjunction


variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]

/-- For adjunctions `S ⊣ U`, `T ⊣ H` and `T' ⊣ H'` and an isomorphism `e : S ⋙ T ≅ T' ⋙ S`, let
`χ : H ⋙ U ≅ U ⋙ H'` be the comparison of the right adjoints of `S ⋙ T`. For `S ≅ G`, the
`T ⊣ H`-adjoint of `X ⟶ G Z --G (γ ≫ χ⁻¹)--> G U H N ≅ S U H N ⟶ H N` is
`T X ⟶ T G Z ≅ T S Z ≅ S T' Z --S γ♭--> S U N ⟶ N`. -/
lemma homEquiv_symm_comp_rightAdjointUniq_inv {S G : 𝒞 ⥤ 𝒟} {U : 𝒟 ⥤ 𝒞} {T H : 𝒟 ⥤ 𝒟}
    {T' H' : 𝒞 ⥤ 𝒞} (adjS : S ⊣ U) (adjT : T ⊣ H) (adjT' : T' ⊣ H') (e : S ⋙ T ≅ T' ⋙ S)
    (ι : S ≅ G) {X : 𝒟} {Z Z' : 𝒞} (N : 𝒟) (η : X ⟶ G.obj Z) (γ₁ : Z ⟶ Z')
    (γ₂ : Z' ⟶ H'.obj (U.obj N)) (x : H'.obj (U.obj N) ⟶ U.obj (H.obj N))
    (hx : x = ((adjS.comp adjT).rightAdjointUniq
      ((adjT'.comp adjS).ofNatIsoLeft e.symm)).inv.app N) :
    (adjT.homEquiv _ _).symm (η ≫ G.map (γ₁ ≫ γ₂ ≫ x) ≫ ι.inv.app (U.obj (H.obj N)) ≫
        adjS.counit.app (H.obj N)) =
      T.map (η ≫ ι.inv.app Z) ≫ e.hom.app Z ≫
        S.map ((adjT'.homEquiv _ _).symm (γ₁ ≫ γ₂)) ≫ adjS.counit.app N := by
  subst hx
  rw [← Category.assoc γ₁]
  generalize γ₁ ≫ γ₂ = γ
  have hχ := Adjunction.rightAdjointUniq_hom_app_counit
    ((adjT'.comp adjS).ofNatIsoLeft e.symm) (adjS.comp adjT) N
  have hc : ((adjT'.comp adjS).ofNatIsoLeft e.symm).counit.app N =
      e.hom.app ((U ⋙ H').obj N) ≫ S.map (adjT'.counit.app (U.obj N)) ≫ adjS.counit.app N := by
    simp [Adjunction.ofNatIsoLeft]
  rw [← Adjunction.rightAdjointUniq_inv_app, Adjunction.comp_counit_app, hc,
    Functor.comp_map] at hχ
  have he := e.hom.naturality γ
  simp only [Functor.comp_map] at he
  rw [Adjunction.homEquiv_counit, ι.inv.naturality_assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [hχ]
  erw [reassoc_of% he]
  rw [Adjunction.homEquiv_counit]
  simp



end CategoryTheory.Adjunction
