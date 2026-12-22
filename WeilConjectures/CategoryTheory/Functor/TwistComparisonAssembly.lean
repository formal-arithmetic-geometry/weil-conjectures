/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Assembling a twist comparison of a composite functor

Let `C ≅ D ⋙ G` be a composite of functors commuting with shift functors `s` and with "twist"
functors `T` (natural isomorphisms `s ⋙ - ≅ - ⋙ s` and `T ⋙ - ≅ - ⋙ T`), and let `a` be a tensor
isomorphism `G(X ⊗ Y) ≅ G X ⊗ G Y` for bifunctors on the source and target of `G`. A twist
comparison of `C`, made of a map `f`, the commutation of `C` with the shift, the square of `C`
with the twists and an isomorphism `Ψ : T ⋙ s ≅ M ⊗ -`, is computed through the tensor
isomorphism of `D` and `a`, provided the corresponding statements hold for `D` and for `G`
(`CategoryTheory.twistComparison_assembly`). This is the formal skeleton of the comparison of the
étale and pro-étale Tate twists through the tensor isomorphism of the comparison functor.
-/

@[expose] public section

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {𝓔 𝓟 𝓜 : Type*} [Category* 𝓔] [Category* 𝓟] [Category* 𝓜]

/-- **Assembly of a twist comparison of a composite `C ≅ D ⋙ G`.** If `D` carries the twist
comparison `f₂` to `r` through its tensor comparison `δX` and `sν` (hypothesis `hV`), and `G`
carries `r` to the tensor isomorphism `a` followed by `sX` (hypothesis `hR`), then `C` carries
`f₁ ≫ f₂` to the tensor comparison of `D` at `K` followed by `a` and `cK`, provided `f₁` is
compatible with the tensor comparisons (`hδ`) and `cK` corresponds to `sν` and `sX` (`hK`). -/
theorem twistComparison_assembly
    {D : 𝓔 ⥤ 𝓟} {G : 𝓟 ⥤ 𝓜} {C : 𝓔 ⥤ 𝓜} (κ : D ⋙ G ≅ C)
    {sE : 𝓔 ⥤ 𝓔} {sP : 𝓟 ⥤ 𝓟} {sM : 𝓜 ⥤ 𝓜}
    (cD : sE ⋙ D ≅ D ⋙ sP) (cG : sP ⋙ G ≅ G ⋙ sM) (cC : sE ⋙ C ≅ C ⋙ sM)
    {TE : 𝓔 ⥤ 𝓔} {TP : 𝓟 ⥤ 𝓟} {TM : 𝓜 ⥤ 𝓜}
    (sqD : TE ⋙ D ≅ D ⋙ TP) (sqG : TP ⋙ G ≅ G ⋙ TM) (sqC : TE ⋙ C ≅ C ⋙ TM)
    (TB : 𝓟 ⥤ 𝓟 ⥤ 𝓟) (CS : 𝓜 × 𝓜 ⥤ 𝓜)
    (a : uncurry.obj TB ⋙ G ≅ G.prod G ⋙ CS) {Mx : 𝓜} (Ψ : TM ⋙ sM ≅ (curry.obj CS).obj Mx)
    {K N X₂ A₀ A₁ : 𝓔} {Xp₂ : 𝓟}
    (f₁ : A₀ ⟶ A₁) (f₂ : A₁ ⟶ sE.obj (TE.obj N))
    (δK : D.obj A₀ ⟶ (TB.obj (D.obj K)).obj (D.obj N))
    (δX : D.obj A₁ ⟶ (TB.obj (D.obj X₂)).obj (D.obj N))
    (eK : K ⟶ X₂) (sν : D.obj X₂ ⟶ Xp₂) (sX : G.obj Xp₂ ⟶ Mx)
    (r : (TB.obj Xp₂).obj (D.obj N) ⟶ sP.obj (TP.obj (D.obj N)))
    (cK : C.obj K ⟶ Mx)
    (hκc : cC.hom.app (TE.obj N) = κ.inv.app (sE.obj (TE.obj N)) ≫
      G.map (cD.hom.app (TE.obj N)) ≫ cG.hom.app (D.obj (TE.obj N)) ≫ sM.map (κ.hom.app (TE.obj N)))
    (hsq : sqC.hom.app N = κ.inv.app (TE.obj N) ≫ G.map (sqD.hom.app N) ≫
      sqG.hom.app (D.obj N) ≫ TM.map (κ.hom.app N))
    (hV : D.map f₂ ≫ cD.hom.app (TE.obj N) ≫ sP.map (sqD.hom.app N) =
      δX ≫ (TB.map sν).app (D.obj N) ≫ r)
    (hR : G.map r ≫ cG.hom.app (TP.obj (D.obj N)) ≫ sM.map (sqG.hom.app (D.obj N)) ≫
        Ψ.hom.app (G.obj (D.obj N)) =
      a.hom.app (Xp₂, D.obj N) ≫ CS.map (Prod.mkHom sX (𝟙 _)))
    (hδ : D.map f₁ ≫ δX = δK ≫ (TB.map (D.map eK)).app (D.obj N))
    (hK : κ.hom.app K ≫ cK = G.map (D.map eK ≫ sν) ≫ sX) :
    C.map f₁ ≫ C.map f₂ ≫ cC.hom.app (TE.obj N) ≫ sM.map (sqC.hom.app N) ≫
        Ψ.hom.app (C.obj N) =
      κ.inv.app A₀ ≫ G.map δK ≫ a.hom.app (D.obj K, D.obj N) ≫
        CS.map (Prod.mkHom (κ.hom.app K ≫ cK) (κ.hom.app N)) := by
  have hC {X Y : 𝓔} (f : X ⟶ Y) : C.map f = κ.inv.app X ≫ G.map (D.map f) ≫ κ.hom.app Y := by
    rw [← Functor.comp_map, κ.hom.naturality, Iso.inv_hom_id_app_assoc]
  have h₂ := Ψ.hom.naturality (κ.hom.app N)
  have h₃ := cG.hom.naturality (sqD.hom.app N)
  have h₄ := a.hom.naturality (X := (D.obj K, D.obj N)) (Prod.mkHom (D.map eK ≫ sν) (𝟙 _))
  dsimp at h₂ h₃ h₄
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h₄
  rw [hκc, hsq, hC f₁, hC f₂]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← sM.map_comp_assoc (κ.hom.app (TE.obj N)), Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, h₂]
  erw [← reassoc_of% h₃]
  rw [← G.map_comp_assoc (D.map f₂), ← G.map_comp_assoc, ← G.map_comp_assoc]
  simp only [Category.assoc]
  rw [hV, ← Category.assoc (D.map f₁), hδ]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hR, ← G.map_comp_assoc ((TB.map (D.map eK)).app (D.obj N)),
    ← NatTrans.comp_app, ← TB.map_comp, reassoc_of% h₄, ← CS.map_comp, ← CS.map_comp, hK]
  simp


/-- `CategoryTheory.twistComparison_assembly` for a twist comparison factored as `g ≫ h` followed
by a shifted map `τ` inside the square, and a tensor isomorphism `m` of `C` given by `κ`, the
tensor comparison `δK` of `D` and `a`. -/
theorem twistComparison_assembly'
    {D : 𝓔 ⥤ 𝓟} {G : 𝓟 ⥤ 𝓜} {C : 𝓔 ⥤ 𝓜} (κ : D ⋙ G ≅ C)
    {sE : 𝓔 ⥤ 𝓔} {sP : 𝓟 ⥤ 𝓟} {sM : 𝓜 ⥤ 𝓜}
    (cD : sE ⋙ D ≅ D ⋙ sP) (cG : sP ⋙ G ≅ G ⋙ sM) (cC : sE ⋙ C ≅ C ⋙ sM)
    {TE : 𝓔 ⥤ 𝓔} {TP : 𝓟 ⥤ 𝓟} {TM : 𝓜 ⥤ 𝓜}
    (sqD : TE ⋙ D ≅ D ⋙ TP) (sqG : TP ⋙ G ≅ G ⋙ TM) (sqC : TE ⋙ C ≅ C ⋙ TM)
    (TB : 𝓟 ⥤ 𝓟 ⥤ 𝓟) (CS : 𝓜 × 𝓜 ⥤ 𝓜)
    (a : uncurry.obj TB ⋙ G ≅ G.prod G ⋙ CS) {Mx : 𝓜} (Ψ : TM ⋙ sM ≅ (curry.obj CS).obj Mx)
    {K N X₂ A₀ A₁ A₂ A₃ : 𝓔} {Xp₂ : 𝓟}
    (f₁ : A₀ ⟶ A₁) (f₂ : A₁ ⟶ sE.obj (TE.obj N)) (g : A₁ ⟶ A₂) (h : A₂ ⟶ sE.obj A₃)
    (τ : A₃ ⟶ TE.obj N)
    (δK : D.obj A₀ ⟶ (TB.obj (D.obj K)).obj (D.obj N))
    (δX : D.obj A₁ ⟶ (TB.obj (D.obj X₂)).obj (D.obj N))
    (eK : K ⟶ X₂) (sν : D.obj X₂ ⟶ Xp₂) (sX : G.obj Xp₂ ⟶ Mx)
    (r : (TB.obj Xp₂).obj (D.obj N) ⟶ sP.obj (TP.obj (D.obj N)))
    (cK : C.obj K ⟶ Mx) (m : C.obj A₀ ⟶ CS.obj (C.obj K, C.obj N))
    (hκc : cC.hom.app (TE.obj N) = κ.inv.app (sE.obj (TE.obj N)) ≫
      G.map (cD.hom.app (TE.obj N)) ≫ cG.hom.app (D.obj (TE.obj N)) ≫ sM.map (κ.hom.app (TE.obj N)))
    (hsq : sqC.hom.app N = κ.inv.app (TE.obj N) ≫ G.map (sqD.hom.app N) ≫
      sqG.hom.app (D.obj N) ≫ TM.map (κ.hom.app N))
    (hV : D.map f₂ ≫ cD.hom.app (TE.obj N) ≫ sP.map (sqD.hom.app N) =
      δX ≫ (TB.map sν).app (D.obj N) ≫ r)
    (hR : G.map r ≫ cG.hom.app (TP.obj (D.obj N)) ≫ sM.map (sqG.hom.app (D.obj N)) ≫
        Ψ.hom.app (G.obj (D.obj N)) =
      a.hom.app (Xp₂, D.obj N) ≫ CS.map (Prod.mkHom sX (𝟙 _)))
    (hδ : D.map f₁ ≫ δX = δK ≫ (TB.map (D.map eK)).app (D.obj N))
    (hK : κ.hom.app K ≫ cK = G.map (D.map eK ≫ sν) ≫ sX)
    (hx : g ≫ h ≫ sE.map τ = f₂)
    (hm : m = κ.inv.app A₀ ≫ G.map δK ≫ a.hom.app (D.obj K, D.obj N) ≫
      CS.map (Prod.mkHom (κ.hom.app K) (κ.hom.app N))) :
    C.map (f₁ ≫ g ≫ h) ≫ cC.hom.app A₃ ≫ sM.map (C.map τ ≫ sqC.hom.app N) ≫
        Ψ.hom.app (C.obj N) =
      m ≫ CS.map (Prod.mkHom cK (𝟙 _)) := by
  have h₁ := cC.hom.naturality τ
  dsimp at h₁
  rw [Functor.map_comp, Functor.map_comp, sM.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% h₁, ← C.map_comp_assoc, ← C.map_comp_assoc, ← C.map_comp_assoc,
    Category.assoc, Category.assoc, hx, Functor.map_comp, Category.assoc,
    twistComparison_assembly κ cD cG cC sqD sqG sqC TB CS a Ψ f₁ f₂ δK δX eK sν sX r cK hκc hsq hV
      hR hδ hK, hm]
  simp only [Category.assoc, ← CS.map_comp, prod_comp, Category.comp_id]

/-- The components of an isomorphism `(R ⋙ s) ⋙ C ≅ C ⋙ P ⋙ s'` assembled from
`e : s ⋙ C ≅ C ⋙ s'` and `e' : R ⋙ C ≅ C ⋙ P` by whiskering and associators. -/
theorem Functor.associator_trans_isoWhiskerLeft_trans_isoWhiskerRight_hom_app (R s : 𝓔 ⥤ 𝓔)
    (C : 𝓔 ⥤ 𝓜) (s' P : 𝓜 ⥤ 𝓜) (e : s ⋙ C ≅ C ⋙ s') (e' : R ⋙ C ≅ C ⋙ P) (X : 𝓔) :
    (Functor.associator R s C ≪≫ isoWhiskerLeft R e ≪≫ (Functor.associator R C s').symm ≪≫
        isoWhiskerRight e' s' ≪≫ Functor.associator C P s').hom.app X =
      e.hom.app (R.obj X) ≫ s'.map (e'.hom.app X) := by
  simp

/-- `f = g ≫ h ≫ α⁻¹_Y` as soon as `f ≫ α_Y = g ≫ h`. -/
theorem eq_comp_comp_inv_app_of {F G : 𝓔 ⥤ 𝓜} (α : F ≅ G) {W : 𝓜} {Y : 𝓔} {Z : 𝓜}
    (f : W ⟶ F.obj Y) (g : W ⟶ Z) (h : Z ⟶ G.obj Y) (H : f ≫ α.hom.app Y = g ≫ h) :
    f = g ≫ h ≫ α.inv.app Y := by
  rw [← Category.assoc, ← H, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end CategoryTheory
