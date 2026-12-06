/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalReductionSingleSquare
import all WeilConjectures.AlgebraicGeometry.Diagonal.DiagonalDerivedReductionExists

/-! # Comparison of derived reductions along exact functors

Let `K`, `K'` be derived simultaneous reductions (`DiagonalDerivedReduction`) on abelian
categories `A`, `C`, and let `F : A ⥤ C`, `G : B ⥤ D` be exact functors with an isomorphism
`e : E ⋙ G ≅ F ⋙ E'` of the ordinary reductions. If both universal counits are invertible on a
class of good complexes which is preserved by `F` and resolves every complex, then the derived
reductions commute with `F` and `G`, compatibly with the counits.
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale

/-- Two derived reductions whose counits are invertible on a class of good complexes, preserved
by an exact functor `F` and resolving every complex, commute with `F` and termwise `G`: there is
a natural isomorphism `K.T ⋙ G ≅ F ⋙ K'.T` compatible with the universal counits and `e`. -/
theorem diagonalDerivedReduction_exists_comparison
    {A B C D : Type*}
    [Category A] [Abelian A] [Category B] [Abelian B]
    [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory C]
    [HasDerivedCategory (ℕᵒᵖ ⥤ B)] [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
    (l : ℕ) (L : A ⥤ B) (L' : C ⥤ D)
    (F : A ⥤ C) (G : B ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : DiagonalDerivedReduction l L) (K' : DiagonalDerivedReduction l L')
    (e : K.ordinary.E ⋙ (Functor.whiskeringRight ℕᵒᵖ B D).obj G ≅ F ⋙ K'.ordinary.E)
    (good : CochainComplex A ℤ → Prop) (good' : CochainComplex C ℤ → Prop)
    (res : ∀ X : CochainComplex A ℤ,
      ∃ (P : CochainComplex A ℤ) (p : P ⟶ X), good P ∧ QuasiIso p)
    (hK : ∀ P, good P → IsIso (K.ε.app P))
    (hK' : ∀ P, good' P → IsIso (K'.ε.app P))
    (hF : ∀ P, good P → good' ((F.mapHomologicalComplex (.up ℤ)).obj P)) :
    ∃ q : K.T ⋙ ((Functor.whiskeringRight ℕᵒᵖ B D).obj G).mapDerivedCategory ≅
      F.mapDerivedCategory ⋙ K'.T,
      ∀ P : CochainComplex A ℤ,
        let V := (Functor.whiskeringRight ℕᵒᵖ B D).obj G
        V.mapDerivedCategory.map (K.ε.app P) ≫
            V.mapDerivedCategoryFactors.hom.app
              ((K.ordinary.E.mapHomologicalComplex (.up ℤ)).obj P) ≫
            DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P) =
          q.hom.app (DerivedCategory.Q.obj P) ≫
            K'.T.map (F.mapDerivedCategoryFactors.hom.app P) ≫
            K'.ε.app ((F.mapHomologicalComplex (.up ℤ)).obj P) := by
  let V := (Functor.whiskeringRight ℕᵒᵖ B D).obj G
  let E'' : A ⥤ (ℕᵒᵖ ⥤ D) := F ⋙ K'.ordinary.E
  have hE' {X Y : CochainComplex C ℤ} (p : X ⟶ Y) (hp : QuasiIso p) (hX : good' X)
      (hY : good' Y) : QuasiIso ((K'.ordinary.E.mapHomologicalComplex (.up ℤ)).map p) := by
    have := hK' X hX
    have := hK' Y hY
    have hn := K'.ε.naturality p
    dsimp only [Functor.comp_map] at hn
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    have h : DerivedCategory.Q.map ((K'.ordinary.E.mapHomologicalComplex (.up ℤ)).map p) =
        inv (K'.ε.app X) ≫ K'.T.map (DerivedCategory.Q.map p) ≫ K'.ε.app Y := by
      rw [hn, IsIso.inv_hom_id_assoc]
    rw [h]
    infer_instance
  have inverts {X Y : CochainComplex A ℤ} (p : X ⟶ Y) (hp : QuasiIso p) (hX : good X)
      (hY : good Y) : QuasiIso ((E''.mapHomologicalComplex (.up ℤ)).map p) :=
    hE' ((F.mapHomologicalComplex (.up ℤ)).map p) inferInstance (hF X hX) (hF Y hY)
  obtain ⟨T, β, huniv, -, -, hβ⟩ := cochainDerivedFullExists E'' good res inverts
  let τ : DerivedCategory.Q ⋙ (K.T ⋙ V.mapDerivedCategory) ⟶
      E''.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight K.ε V.mapDerivedCategory ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (K.ordinary.E.mapHomologicalComplex (.up ℤ))
        V.mapDerivedCategoryFactors.hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)).hom DerivedCategory.Q
  let γ : DerivedCategory.Q ⋙ (F.mapDerivedCategory ⋙ K'.T) ⟶
      E''.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight F.mapDerivedCategoryFactors.hom K'.T ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (F.mapHomologicalComplex (.up ℤ)) K'.ε ≫
      (Functor.associator _ _ _).inv
  have hτ (P : CochainComplex A ℤ) : τ.app P =
      V.mapDerivedCategory.map (K.ε.app P) ≫
        V.mapDerivedCategoryFactors.hom.app
          ((K.ordinary.E.mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P) := by
    simp only [τ, NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp]
  have hγ (P : CochainComplex A ℤ) : γ.app P =
      K'.T.map (F.mapDerivedCategoryFactors.hom.app P) ≫
        K'.ε.app ((F.mapHomologicalComplex (.up ℤ)).obj P) := by
    simp only [γ, NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id]
  let q₀ := T.leftDerivedLift β (HomologicalComplex.quasiIso A (.up ℤ)) _ τ
  let δ := T.leftDerivedLift β (HomologicalComplex.quasiIso A (.up ℤ)) _ γ
  have hq₀ (P : CochainComplex A ℤ) : q₀.app (DerivedCategory.Q.obj P) ≫ β.app P = τ.app P :=
    Functor.leftDerived_fac_app _ _ _ _ _ _
  have hδ (P : CochainComplex A ℤ) : δ.app (DerivedCategory.Q.obj P) ≫ β.app P = γ.app P :=
    Functor.leftDerived_fac_app _ _ _ _ _ _
  have isIso_of_good {G₁ : DerivedCategory A ⥤ DerivedCategory (ℕᵒᵖ ⥤ D)} (θ : G₁ ⟶ T)
      (h : ∀ P, good P → IsIso (θ.app (DerivedCategory.Q.obj P))) : IsIso θ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    obtain ⟨P, p, hP, hp⟩ := res (DerivedCategory.Q.objPreimage X)
    let := hp
    let w : DerivedCategory.Q.obj P ≅ X :=
      asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X
    have := h P hP
    have hw := θ.naturality w.hom
    have : θ.app X = G₁.map w.inv ≫ θ.app (DerivedCategory.Q.obj P) ≫ T.map w.hom := by
      rw [← hw, ← G₁.map_comp_assoc, w.inv_hom_id, G₁.map_id, Category.id_comp]
    rw [this]
    infer_instance
  have hq₀iso : IsIso q₀ := by
    refine isIso_of_good q₀ fun P hP ↦ ?_
    have := hβ P hP
    have := hK P hP
    have h : q₀.app (DerivedCategory.Q.obj P) = τ.app P ≫ inv (β.app P) := by
      rw [← hq₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h, hτ]
    infer_instance
  have hδiso : IsIso δ := by
    refine isIso_of_good δ fun P hP ↦ ?_
    have := hβ P hP
    have := hK' _ (hF P hP)
    have h : δ.app (DerivedCategory.Q.obj P) = γ.app P ≫ inv (β.app P) := by
      rw [← hδ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h, hγ]
    infer_instance
  refine ⟨asIso q₀ ≪≫ (asIso δ).symm, fun P ↦ ?_⟩
  dsimp only
  rw [← hτ, ← hγ, ← hq₀, ← hδ]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, NatTrans.comp_app,
    Category.assoc, NatIso.isIso_inv_app, IsIso.inv_hom_id_assoc]

end AlgebraicGeometry.ProEtale
