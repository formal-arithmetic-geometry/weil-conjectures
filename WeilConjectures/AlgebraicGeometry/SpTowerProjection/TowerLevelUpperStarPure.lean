/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Monoidal
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.SectionsMonoidal
public import WeilConjectures.AlgebraicGeometry.ProEtaleInverseImage

/-!
# The tensor comparison of the pro-étale pullback on pure tensors

For a morphism `g : Z ⟶ Y` of schemes, the oplax tensor comparison
`δ : g^*(P ⊗ Q) ⟶ g^*P ⊗ g^*Q` of the pullback of pro-étale sheaves sends the image under the
unit of `g^* ⊣ g_*` of a pure tensor `x ⊗ y` to the pure tensor of the images of `x` and `y`.
-/

@[expose] public section

universe u' u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Opposite Limits

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [BraidedCategory A]
  {Z Y : Scheme.{u}} (g : Z ⟶ Y)
  [((Scheme.ProEt.topology Y).W (A := A)).IsMonoidal]
  [((Scheme.ProEt.topology Z).W (A := A)).IsMonoidal]

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory

/-- The tensor comparison of the lax monoidal pushforward `g_*`, on sections over `V`, is that
of the sheaves on the base change of `V`. -/
@[reassoc]
lemma μ_sheafToPresheaf_app_comp_μ_lowerStar_app_of_monoidal (V : Y.ProEtᵒᵖ)
    (F G : Sheaf (Scheme.ProEt.topology Z) A) :
    (μ (sheafToPresheaf (Scheme.ProEt.topology Y) A) ((g)_*[A].obj F)
        ((g)_*[A].obj G)).app V ≫ (μ (g)_*[A] F G).hom.app V =
      (μ (sheafToPresheaf (Scheme.ProEt.topology Z) A) F G).app
        (op ((proEtaleBaseChange g).obj V.unop)) := by
  have h := NatTrans.IsMonoidal.tensor
    (τ := (Functor.sheafPullbackConstruction.sheafToPresheafCompWhiskeringLeftIsoPushforward
      (proEtaleBaseChange g) A
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology Z)).hom) F G
  simp only [Functor.sheafToPresheafCompWhiskeringLeftIsoPushforward_hom_app,
    Functor.LaxMonoidal.comp_μ] at h
  erw [id_tensorHom_id, Category.id_comp, Category.comp_id] at h
  have hV := congr_app h V
  refine Eq.trans ?_ hV.symm
  erw [Category.id_comp]
  rfl

/-- The unit of `g^* ⊣ g_*` at a tensor product followed by the tensor comparison `δ` of the
pullback, on sections over `V`. -/
@[reassoc]
lemma μ_app_comp_unit_app_tensor_comp_δ_app (P Q : Sheaf (ProEt.topology Y) A) (V : Y.ProEt) :
    (μ (sheafToPresheaf (ProEt.topology Y) A) P Q).app (op V) ≫
        ((upperStarLowerStarAdjunction A g).unit.app (P ⊗ Q)).hom.app (op V) ≫
        (δ (g)^*[A] P Q).hom.app
          (op ((proEtaleBaseChange g).obj V)) =
      (((upperStarLowerStarAdjunction A g).unit.app P).hom.app (op V) ⊗ₘ
          ((upperStarLowerStarAdjunction A g).unit.app Q).hom.app (op V)) ≫
        (μ (sheafToPresheaf (ProEt.topology Z) A) ((g)^*[A].obj P)
          ((g)^*[A].obj Q)).app (op ((proEtaleBaseChange g).obj V)) := by
  have h := (upperStarLowerStarAdjunction A g).unit_app_tensor_comp_map_δ P Q
  have h₂ := congr_app (μ_natural (sheafToPresheaf (ProEt.topology Y) A)
    ((upperStarLowerStarAdjunction A g).unit.app P)
    ((upperStarLowerStarAdjunction A g).unit.app Q)) (op V)
  have h₃ := congr_app (congrArg (sheafToPresheaf (ProEt.topology Y) A).map h) (op V)
  simp only [Functor.map_comp, NatTrans.comp_app] at h₂ h₃
  have h₄ := μ_sheafToPresheaf_app_comp_μ_lowerStar_app_of_monoidal A g (op V) ((g)^*[A].obj P)
    ((g)^*[A].obj Q)
  calc _ = (μ (sheafToPresheaf (ProEt.topology Y) A) P Q).app (op V) ≫
        ((sheafToPresheaf (ProEt.topology Y) A).map
          ((upperStarLowerStarAdjunction A g).unit.app (P ⊗ Q))).app (op V) ≫
        ((sheafToPresheaf (ProEt.topology Y) A).map ((g)_*[A].map (δ (g)^*[A] P Q))).app (op V) :=
        rfl
    _ = ((μ (sheafToPresheaf (ProEt.topology Y) A) P Q).app (op V) ≫
        ((sheafToPresheaf (ProEt.topology Y) A).map
          ((upperStarLowerStarAdjunction A g).unit.app P ⊗ₘ
            (upperStarLowerStarAdjunction A g).unit.app Q)).app (op V)) ≫
        ((sheafToPresheaf (ProEt.topology Y) A).map
          (μ (g)_*[A] ((g)^*[A].obj P) ((g)^*[A].obj Q))).app (op V) := by
        rw [h₃, Category.assoc]
    _ = _ := by
        erw [← h₂, Category.assoc, h₄]
        rfl


/-- A commuting square `a ≫ b ≫ c = (f ⊗ₘ g) ≫ d` of modules, evaluated on a pure tensor. -/
lemma _root_.ModuleCat.MonoidalCategory.comp_apply_tmul_of_comp_eq {R : Type*} [CommRing R]
    {M N M' N' T U W : ModuleCat R} {a : M ⊗ N ⟶ T} {b : T ⟶ U} {c : U ⟶ W}
    {f : M ⟶ M'} {g : N ⟶ N'} {d : M' ⊗ N' ⟶ W} (h : a ≫ b ≫ c = (f ⊗ₘ g) ≫ d)
    (x : M) (y : N) : c (b (a (x ⊗ₜ y))) = d (f x ⊗ₜ g y) := by
  rw [← ModuleCat.MonoidalCategory.tensorHom_tmul, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h]

/-- **The tensor comparison of the pullback on pure tensors.** For sheaves of modules, the
comparison `δ : g^*(P ⊗ Q) ⟶ g^*P ⊗ g^*Q` sends the image of a pure tensor `x ⊗ y` under the
unit of `g^* ⊣ g_*` to the pure tensor of the images of `x` and `y`. -/
lemma upperStar_δ_unit_tmul (R : Type u) [CommRing R]
    [((Scheme.ProEt.topology Y).W (A := ModuleCat.{u + 1} (ULift.{u + 1} R))).IsMonoidal]
    [((Scheme.ProEt.topology Z).W (A := ModuleCat.{u + 1} (ULift.{u + 1} R))).IsMonoidal]
    (P Q : Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} R))) (V : Y.ProEt)
    (x : P.obj.obj (op V)) (y : Q.obj.obj (op V)) :
    (δ (g)^*[ModuleCat.{u + 1} (ULift.{u + 1} R)] P Q).hom.app
        (op ((proEtaleBaseChange g).obj V))
      (((upperStarLowerStarAdjunction _ g).unit.app (P ⊗ Q)).hom.app (op V)
        ((μ (sheafToPresheaf (ProEt.topology Y) _) P Q).app (op V) (x ⊗ₜ y))) =
    (μ (sheafToPresheaf (ProEt.topology Z) _) ((g)^*[_].obj P) ((g)^*[_].obj Q)).app
        (op ((proEtaleBaseChange g).obj V))
      (((upperStarLowerStarAdjunction _ g).unit.app P).hom.app (op V) x ⊗ₜ
        ((upperStarLowerStarAdjunction _ g).unit.app Q).hom.app (op V) y) := by
  exact ModuleCat.MonoidalCategory.comp_apply_tmul_of_comp_eq
    (μ_app_comp_unit_app_tensor_comp_δ_app (ModuleCat.{u + 1} (ULift.{u + 1} R)) g P Q V) x y

end AlgebraicGeometry.ProEtale
