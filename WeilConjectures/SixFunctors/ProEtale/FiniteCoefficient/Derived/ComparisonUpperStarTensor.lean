/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStarUnit

/-!
# The commutation of `ν^*` with the pullbacks and the tensor products

For a morphism of schemes `g : Z ⟶ Y`, the commutation `g^*_{proét} ν_Y^* ≅ ν_Z^* g^*_{ét}` of the
comparison pullbacks with the pullbacks (`ProEtale.comparisonUpperStarUpperStarIso`) is compatible
with the comparison maps `δ` of the oplax monoidal pullbacks
(`ProEtale.comparisonUpperStarUpperStarIso_hom_app_tensor_comp_δ`). It is the conjugate of the
identity `ν_{Y,*} g_*^{proét} = g_*^{ét} ν_{Z,*}`, which is a monoidal natural transformation of
the lax monoidal composite pushforwards (`ProEtale.isMonoidal_lowerStarComparisonLowerStarIso_inv`).
-/

@[expose] public section

universe u' u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C : Type*} [Category C] {D : Type*} [Category D] {D' : Type*} [Category D']
  {E : Type*} [Category E] (A : Type*) [Category A] [MonoidalCategory A] [BraidedCategory A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (K' : GrothendieckTopology D')
  (L : GrothendieckTopology E)
  [(J.W (A := A)).IsMonoidal] [HasWeakSheafify J A] [(K.W (A := A)).IsMonoidal]
  [HasWeakSheafify K A] [(K'.W (A := A)).IsMonoidal] [HasWeakSheafify K' A]
  [(L.W (A := A)).IsMonoidal] [HasWeakSheafify L A]
  {F : C ⥤ D} {G : D ⥤ E} {F' : C ⥤ D'} {G' : D' ⥤ E} [hF : F.IsContinuous J K]
  [hG : G.IsContinuous K L] [hF' : F'.IsContinuous J K'] [hG' : G'.IsContinuous K' L]

attribute [local instance] Sheaf.monoidalCategory

/-- For continuous functors with `e : F ⋙ G ≅ F' ⋙ G'`, the identification
`G_* ⋙ F_* ≅ G'_* ⋙ F'_*` of the composite pushforwards of sheaves induced by `e` is a monoidal
natural transformation of the lax monoidal composite pushforwards. -/
lemma isMonoidal_sheafPushforwardContinuousComp_trans_hom (e : F ⋙ G ≅ F' ⋙ G') :
    letI := isContinuous_comp F G J K L
    letI := isContinuous_comp F' G' J K' L
    NatTrans.IsMonoidal (sheafPushforwardContinuousComp F G A J K L ≪≫
      sheafPushforwardContinuousIso e A J L ≪≫
        (sheafPushforwardContinuousComp F' G' A J K' L).symm).hom := by
  let := isContinuous_comp F G J K L
  let := isContinuous_comp F' G' J K' L
  have hr : sheafPushforwardContinuousNatTrans (𝟙 (F' ⋙ G')) A J L = 𝟙 _ := by
    ext; simp; rfl
  have h : sheafPushforwardContinuousComp F G A J K L ≪≫ sheafPushforwardContinuousIso e A J L ≪≫
      (sheafPushforwardContinuousComp F' G' A J K' L).symm =
      sheafPushforwardContinuousComp' e A J K L ≪≫
        (sheafPushforwardContinuousComp' (Iso.refl (F' ⋙ G')) A J K' L).symm := by
    ext : 1
    simp [sheafPushforwardContinuousComp', hr]
  rw [h, Iso.trans_hom, Iso.symm_hom]
  infer_instance

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [SymmetricCategory A] [MonoidalClosed A] {Z Y : Scheme.{u}} (g : Z ⟶ Y)

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory

/-- The identity `ν_{Y,*} g_*^{proét} = g_*^{ét} ν_{Z,*}` is a monoidal natural transformation of
the lax monoidal composite pushforwards. -/
instance isMonoidal_lowerStarComparisonLowerStarIso_hom :
    NatTrans.IsMonoidal (lowerStarComparisonLowerStarIso A g).hom := by
  rw [← lowerStarCompComparisonLowerStarIso_eq]
  have := ProEt.isContinuous_overPullback g
  have := isContinuous_toProEt Z
  have := isContinuous_toProEt Y
  exact Functor.isMonoidal_sheafPushforwardContinuousComp_trans_hom (C := Y.Etale)
    (D := Y.ProEt) (D' := Z.Etale) (E := Z.ProEt) A Y.smallEtaleTopology (ProEt.topology Y)
    Z.smallEtaleTopology (ProEt.topology Z) (hF' := Etale.isContinuous_overPullback g)
    (toProEtCompOverPullbackIso g)

/-- **`ν^*` commutes with the pullbacks compatibly with the tensor products**: the commutation
`g^*_{proét} ν_Y^* ≅ ν_Z^* g^*_{ét}` is compatible with the comparison maps `δ` of the oplax
monoidal composites `ν^* ⋙ g^*` and `g^* ⋙ ν^*`. -/
lemma comparisonUpperStarUpperStarIso_hom_app_tensor_comp_δ
    (M N : Sheaf Y.smallEtaleTopology A) :
    (comparisonUpperStarUpperStarIso A g).hom.app (M ⊗ N) ≫
        (comparisonUpperStar A Z).map (δ (Etale.upperStar A g) M N) ≫
        δ (comparisonUpperStar A Z) _ _ =
      (ProEtale.upperStar A g).map (δ (comparisonUpperStar A Y) M N) ≫
        δ (ProEtale.upperStar A g) _ _ ≫
        ((comparisonUpperStarUpperStarIso A g).hom.app M ⊗ₘ
          (comparisonUpperStarUpperStarIso A g).hom.app N) := by
  have h := conjugateEquiv_symm_app_tensor_comp_δ
    ((Etale.upperStarLowerStarAdjunction A g).comp (comparisonAdjunction A Z))
    ((comparisonAdjunction A Y).comp (ProEtale.upperStarLowerStarAdjunction A g))
    (lowerStarComparisonLowerStarIso A g).inv M N
  simp only [Functor.OplaxMonoidal.comp_δ, Category.assoc] at h
  exact h

end AlgebraicGeometry.ProEtale
