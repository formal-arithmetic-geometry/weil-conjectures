/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.Comparison.Monoidal
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStarCoherence

/-!
# The commutation of `ν^*` with the pullbacks and the unit comparisons

For a morphism of schemes `g : Z ⟶ Y`, the commutation `g^*_{proét} ν_Y^* ≅ ν_Z^* g^*_{ét}` of the
comparison pullbacks with the pullbacks (`ProEtale.comparisonUpperStarUpperStarIso`) is compatible
with the unit comparisons of the oplax monoidal pullbacks
(`ProEtale.comparisonUpperStarUpperStarIso_hom_app_unit_comp_η`). It is the conjugate of the
identity `ν_{Y,*} g_*^{proét} = g_*^{ét} ν_{Z,*}`, which is compatible with the units of the lax
monoidal pushforwards (`ProEtale.ε_comp_lowerStarComparisonLowerStarIso_hom_app`), so this follows
from `CategoryTheory.conjugateEquiv_symm_app_unit_comp_η_of_ε`, the version of
`CategoryTheory.conjugateEquiv_symm_app_unit_comp_η` asking only the compatibility with the units.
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
`G_* ⋙ F_* ≅ G'_* ⋙ F'_*` of the composite pushforwards of sheaves induced by `e` is compatible
with the units of the lax monoidal composite pushforwards. -/
lemma ε_comp_sheafPushforwardContinuousComp_trans_hom_app (e : F ⋙ G ≅ F' ⋙ G') :
    letI := isContinuous_comp F G J K L
    letI := isContinuous_comp F' G' J K' L
    ε (G.sheafPushforwardContinuous A K L ⋙ F.sheafPushforwardContinuous A J K) ≫
        (sheafPushforwardContinuousComp F G A J K L ≪≫ sheafPushforwardContinuousIso e A J L ≪≫
          (sheafPushforwardContinuousComp F' G' A J K' L).symm).hom.app (𝟙_ _) =
      ε (G'.sheafPushforwardContinuous A K' L ⋙ F'.sheafPushforwardContinuous A J K') := by
  let := isContinuous_comp F G J K L
  let := isContinuous_comp F' G' J K' L
  have h₁ := ε_sheafPushforwardContinuous_of_iso_comp A J K L e
  have h₂ := ε_sheafPushforwardContinuous_of_iso_comp A J K' L (Iso.refl (F' ⋙ G'))
  have hr : (sheafPushforwardContinuousIso (Iso.refl (F' ⋙ G')) A J L).hom = 𝟙 _ := by
    ext; simp; rfl
  rw [comp_ε, comp_ε]
  simp only [sheafPushforwardContinuousComp', Iso.trans_hom, NatTrans.comp_app, hr,
    Category.comp_id] at h₁ h₂
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% h₁.symm, h₂]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]

end CategoryTheory.Functor

namespace CategoryTheory

open Adjunction

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  [L₁.OplaxMonoidal] [L₂.OplaxMonoidal] [R₁.LaxMonoidal] [R₂.LaxMonoidal]
  [adj₁.IsMonoidal] [adj₂.IsMonoidal]

/-- The conjugate `(conjugateEquiv adj₁ adj₂).symm e : L₂ ⟶ L₁` of a natural transformation
`e : R₁ ⟶ R₂` compatible with the units of the lax monoidal right adjoints is compatible with the
units of the oplax monoidal left adjoints. Unlike `conjugateEquiv_symm_app_unit_comp_η`, `e` need
not be monoidal. -/
lemma conjugateEquiv_symm_app_unit_comp_η_of_ε (e : R₁ ⟶ R₂)
    (he : ε R₁ ≫ e.app (𝟙_ D) = ε R₂) :
    ((conjugateEquiv adj₁ adj₂).symm e).app (𝟙_ C) ≫ η L₁ = η L₂ := by
  apply (adj₂.homEquiv _ _).injective
  rw [homEquiv_unit, homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv_symm, Category.assoc, ← e.naturality,
    unit_app_unit_comp_map_η_assoc, he, unit_app_unit_comp_map_η]



end CategoryTheory

namespace AlgebraicGeometry.ProEtale

open Scheme

section Underived

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [SymmetricCategory A] [MonoidalClosed A] {Z Y : Scheme.{u}} (g : Z ⟶ Y)

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory

/-- The identity `ν_{Y,*} g_*^{proét} = g_*^{ét} ν_{Z,*}` is compatible with the units of the lax
monoidal composite pushforwards. -/
lemma ε_comp_lowerStarComparisonLowerStarIso_hom_app :
    ε (ProEtale.lowerStar A g ⋙ comparisonLowerStar A Y) ≫
        (lowerStarComparisonLowerStarIso A g).hom.app _ =
      ε (comparisonLowerStar A Z ⋙ Etale.lowerStar A g) := by
  rw [← lowerStarCompComparisonLowerStarIso_eq]
  have := ProEt.isContinuous_overPullback g
  have := isContinuous_toProEt Z
  have := isContinuous_toProEt Y
  exact Functor.ε_comp_sheafPushforwardContinuousComp_trans_hom_app (C := Y.Etale)
    (D := Y.ProEt) (D' := Z.Etale) (E := Z.ProEt) A Y.smallEtaleTopology (ProEt.topology Y)
    Z.smallEtaleTopology (ProEt.topology Z) (hF' := Etale.isContinuous_overPullback g)
    (toProEtCompOverPullbackIso g)

/-- **`ν^*` commutes with the pullbacks compatibly with the units**: the commutation
`g^*_{proét} ν_Y^* ≅ ν_Z^* g^*_{ét}` carries the composite `g^*(ν^* Λ) ⟶ g^* Λ ⟶ Λ` of the unit
comparisons to `ν^*(g^* Λ) ⟶ ν^* Λ ⟶ Λ`. -/
lemma comparisonUpperStarUpperStarIso_hom_app_unit_comp_η :
    (comparisonUpperStarUpperStarIso A g).hom.app (𝟙_ _) ≫
        (comparisonUpperStar A Z).map (η (Etale.upperStar A g)) ≫ η (comparisonUpperStar A Z) =
      (ProEtale.upperStar A g).map (η (comparisonUpperStar A Y)) ≫
        η (ProEtale.upperStar A g) := by
  have h := conjugateEquiv_symm_app_unit_comp_η_of_ε
    ((Etale.upperStarLowerStarAdjunction A g).comp (comparisonAdjunction A Z))
    ((comparisonAdjunction A Y).comp (ProEtale.upperStarLowerStarAdjunction A g))
    (lowerStarComparisonLowerStarIso A g).inv (by
      rw [← ε_comp_lowerStarComparisonLowerStarIso_hom_app, Category.assoc,
        Iso.hom_inv_id_app, Category.comp_id])
  simp only [Functor.OplaxMonoidal.comp_η] at h
  exact h

end Underived

end AlgebraicGeometry.ProEtale
