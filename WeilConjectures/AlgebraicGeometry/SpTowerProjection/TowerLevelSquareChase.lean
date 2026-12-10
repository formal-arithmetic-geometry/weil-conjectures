/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelDerivedPullback
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorIso
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersPullback

/-!
# Diagram chases for the compatibility of the realization square

The pullback of a realization representative is a realization representative
(`realizationRepresentatives_upperStar`), and abstract diagram chases used to compare the two
sides of the compatibility of the realization square `realizationPullbackSquare` with the tensor
comparisons.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme WeilConjectures.SemilinearSections

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The pullback of a realization representative is a realization representative, as soon as the
constant-ring pullback preserves K-flat complexes with flat terms. -/
theorem realizationRepresentatives_upperStar
    (hk : ∀ P : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology Y)
        (proEtaleConstantRing Y A)) ℤ,
      CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
        (J := ProEt.topology Y) (R := proEtaleConstantRing Y A) P →
      flatTerms.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A) P →
      CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
        (J := ProEt.topology X) (R := proEtaleConstantRing X A)
        (((proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ)).obj P))
    {P : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} A))) ℤ}
    (hP : realizationRepresentatives Y A P) :
    realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj P) := by
  have e : ((proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ)).obj
      (((finiteCoefficientIntrinsicRealization Y A).mapHomologicalComplex (.up ℤ)).obj P) ≅
      ((finiteCoefficientIntrinsicRealization X A).mapHomologicalComplex (.up ℤ)).obj
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
          (.up ℤ)).obj P) :=
    (NatIso.mapHomologicalComplex (pullbackRealizationIso A f) (.up ℤ)).app P
  have h1 := hk _ hP.1 hP.2
  have h2 : flatTerms.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A)
      (((proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ)).obj
        (((finiteCoefficientIntrinsicRealization Y A).mapHomologicalComplex (.up ℤ)).obj P)) :=
    fun n ↦ isFlatOnSite_constantRingPullback A f _ (hP.2 n)
  exact ⟨isKFlatIndependentCoefficients_of_iso e h1, flatTerms_of_iso e h2⟩


section Chase

variable {D : Type*} [Category* D]

/-- Functoriality of a functor on a product category on composites of pairs. -/
theorem prod_map_mkHom_comp₃ {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] (F : C₁ × C₂ ⥤ D)
    {a₁ b₁ c₁ d₁ : C₁} {a₂ b₂ c₂ d₂ : C₂} (f₁ : a₁ ⟶ b₁) (g₁ : b₁ ⟶ c₁) (h₁ : c₁ ⟶ d₁)
    (f₂ : a₂ ⟶ b₂) (g₂ : b₂ ⟶ c₂) (h₂ : c₂ ⟶ d₂) :
    F.map (Prod.mkHom f₁ f₂) ≫ F.map (Prod.mkHom g₁ g₂) ≫ F.map (Prod.mkHom h₁ h₂) =
      F.map (Prod.mkHom (f₁ ≫ g₁ ≫ h₁) (f₂ ≫ g₂ ≫ h₂)) := by
  rw [← F.map_comp, ← F.map_comp]
  rfl

/-- A morphism of a curried bifunctor on a pair of morphisms. -/
theorem curry_map_app_comp_map {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (F : C₁ × C₂ ⥤ D) {a₁ b₁ : C₁} {a₂ b₂ : C₂} (f₁ : a₁ ⟶ b₁) (f₂ : a₂ ⟶ b₂) :
    ((Functor.curry.obj F).map f₁).app a₂ ≫ ((Functor.curry.obj F).obj b₁).map f₂ =
      F.map (Prod.mkHom f₁ f₂) := by
  rw [Functor.curry_obj_map_app, Functor.curry_obj_obj_map, ← F.map_comp]
  congr 1
  ext <;> simp

/-- The left-hand diagram chase of the compatibility of the realization square. -/
theorem realization_chase_left {s t₁ t₂ t₃ t₄ t₅ t₆ u₁ u₂ v₁ v₂ w : D}
    (Nφ : s ⟶ t₁) (mX₁ : t₁ ⟶ t₂) (Ne : t₂ ⟶ t₃) (Fc : t₃ ⟶ t₄) (Ti : t₄ ⟶ t₅) (Qt : t₅ ⟶ t₆)
    (NTe NTe' : t₁ ⟶ u₁) (mX₂ : u₁ ⟶ t₃) (Nμ : u₁ ⟶ u₂) (Nρ : u₂ ⟶ u₁) (facT : u₂ ⟶ t₆)
    (NLμ : s ⟶ v₁) (Nε : v₁ ⟶ v₂) (NQδ : v₂ ⟶ u₂) (facU : v₂ ⟶ w) (QFδ : w ⟶ t₆)
    (h₁ : NTe' ≫ mX₂ = mX₁ ≫ Ne) (h₁' : NTe = NTe') (hρ : Nμ ≫ Nρ = 𝟙 u₁)
    (h₂ : Nρ ≫ mX₂ ≫ Fc ≫ Ti ≫ Qt = facT)
    (h₃ : Nφ ≫ NTe ≫ Nμ = NLμ ≫ Nε ≫ NQδ) (h₄ : NQδ ≫ facT = facU ≫ QFδ) :
    Nφ ≫ mX₁ ≫ Ne ≫ Fc ≫ Ti ≫ Qt = NLμ ≫ Nε ≫ facU ≫ QFδ := by
  rw [← reassoc_of% h₁, ← h₁', ← h₄, ← h₂, ← reassoc_of% h₃, reassoc_of% hρ]

/-- The right-hand diagram chase of the compatibility of the realization square. -/
theorem realization_chase_right {s a₁ a₂ a₃ t₂ t₃ t₄ t₅ t₆ b₁ b₂ b₃ c₁ c₂ c₃ c₄ c₅ c₆ v₁
      v₂ w : D}
    (αi : s ⟶ a₁) (pmY : a₁ ⟶ a₂) (μ₁ : a₂ ⟶ a₃) (Tα : a₃ ⟶ t₂) (Ne : t₂ ⟶ t₃) (Fc : t₃ ⟶ t₄)
    (Ti : t₄ ⟶ t₅) (Qt : t₅ ⟶ t₆)
    (Tf : a₃ ⟶ b₁) (Tp : b₁ ⟶ b₂) (Ta : b₂ ⟶ t₄) (pCS : a₂ ⟶ c₁) (μ₂ : c₁ ⟶ b₁)
    (Ti' : b₂ ⟶ b₃) (Qc : b₃ ⟶ c₂) (pTB : c₁ ⟶ c₃) (pfacT : c₃ ⟶ c₂) (QTot : b₃ ⟶ t₅)
    (Qpt : c₂ ⟶ c₄) (Qan : c₄ ⟶ w) (QFδ : w ⟶ t₆) (pQt : c₃ ⟶ c₅) (pfacF : c₅ ⟶ c₄)
    (pNμ : a₁ ⟶ c₆) (pfacY : c₆ ⟶ c₅) (NLμ : s ⟶ v₁) (αi' : v₁ ⟶ c₆) (Nε : v₁ ⟶ v₂)
    (facU : v₂ ⟶ w)
    (h₅ : Tα ≫ Ne ≫ Fc = Tf ≫ Tp ≫ Ta) (h₆ : μ₁ ≫ Tf = pCS ≫ μ₂)
    (h₇ : μ₂ ≫ Tp ≫ Ti' ≫ Qc = pTB ≫ pfacT) (h₈ : Ta ≫ Ti = Ti' ≫ QTot)
    (h₉ : QTot ≫ Qt = Qc ≫ Qpt ≫ Qan ≫ QFδ) (h₁₀ : pfacT ≫ Qpt = pQt ≫ pfacF)
    (pNρ : c₆ ⟶ a₁) (hρ : pNμ ≫ pNρ = 𝟙 a₁) (h₁₁ : pNρ ≫ pmY ≫ pCS ≫ pTB ≫ pQt = pfacY)
    (h₁₂ : αi ≫ pNμ = NLμ ≫ αi') (h₁₃ : αi' ≫ pfacY ≫ pfacF ≫ Qan = Nε ≫ facU) :
    αi ≫ pmY ≫ μ₁ ≫ Tα ≫ Ne ≫ Fc ≫ Ti ≫ Qt = NLμ ≫ Nε ≫ facU ≫ QFδ := by
  replace h₁₁ : pmY ≫ pCS ≫ pTB ≫ pQt = pNμ ≫ pfacY := by rw [← h₁₁, reassoc_of% hρ]
  rw [reassoc_of% h₅, reassoc_of% h₆, reassoc_of% h₈, h₉, reassoc_of% h₇, reassoc_of% h₁₀,
    reassoc_of% h₁₁, reassoc_of% h₁₂, reassoc_of% h₁₃]

/-- The core of the right-hand diagram chase of the compatibility of the realization square. -/
theorem realization_chase_core {a₂ a₃ t₂ t₃ t₄ t₅ t₆ b₁ b₂ b₃ c₁ c₂ c₃ c₄ w : D}
    (μ₁ : a₂ ⟶ a₃) (Tα : a₃ ⟶ t₂) (Ne : t₂ ⟶ t₃) (Fc : t₃ ⟶ t₄) (Ti : t₄ ⟶ t₅) (Qt : t₅ ⟶ t₆)
    (Tf : a₃ ⟶ b₁) (Tp : b₁ ⟶ b₂) (Ta : b₂ ⟶ t₄) (pCS : a₂ ⟶ c₁) (μ₂ : c₁ ⟶ b₁)
    (Ti' : b₂ ⟶ b₃) (Qc : b₃ ⟶ c₂) (pTB : c₁ ⟶ c₃) (pfacT : c₃ ⟶ c₂) (QTot : b₃ ⟶ t₅)
    (Qpt : c₂ ⟶ c₄) (Qan : c₄ ⟶ w) (QFδ : w ⟶ t₆)
    (h₅ : Tα ≫ Ne ≫ Fc = Tf ≫ Tp ≫ Ta) (h₆ : μ₁ ≫ Tf = pCS ≫ μ₂)
    (h₇ : μ₂ ≫ Tp ≫ Ti' ≫ Qc = pTB ≫ pfacT) (h₈ : Ta ≫ Ti = Ti' ≫ QTot)
    (h₉ : QTot ≫ Qt = Qc ≫ Qpt ≫ Qan ≫ QFδ) :
    μ₁ ≫ Tα ≫ Ne ≫ Fc ≫ Ti ≫ Qt = pCS ≫ pTB ≫ pfacT ≫ Qpt ≫ Qan ≫ QFδ := by
  rw [reassoc_of% h₅, reassoc_of% h₆, reassoc_of% h₈, h₉, reassoc_of% h₇]

/-- The rest of the right-hand diagram chase of the compatibility of the realization square. -/
theorem realization_chase_rest {s a₁ a₂ t₆ c₁ c₂ c₃ c₄ c₅ c₆ v₁ v₂ w : D}
    (αi : s ⟶ a₁) (pmY : a₁ ⟶ a₂) (K : a₂ ⟶ t₆) (pCS : a₂ ⟶ c₁) (pTB : c₁ ⟶ c₃)
    (pfacT : c₃ ⟶ c₂) (Qpt : c₂ ⟶ c₄) (Qan : c₄ ⟶ w) (QFδ : w ⟶ t₆) (pQt : c₃ ⟶ c₅)
    (pfacF : c₅ ⟶ c₄) (pNμ : a₁ ⟶ c₆) (pfacY : c₆ ⟶ c₅) (NLμ : s ⟶ v₁) (αi' : v₁ ⟶ c₆)
    (Nε : v₁ ⟶ v₂) (facU : v₂ ⟶ w)
    (hK : K = pCS ≫ pTB ≫ pfacT ≫ Qpt ≫ Qan ≫ QFδ) (h₁₀ : pfacT ≫ Qpt = pQt ≫ pfacF)
    (pNρ : c₆ ⟶ a₁) (hρ : pNμ ≫ pNρ = 𝟙 a₁) (h₁₁ : pNρ ≫ pmY ≫ pCS ≫ pTB ≫ pQt = pfacY)
    (h₁₂ : αi ≫ pNμ = NLμ ≫ αi') (h₁₃ : αi' ≫ pfacY ≫ pfacF ≫ Qan = Nε ≫ facU) :
    αi ≫ pmY ≫ K = NLμ ≫ Nε ≫ facU ≫ QFδ := by
  replace h₁₁ : pmY ≫ pCS ≫ pTB ≫ pQt = pNμ ≫ pfacY := by rw [← h₁₁, reassoc_of% hρ]
  rw [hK, reassoc_of% h₁₀, reassoc_of% h₁₁, reassoc_of% h₁₂, reassoc_of% h₁₃]

/-- Two composites agreeing after composition with a composite of isomorphisms are equal. -/
theorem levelSquare_eq_of_comp_isIso {x a y t₁ t₂ t₃ t₄ z₁ z₂ z₃ : D} (l₁ : x ⟶ a) (l₂ : a ⟶ y)
    (r₁ : x ⟶ z₁) (r₂ : z₁ ⟶ z₂) (r₃ : z₂ ⟶ z₃) (r₄ : z₃ ⟶ y) (e₁ : y ⟶ t₁) (e₂ : t₁ ⟶ t₂)
    (e₃ : t₂ ⟶ t₃) (e₄ : t₃ ⟶ t₄) (i₁ : IsIso e₁) (i₂ : IsIso e₂) (i₃ : IsIso e₃)
    (i₄ : IsIso e₄) (Z : x ⟶ t₄) (hL : l₁ ≫ l₂ ≫ e₁ ≫ e₂ ≫ e₃ ≫ e₄ = Z)
    (hR : r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ e₁ ≫ e₂ ≫ e₃ ≫ e₄ = Z) : l₁ ≫ l₂ = r₁ ≫ r₂ ≫ r₃ ≫ r₄ := by
  rw [← cancel_mono (e₁ ≫ e₂ ≫ e₃ ≫ e₄)]
  simp only [Category.assoc]
  exact hL.trans hR.symm

/-- Cancellation of inverse pairs in a composite. -/
theorem levelSquare_inv_chase {a b c d e f' : D} (μh : a ⟶ b) (μi : b ⟶ a) (hμ : μh ≫ μi = 𝟙 a)
    (Tp : b ⟶ c) (Tpi : c ⟶ b) (hT : Tp ≫ Tpi = 𝟙 b) (Ti' : c ⟶ d) (TXh : d ⟶ c)
    (hX : Ti' ≫ TXh = 𝟙 c) (Qc : d ⟶ e) (r₁ : a ⟶ f') (r₂ : f' ⟶ e)
    (h : TXh ≫ Tpi ≫ μi ≫ r₁ ≫ r₂ = Qc) : μh ≫ Tp ≫ Ti' ≫ Qc = r₁ ≫ r₂ := by
  rw [← h, reassoc_of% hX, reassoc_of% hT, reassoc_of% hμ]

end Chase

end AlgebraicGeometry.ProEtale.SpTowerProjection
