/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Comp
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.MapDerivedCategory

/-!
# Naturality of the derived functor of an exact functor

For an exact functor `F`, the right derived functor of `F` is identified with the functor
`F.mapDerivedCategory` (`CategoryTheory.Functor.rightDerivedFunctorIsoMapDerivedCategory`). This
file proves that this identification is natural in `F`.
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] [Abelian.HasKInjectiveResolutions C]

/-- The identification of the right derived functor of an exact functor with the functor it
induces on derived categories is natural in the functor. -/
lemma rightDerivedFunctorNatIso_hom_comp_rightDerivedFunctorIsoMapDerivedCategory_hom
    {F G : C ⥤ D} [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    (rightDerivedFunctorNatIso e).hom ≫ G.rightDerivedFunctorIsoMapDerivedCategory.hom =
      F.rightDerivedFunctorIsoMapDerivedCategory.hom ≫ (mapDerivedCategoryNatIso e).hom := by
  refine rightDerived_ext F.rightDerivedFunctor F.rightDerivedFunctorUnit
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ _ _ ?_
  ext K
  have h₁ := rightDerivedNatTrans_app F.rightDerivedFunctor G.rightDerivedFunctor
    F.rightDerivedFunctorUnit G.rightDerivedFunctorUnit
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory e.hom (ComplexShape.up ℤ))
      DerivedCategory.Qh) K
  have h₂ := NatTrans.congr_app F.rightDerivedFunctorIsoMapDerivedCategory_hom_fac K
  have h₃ := NatTrans.congr_app G.rightDerivedFunctorIsoMapDerivedCategory_hom_fac K
  have h₄ := mapDerivedCategoryNatIso_fach e K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h₁ h₂ h₃ ⊢
  dsimp only [rightDerivedFunctorNatIso, rightDerivedFunctorNatTrans]
  rw [reassoc_of% h₁, h₃, reassoc_of% h₂, ← cancel_mono (G.mapDerivedCategoryFactorsh.hom.app K),
    Category.assoc, Category.assoc, h₄, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

end CategoryTheory.Functor

