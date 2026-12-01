/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Sites.ConstantSheafCompose
public import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.CoefficientDevissage

/-!
# Underlying abelian sheaves of finite locally constant sheaves of modules

Let `Λ` be a finite ring. The underlying abelian sheaf of a finite locally constant sheaf of
`Λ`-modules on the small étale site of a scheme is finite locally constant
(`AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf.sheafCompose_forget₂`): forgetting the
module structure commutes with constant sheaves and with stalks.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AddCommGrpCat

/-- A finite abelian group is finitely generated, as an object of the concrete category of
abelian groups. -/
lemma isFinitelyGenerated_of_finite (M : AddCommGrpCat.{u}) [Finite M] :
    ConcreteCategory.IsFinitelyGenerated M := by
  refine ⟨Set.univ, Set.finite_univ, fun N m hm hs ↦ ?_⟩
  rw [AddCommGrpCat.mono_iff_injective] at hm
  exact (ConcreteCategory.isIso_iff_bijective m).2
    ⟨hm, fun x ↦ hs (Set.mem_univ x)⟩

end AddCommGrpCat

namespace AlgebraicGeometry.Scheme

variable {Y : Scheme.{u}} {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

/-- **The underlying abelian sheaf of a finite locally constant sheaf of modules over a finite
ring is finite locally constant.** -/
theorem IsFiniteLocallyConstantSheaf.sheafCompose_forget₂
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) [h : IsFiniteLocallyConstantSheaf F] :
    IsFiniteLocallyConstantSheaf
      ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj F) := by
  obtain ⟨⟨𝒰, h𝒰⟩⟩ := h.toIsLocallyConstantSheaf.nonempty_locallyConstantDatum
  have hlc : IsLocallyConstantSheaf
      ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj F) := by
    refine ⟨⟨⟨𝒰, fun i ↦ ?_⟩⟩⟩
    obtain ⟨⟨M, ⟨e⟩⟩⟩ := h𝒰 i
    let J := Y.smallEtaleTopology.over (𝒰.etalePrecoverageToEtale i)
    have : J.PreservesSheafification (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) :=
      GrothendieckTopology.instPreservesSheafification _ _
    exact ⟨⟨_, ⟨(constantSheafCompSheafComposeIso J
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).symm.app M ≪≫
        (sheafCompose J (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).mapIso e⟩⟩⟩
  refine { toIsLocallyConstantSheaf := hlc, isFinitelyGenerated_sheafFiber := fun Ω _ _ s ↦ ?_ }
  · have hT := (IsFiniteLocallyConstantSheaf.forget F).2.isFinitelyGenerated_sheafFiber Ω s
    rw [ConcreteCategory.isFinitelyGenerated_iff_finite] at hT
    have : PreservesFilteredColimitsOfSize.{u, u}
        (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
      preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
    have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
      preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
    let G := (sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj F
    have : Finite ((pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u + 1}) |>.obj G) :=
      @Finite.of_equiv _ _ hT (((pointSmallEtale s).sheafFiberCompIso
          (CategoryTheory.forget AddCommGrpCat.{u + 1})).app G).toEquiv
    exact AddCommGrpCat.isFinitelyGenerated_of_finite _

end AlgebraicGeometry.Scheme
