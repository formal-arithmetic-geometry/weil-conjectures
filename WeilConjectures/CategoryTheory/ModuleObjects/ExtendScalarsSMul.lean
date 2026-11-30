/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalars
public import WeilConjectures.CategoryTheory.ModuleObjects.Linear
public import WeilConjectures.CategoryTheory.ModuleObjects.RegularEnd
public import WeilConjectures.CategoryTheory.ModuleObjects.SMulNatTrans

/-!
# Extension of scalars and the multiplications by global sections

Let `φ : R ⟶ S` be a morphism of commutative algebra objects. Extension of scalars along `φ`
sends the multiplication by a global section `σ : 𝟙 ⟶ R` on `M` to the multiplication by
`σ ≫ φ` on `S ⊗_R M` (`Mod.extendScalars_map_smulNatTrans_app`), and the multiplication by a
global section `s` on the regular module is `Mod.regularEndRingHom s`
(`Mod.regularEndRingHom_asHom`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonObj Limits

namespace CategoryTheory.Mod

section Regular

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] {R : C} [MonObj R] [IsCommMonObj R]

/-- The multiplication by a global section `s` on the regular module is
`Mod.regularEndRingHom s`. -/
lemma regularEndRingHom_asHom (s : Γ R) :
    (regularEndRingHom s).asHom = (smulNatTrans s.hom).app (regular R) := by
  refine regular_hom_ext ?_
  have h₁ : regularLift (regular R) (η : 𝟙_ C ⟶ R) = 𝟙 (regular R) :=
    regular_hom_ext ((one_comp_regularLift_regular _).trans (Category.comp_id _).symm)
  have h₂ := comp_regularLift_hom s.hom (regular R) η[R]
  rw [h₁, Mod.id_hom'] at h₂
  erw [Category.comp_id] at h₂
  exact (one_comp_regularLift_regular _).trans h₂

end Regular

section ExtendScalars

variable {C : Type*} [Category* C] [MonoidalCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [BraidedCategory C]
  {R S : C} [MonObj R] [MonObj S] [IsCommMonObj R] [IsCommMonObj S] (φ : R ⟶ S) [IsMonHom φ]

/-- Extension of scalars along `φ : R ⟶ S` sends the multiplication by a global section `σ` of
`R` to the multiplication by the global section `σ ≫ φ` of `S`. -/
lemma extendScalars_map_smulNatTrans_app (σ : 𝟙_ C ⟶ R) (M : Mod C R) :
    (extendScalars φ).map ((smulNatTrans σ).app M) =
      (smulNatTrans (σ ≫ φ)).app ((extendScalars φ).obj M) := by
  have hG : (comap φ).map ((smulNatTrans (σ ≫ φ)).app ((extendScalars φ).obj M)) =
      (smulNatTrans σ).app ((comap φ).obj ((extendScalars φ).obj M)) :=
    Mod.hom_ext _ _ (globalSmul_comap φ σ ((extendScalars φ).obj M)).symm
  have hu : (smulNatTrans σ).app M ≫ (extendRestrictAdjunction φ).unit.app M =
      (extendRestrictAdjunction φ).unit.app M ≫
        (comap φ).map ((smulNatTrans (σ ≫ φ)).app ((extendScalars φ).obj M)) := by
    rw [hG]
    exact ((smulNatTrans σ).naturality ((extendRestrictAdjunction φ).unit.app M)).symm
  have hc := (extendRestrictAdjunction φ).counit.naturality
    ((smulNatTrans (σ ≫ φ)).app ((extendScalars φ).obj M))
  dsimp only [Functor.comp_map, Functor.id_map] at hc
  calc (extendScalars φ).map ((smulNatTrans σ).app M)
      = (extendScalars φ).map
          ((smulNatTrans σ).app M ≫ (extendRestrictAdjunction φ).unit.app M) ≫
          (extendRestrictAdjunction φ).counit.app ((extendScalars φ).obj M) := by
        rw [Functor.map_comp, Category.assoc]
        erw [(extendRestrictAdjunction φ).left_triangle_components]
        rw [Category.comp_id]
    _ = (smulNatTrans (σ ≫ φ)).app ((extendScalars φ).obj M) := by
        rw [hu, Functor.map_comp, Category.assoc]
        erw [hc]
        erw [(extendRestrictAdjunction φ).left_triangle_components_assoc]

end ExtendScalars

end CategoryTheory.Mod
