/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.Algebra.Homology.ModuleStalkFunctor
public import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.CategoryTheory.Filtered.Final
import WeilConjectures.Algebra.Category.ModuleCat.FilteredColimitFlat

/-! # Flat stalks from flat sections on affine subopens

## References

* Stacks Project, Tags 05NE, 00H9 and 00HT
-/

@[expose] public section

set_option autoImplicit false

universe u
open CategoryTheory
namespace AlgebraicGeometry

/-- Flat sections on all affine subopens give flatness of an individual stalk
(Stacks, Tags 05NE, 00H9 and 00HT). -/
theorem flat_stalk_of_affineFlatOver_identity {Y : Scheme.{u}} (G : Y.Modules)
    (hflat : Scheme.Modules.IsFlatOver G (𝟙 Y)) (x : Y) :
    Module.Flat (Y.toRingedSpace.presheaf.stalk x)
      ((RingedSpace.moduleStalkFunctor Y.toRingedSpace x).obj G) := by
  open CategoryTheory.Limits Opposite TopologicalSpace in
    set_option backward.isDefEq.respectTransparency false in
      classical
      obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
        (X := Y) (x := x) (U := ⊤) (by trivial)
      let A := Γ(Y, V)
      let S := Y.presheaf.stalk x
      let M := (RingedSpace.moduleStalkFunctor Y.toRingedSpace x).obj G
      let : Algebra A S := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨x, hxV⟩
      let : Module A M := Module.compHom M (algebraMap A S)
      have : IsScalarTower A S M := IsScalarTower.of_compHom A S M
      have := hV.isLocalization_stalk ⟨x, hxV⟩
      apply (Module.flat_iff_of_isLocalization S (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
        M).mpr
      let N := { U : OpenNhds x // IsAffineOpen U.val ∧ U.val ≤ V }
      have : Nonempty N := ⟨⟨⟨V, hxV⟩, hV, le_rfl⟩⟩
      have : IsCofiltered N :=
        { cone_objs := by
            intro U W
            obtain ⟨T, hT, hxT, hTUW⟩ := exists_isAffineOpen_mem_and_subset
              (show x ∈ U.val.val ⊓ W.val.val from ⟨U.val.property, W.val.property⟩)
            let t : N := ⟨⟨T, hxT⟩, hT, (hTUW.trans inf_le_left).trans U.property.2⟩
            exact ⟨t, homOfLE (hTUW.trans inf_le_left),
              homOfLE (hTUW.trans inf_le_right), trivial⟩
          cone_maps := fun {_ _} _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩ }
      let J : Nᵒᵖ ⥤ (OpenNhds x)ᵒᵖ :=
        { obj := fun U ↦ op U.unop.val
          map := fun f ↦ (homOfLE f.unop.le).op }
      have : J.Final := by
        apply Functor.final_of_exists_of_isFiltered
        · intro U
          obtain ⟨T, hT, hxT, hTU⟩ := exists_isAffineOpen_mem_and_subset
            (show x ∈ U.unop.val ⊓ V from ⟨U.unop.property, hxV⟩)
          exact ⟨op ⟨⟨T, hxT⟩, hT, hTU.trans inf_le_right⟩,
            ⟨(homOfLE (hTU.trans inf_le_left)).op⟩⟩
        · intro U W f g
          exact ⟨W, 𝟙 _, Subsingleton.elim _ _⟩
      let stageModule (U : Nᵒᵖ) : Module A (G.val.obj (op U.unop.val.val)) :=
        Module.compHom _ (Y.presheaf.map (homOfLE U.unop.property.2).op).hom
      let Q (U : Nᵒᵖ) : ModuleCat.{u} A := ModuleCat.of A (G.val.obj (op U.unop.val.val))
      let F : Nᵒᵖ ⥤ ModuleCat.{u} A :=
        { obj := Q
          map := fun {U W} f ↦ ModuleCat.ofHom
            { toFun := G.val.map
                (homOfLE f.unop.le : W.unop.val.val ⟶ U.unop.val.val).op
              map_add' := fun a b ↦ map_add (G.val.presheaf.map
                (homOfLE f.unop.le : W.unop.val.val ⟶ U.unop.val.val).op).hom a b
              map_smul' := by
                intro a m
                change G.val.map (homOfLE f.unop.le : W.unop.val.val ⟶ U.unop.val.val).op
                  ((Y.presheaf.map (homOfLE U.unop.property.2).op).hom a • m) =
                  (Y.presheaf.map (homOfLE W.unop.property.2).op).hom a •
                    (show G.val.obj (op W.unop.val.val) from
                      G.val.map (homOfLE f.unop.le : W.unop.val.val ⟶ U.unop.val.val).op m)
                rw [G.val.map_smul]
                congr 1
                change (Y.presheaf.map (homOfLE f.unop.le).op).hom
                  ((Y.presheaf.map (homOfLE U.unop.property.2).op).hom a) =
                    (Y.presheaf.map (homOfLE W.unop.property.2).op).hom a
                rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]
                rfl }
          map_id := by
            intro U
            ext m
            change G.val.presheaf.map (𝟙 _) m = m
            simp
          map_comp := by intro U W T f g; ext m; exact G.val.map_comp_apply _ _ _ }
      let c : Cocone F :=
        { pt := ModuleCat.of A M
          ι :=
            { app := fun U ↦ ModuleCat.ofHom
                { toFun := TopCat.Presheaf.germ G.val.presheaf U.unop.val.val x U.unop.val.property
                  map_add' := fun a b ↦ map_add _ a b
                  map_smul' := by
                    intro a m
                    change TopCat.Presheaf.germ G.val.presheaf U.unop.val.val x U.unop.val.property
                      ((Y.presheaf.map (homOfLE U.unop.property.2).op).hom a • m) =
                        (Y.presheaf.germ V x hxV).hom a •
                          TopCat.Presheaf.germ G.val.presheaf U.unop.val.val x U.unop.val.property m
                    rw [PresheafOfModules.germ_smul (R := Y.presheaf)]
                    rw [TopCat.Presheaf.germ_res_apply] }
              naturality := by
                intro U W f
                ext m
                exact TopCat.Presheaf.germ_res_apply G.val.presheaf
                  (homOfLE f.unop.le) x W.unop.val.property m } }
      have hc : IsColimit c := by
        apply isColimitOfReflects (forget₂ (ModuleCat A) AddCommGrpCat)
        change IsColimit ((colimit.cocone ((OpenNhds.inclusion x).op ⋙ G.val.presheaf)).whisker J)
        exact (Functor.Final.isColimitWhiskerEquiv J _).symm (colimit.isColimit _)
      have hf (U : Nᵒᵖ) : Module.Flat A (F.obj U) := by
        have e : U.unop.val.val ≤ (𝟙 Y : Y ⟶ Y) ⁻¹ᵁ V := by simpa using U.unop.property.2
        have h := hflat ⟨V, hV⟩ ⟨U.unop.val.val, U.unop.property.1⟩ e
        have heq : (𝟙 Y : Y ⟶ Y).appLE V U.unop.val.val e =
            Y.presheaf.map (homOfLE U.unop.property.2).op := by
          simp [Scheme.Hom.appLE]
        dsimp only at h
        rw [heq] at h
        exact h
      have : Module.Flat A (colimit F : ModuleCat A) := ModuleCat.filteredColimit_flat F hf
      let e : c.pt ≅ colimit F := hc.coconePointUniqueUpToIso (colimit.isColimit F)
      exact Module.Flat.of_linearEquiv e.toLinearEquiv

end AlgebraicGeometry
