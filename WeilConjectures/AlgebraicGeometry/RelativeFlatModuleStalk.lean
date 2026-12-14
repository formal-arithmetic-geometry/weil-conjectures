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

/-! # Relative flatness on stalks

## References

* [Stacks, Tag 01U2]
* [Stacks, Tag 00H9]
* [Stacks, Tag 00HT]
-/

@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory
namespace AlgebraicGeometry

/-- Affine-local relative flatness implies flatness of the module stalk over the base stalk. -/
theorem relative_flat_module_stalk {S X : Scheme.{u}} (f : X ⟶ S)
    (G : X.Modules) (hflat : G.IsFlatOver f) (x : X)
    [Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x)]
    (hRA : algebraMap (S.presheaf.stalk (f x)) (X.presheaf.stalk x) = (f.stalkMap x).hom) :
    Module.Flat (S.presheaf.stalk (f x))
      ((ModuleCat.restrictScalars (algebraMap (S.presheaf.stalk (f x))
        (X.presheaf.stalk x))).obj
        ((RingedSpace.moduleStalkFunctor X.toRingedSpace x).obj G)) := by
  open CategoryTheory.Limits Opposite TopologicalSpace in
    set_option backward.isDefEq.respectTransparency false in
      classical
      obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
        (X := S) (x := f x) (U := ⊤) (by trivial)
      let A := Γ(S, V)
      let R := S.presheaf.stalk (f x)
      let M := (ModuleCat.restrictScalars (algebraMap R (X.presheaf.stalk x))).obj
        ((RingedSpace.moduleStalkFunctor X.toRingedSpace x).obj G)
      let : Algebra A R := TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨f x, hxV⟩
      let : Module A M := Module.compHom M (algebraMap A R)
      have : IsScalarTower A R M := IsScalarTower.of_compHom A R M
      have := hV.isLocalization_stalk ⟨f x, hxV⟩
      apply (Module.flat_iff_of_isLocalization R (hV.primeIdealOf ⟨f x, hxV⟩).asIdeal.primeCompl
        M).mpr
      let N := { U : OpenNhds x // IsAffineOpen U.val ∧ U.val ≤ f ⁻¹ᵁ V }
      have : Nonempty N := by
        obtain ⟨U, hU, hxU, he⟩ := exists_isAffineOpen_mem_and_subset
          (X := X) (x := x) (U := f ⁻¹ᵁ V) hxV
        exact ⟨⟨⟨U, hxU⟩, hU, he⟩⟩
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
          map := fun a ↦ (homOfLE a.unop.le).op }
      have : J.Final := by
        apply Functor.final_of_exists_of_isFiltered
        · intro U
          obtain ⟨T, hT, hxT, hTU⟩ := exists_isAffineOpen_mem_and_subset
            (show x ∈ U.unop.val ⊓ (f ⁻¹ᵁ V) from ⟨U.unop.property, hxV⟩)
          exact ⟨op ⟨⟨T, hxT⟩, hT, hTU.trans inf_le_right⟩,
            ⟨(homOfLE (hTU.trans inf_le_left)).op⟩⟩
        · intro U W a b
          exact ⟨W, 𝟙 _, Subsingleton.elim _ _⟩
      let stageModule (U : Nᵒᵖ) : Module A (G.val.obj (op U.unop.val.val)) :=
        Module.compHom _ (f.appLE V U.unop.val.val U.unop.property.2).hom
      let Q (U : Nᵒᵖ) : ModuleCat.{u} A := ModuleCat.of A (G.val.obj (op U.unop.val.val))
      let F : Nᵒᵖ ⥤ ModuleCat.{u} A :=
        { obj := Q
          map := fun {U W} a ↦ ModuleCat.ofHom
            { toFun := G.val.map
                (homOfLE a.unop.le : W.unop.val.val ⟶ U.unop.val.val).op
              map_add' := fun m n ↦ map_add (G.val.presheaf.map
                (homOfLE a.unop.le : W.unop.val.val ⟶ U.unop.val.val).op).hom m n
              map_smul' := by
                intro r m
                change G.val.map (homOfLE a.unop.le : W.unop.val.val ⟶ U.unop.val.val).op
                  ((f.appLE V U.unop.val.val U.unop.property.2).hom r • m) =
                    (f.appLE V W.unop.val.val W.unop.property.2).hom r •
                      (show G.val.obj (op W.unop.val.val) from
                        G.val.map (homOfLE a.unop.le : W.unop.val.val ⟶ U.unop.val.val).op m)
                rw [G.val.map_smul]
                congr 1
                exact congrArg (fun k : Γ(S, V) ⟶ Γ(X, W.unop.val.val) ↦ k r)
                  (f.appLE_map U.unop.property.2 (homOfLE a.unop.le).op) }
          map_id := by
            intro U
            ext m
            change G.val.presheaf.map (𝟙 _) m = m
            simp
          map_comp := by intro U W T a b; ext m; exact G.val.map_comp_apply _ _ _ }
      let c : Cocone F :=
        { pt := ModuleCat.of A M
          ι :=
            { app := fun U ↦ ModuleCat.ofHom
                { toFun := TopCat.Presheaf.germ G.val.presheaf U.unop.val.val x U.unop.val.property
                  map_add' := fun m n ↦ map_add _ m n
                  map_smul' := by
                    intro r m
                    change TopCat.Presheaf.germ G.val.presheaf U.unop.val.val x U.unop.val.property
                      ((f.appLE V U.unop.val.val U.unop.property.2).hom r • m) =
                        algebraMap R (X.presheaf.stalk x) ((S.presheaf.germ V (f x) hxV).hom r)
                          • TopCat.Presheaf.germ G.val.presheaf U.unop.val.val x U.unop.val.property
                              m
                    rw [hRA, f.germ_stalkMap_apply,
                      PresheafOfModules.germ_smul (R := X.presheaf)]
                    congr 1
                    exact TopCat.Presheaf.germ_res_apply X.presheaf
                      (homOfLE U.unop.property.2) x U.unop.val.property (f.app V r) }
              naturality := by
                intro U W a
                ext m
                exact TopCat.Presheaf.germ_res_apply G.val.presheaf
                  (homOfLE a.unop.le) x W.unop.val.property m } }
      have hc : IsColimit c := by
        apply isColimitOfReflects (forget₂ (ModuleCat A) AddCommGrpCat)
        change IsColimit ((colimit.cocone ((OpenNhds.inclusion x).op ⋙ G.val.presheaf)).whisker J)
        exact (Functor.Final.isColimitWhiskerEquiv J _).symm (colimit.isColimit _)
      have hf (U : Nᵒᵖ) : Module.Flat A (F.obj U) :=
        hflat ⟨V, hV⟩ ⟨U.unop.val.val, U.unop.property.1⟩ U.unop.property.2
      have : Module.Flat A (colimit F : ModuleCat A) := ModuleCat.filteredColimit_flat F hf
      let e : c.pt ≅ colimit F := hc.coconePointUniqueUpToIso (colimit.isColimit F)
      exact Module.Flat.of_linearEquiv e.toLinearEquiv

end AlgebraicGeometry
