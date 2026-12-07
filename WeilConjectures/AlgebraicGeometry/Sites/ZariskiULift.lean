/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.EtaleZariskiComparison
public import WeilConjectures.Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Lifting Zariski sheaves to the next universe

For a scheme `T`, abelian sheaves on the small Zariski site of `T` take values in
`AddCommGrpCat.{u}`, while the comparison with the étale site
(`WeilConjectures.AlgebraicGeometry.Sites.EtaleZariskiComparison`) takes place on the opens of the
lifted space `T.zariskiSpace` with values in `AddCommGrpCat.{u + 1}`. We construct the functor
`AlgebraicGeometry.Scheme.zariskiULift` between the two categories of sheaves, lifting the values
and reindexing along the correspondence of opens `AlgebraicGeometry.Scheme.zariskiSpaceOpensEquiv`.

## Main definitions

- `AlgebraicGeometry.Scheme.zariskiSpaceOpensEquiv`: the opens of `T` and of `T.zariskiSpace`
  correspond.
- `AlgebraicGeometry.Scheme.zariskiULift`: the universe lift of abelian Zariski sheaves.

## Main statements

- `AlgebraicGeometry.Scheme.zariskiULift` is exact, additive and fully faithful.
- `AlgebraicGeometry.Scheme.isFlasque_zariskiULift_obj`: it preserves flasque sheaves.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable (T : Scheme.{u})

/-- The opens of `T` correspond to the opens of the lifted space `T.zariskiSpace`. -/
noncomputable def zariskiSpaceOpensEquiv : T.Opens ≌ TopologicalSpace.Opens T.zariskiSpace :=
  (Homeomorph.ulift : ULift.{u + 1} T ≃ₜ T).opensCongr.symm.equivalence

variable {T}

lemma zariskiSpaceOpensEquiv_inverse_obj (V : TopologicalSpace.Opens T.zariskiSpace) :
    (zariskiSpaceOpensEquiv T).inverse.obj V = zariskiSpaceOpens V :=
  rfl

lemma mem_zariskiSpaceOpensEquiv_functor_obj {U : T.Opens} {x : T} :
    ULift.up x ∈ (zariskiSpaceOpensEquiv T).functor.obj U ↔ x ∈ U :=
  Iff.rfl

variable (T)

/-- The correspondence of opens is cocontinuous from the Zariski site of `T` to that of the lifted
space. -/
instance : (zariskiSpaceOpensEquiv T).functor.IsCocontinuous (Opens.grothendieckTopology T)
    (Opens.grothendieckTopology T.zariskiSpace) where
  cover_lift {U S} hS x hx := by
    obtain ⟨W, f, hf, hxW⟩ := hS (ULift.up x) hx
    refine ⟨(zariskiSpaceOpensEquiv T).inverse.obj W, homOfLE fun y hy ↦ f.le hy, ?_, hxW⟩
    exact S.downward_closed hf (homOfLE le_rfl)

/-- The correspondence of opens is cocontinuous from the Zariski site of the lifted space to that
of `T`. -/
instance : (zariskiSpaceOpensEquiv T).inverse.IsCocontinuous
    (Opens.grothendieckTopology T.zariskiSpace) (Opens.grothendieckTopology T) where
  cover_lift {V S} hS x hx := by
    obtain ⟨W, f, hf, hxW⟩ := hS x.down hx
    refine ⟨(zariskiSpaceOpensEquiv T).functor.obj W, homOfLE fun y hy ↦ f.le hy, ?_, hxW⟩
    exact S.downward_closed hf (homOfLE le_rfl)

instance : (zariskiSpaceOpensEquiv T).inverse.IsDenseSubsite
    (Opens.grothendieckTopology T.zariskiSpace) (Opens.grothendieckTopology T) :=
  Equivalence.isDenseSubsite_inverse_of_isCocontinuous _ _ _

/-- The equivalence between sheaves on the Zariski site of `T` and on the lifted space, with
values in a category `A`. -/
noncomputable abbrev zariskiSpaceSheafEquiv (A : Type*) [Category A] :
    Sheaf (Opens.grothendieckTopology T) A ≌ Sheaf (Opens.grothendieckTopology T.zariskiSpace) A :=
  (zariskiSpaceOpensEquiv T).sheafCongr _ _ A

/-- The **universe lift of abelian Zariski sheaves**: an abelian sheaf `F` on the small Zariski
site of `T` is sent to the abelian sheaf `V ↦ ULift F(V)` on the lifted space `T.zariskiSpace`. -/
noncomputable def zariskiULift :
    Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1} :=
  sheafCompose (Opens.grothendieckTopology T) AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
    (zariskiSpaceSheafEquiv T AddCommGrpCat.{u + 1}).functor

variable {T}

lemma zariskiULift_obj_obj_obj (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (V : (TopologicalSpace.Opens T.zariskiSpace)ᵒᵖ) :
    ((zariskiULift T).obj F).obj.obj V =
      AddCommGrpCat.uliftFunctor.{u + 1, u}.obj (F.obj.obj (op (zariskiSpaceOpens V.unop))) :=
  rfl

lemma zariskiULift_obj_obj_map (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    {V W : (TopologicalSpace.Opens T.zariskiSpace)ᵒᵖ} (f : V ⟶ W) :
    ((zariskiULift T).obj F).obj.map f =
      AddCommGrpCat.uliftFunctor.{u + 1, u}.map
        (F.obj.map ((zariskiSpaceOpensEquiv T).inverse.map f.unop).op) :=
  rfl

lemma zariskiULift_map_hom_app {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    (φ : F ⟶ G) (V : (TopologicalSpace.Opens T.zariskiSpace)ᵒᵖ) :
    ((zariskiULift T).map φ).hom.app V =
      AddCommGrpCat.uliftFunctor.{u + 1, u}.map (φ.hom.app (op (zariskiSpaceOpens V.unop))) :=
  rfl

variable (T)

instance : (sheafCompose (Opens.grothendieckTopology T)
    AddCommGrpCat.uliftFunctor.{u + 1, u}).Additive where
  map_add := rfl

/-- The lift of values `sheafCompose J uliftFunctor` preserves homology. -/
lemma sheafCompose_ulift_preservesHomology :
    (sheafCompose (Opens.grothendieckTopology T)
      AddCommGrpCat.uliftFunctor.{u + 1, u}).PreservesHomology := by
  let J := Opens.grothendieckTopology T
  let L := sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}
  have : L.Additive := { map_add := fun {_ _ _ _} => rfl }
  have : PreservesLimitsOfShape WalkingParallelPair L := by
    have : PreservesLimitsOfShape WalkingParallelPair
        (L ⋙ sheafToPresheaf J AddCommGrpCat.{u + 1}) := by
      change PreservesLimitsOfShape WalkingParallelPair
        (sheafToPresheaf J AddCommGrpCat.{u} ⋙
          (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{u + 1, u})
      infer_instance
    exact preservesLimitsOfShape_of_reflects_of_preserves L
      (sheafToPresheaf J AddCommGrpCat.{u + 1})
  have : L.PreservesEpimorphisms :=
    { preserves := by
        intro A B f hf
        have : Sheaf.IsLocallySurjective f :=
          (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} f).mpr hf
        have : Sheaf.IsLocallySurjective (L.map f) := by
          constructor
          intro U s
          have h := Presheaf.imageSieve_mem J f.hom s.down
          convert h using 1
          ext V g
          constructor
          · rintro ⟨t, ht⟩
            exact ⟨t.down, congrArg ULift.down ht⟩
          · rintro ⟨t, ht⟩
            exact ⟨ULift.up t, congrArg ULift.up ht⟩
        infer_instance }
  exact Functor.preservesHomology_of_preservesEpis_and_kernels L

instance : (zariskiULift T).Additive where
  map_add := rfl

instance : PreservesFiniteLimits (zariskiULift T) := by
  have := sheafCompose_ulift_preservesHomology T
  have := Functor.preservesFiniteLimits_of_preservesHomology
    (sheafCompose (Opens.grothendieckTopology T) AddCommGrpCat.uliftFunctor.{u + 1, u})
  exact inferInstanceAs (PreservesFiniteLimits (_ ⋙ _))

instance : PreservesFiniteColimits (zariskiULift T) := by
  have := sheafCompose_ulift_preservesHomology T
  have := Functor.preservesFiniteColimits_of_preservesHomology
    (sheafCompose (Opens.grothendieckTopology T) AddCommGrpCat.uliftFunctor.{u + 1, u})
  exact inferInstanceAs (PreservesFiniteColimits (_ ⋙ _))

instance : (zariskiULift T).Full :=
  inferInstanceAs (Functor.Full (_ ⋙ _))

instance : (zariskiULift T).Faithful :=
  inferInstanceAs (Functor.Faithful (_ ⋙ _))

variable {T} in
/-- The universe lift of a flasque Zariski sheaf is flasque. -/
lemma isFlasque_zariskiULift_obj (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque F.obj] :
    TopCat.Presheaf.IsFlasque ((zariskiULift T).obj F).obj where
  epi {V W} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective _).1
      (inferInstance : Epi (F.obj.map ((zariskiSpaceOpensEquiv T).inverse.map i.unop).op))
      s.down
    exact ⟨ULift.up t, ULift.ext ht⟩

end AlgebraicGeometry.Scheme
