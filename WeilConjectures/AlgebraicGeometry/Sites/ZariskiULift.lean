/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.EtaleZariskiComparison
public import WeilConjectures.CategoryTheory.Abelian.RightDerived.AcyclicExt
public import WeilConjectures.Mathlib.CategoryTheory.Sites.ConstantSheaf
public import WeilConjectures.Mathlib.Topology.Sheaves.Flasque
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Category.Grp.Ulift

/-!
# Lifting the universe of abelian Zariski sheaves

For a scheme `T : Scheme.{u}`, abelian sheaves on `T` with values in `AddCommGrpCat.{u}` are
compared with abelian sheaves on the lifted space `T.zariskiSpace` with values in
`AddCommGrpCat.{u + 1}` (on which the comparison with the small étale site lives) by the functor
`AlgebraicGeometry.Scheme.zariskiULift`, `F ↦ (V ↦ ULift F(V))`. It is exact and sends
injective sheaves to flasque, hence acyclic, sheaves; therefore it induces bijections on
sheaf cohomology.

## Main definitions

- `AlgebraicGeometry.Scheme.zariskiULift`: the universe lift of abelian Zariski sheaves.
- `AlgebraicGeometry.Scheme.zariskiULiftConstant`: the comparison `ℤ ⟶ L(ℤ)` of constant
  sheaves.

## Main statements

- `AlgebraicGeometry.Scheme.zariskiULift_mapExtPrecomp_bijective`: the universe lift induces
  bijections `Hᵠ(T, F) ≃ Hᵠ(T, L F)`.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite TopologicalSpace

namespace Homeomorph

variable {X : TopCat.{u}} {Y : TopCat.{v}} (h : X ≃ₜ Y)

/-- The functor on opens induced by a homeomorphism is cocontinuous for the Zariski
topologies. -/
instance isCocontinuous_opensCongr_functor :
    h.opensCongr.monotone.functor.IsCocontinuous (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y) where
  cover_lift {V S} hS x hx := by
    obtain ⟨W, f, hf, hW⟩ := hS (h x) (by simpa [Homeomorph.opensCongr_apply] using hx)
    have hle : h.opensCongr (h.opensCongr.symm W) ≤ W := (h.opensCongr.apply_symm_apply W).le
    refine ⟨h.opensCongr.symm W, homOfLE ?_, ?_, ?_⟩
    · rw [← h.opensCongr.le_iff_le, h.opensCongr.apply_symm_apply]
      exact f.le
    · exact (S.downward_closed hf (homOfLE hle) :)
    · exact hW

end Homeomorph

namespace AlgebraicGeometry.Scheme

variable (T : Scheme.{u})

/-- The equivalence between the opens of `T` and the opens of the lifted space
`T.zariskiSpace`. Its inverse sends `V` to `zariskiSpaceOpens V`. -/
noncomputable abbrev zariskiSpaceOpensEquivalence :
    T.Opens ≌ TopologicalSpace.Opens T.zariskiSpace :=
  (Homeomorph.ulift.opensCongr : TopologicalSpace.Opens T.zariskiSpace ≃o T.Opens).symm.equivalence

instance : (zariskiSpaceOpensEquivalence T).functor.IsCocontinuous
    (Opens.grothendieckTopology T) (Opens.grothendieckTopology T.zariskiSpace) :=
  Homeomorph.isCocontinuous_opensCongr_functor (X := T) (Y := T.zariskiSpace)
    Homeomorph.ulift.symm

instance : (zariskiSpaceOpensEquivalence T).inverse.IsCocontinuous
    (Opens.grothendieckTopology T.zariskiSpace) (Opens.grothendieckTopology T) :=
  Homeomorph.isCocontinuous_opensCongr_functor (X := T.zariskiSpace) (Y := T)
    Homeomorph.ulift

instance : (zariskiSpaceOpensEquivalence T).inverse.IsDenseSubsite
    (Opens.grothendieckTopology T.zariskiSpace) (Opens.grothendieckTopology T) :=
  Equivalence.isDenseSubsite_inverse_of_isCocontinuous _ _ _


/-- The **universe lift** of abelian Zariski sheaves: an abelian sheaf `F` on `T` with values in
`AddCommGrpCat.{u}` is sent to the sheaf `V ↦ ULift F(V)` on the lifted space `T.zariskiSpace`
with values in `AddCommGrpCat.{u + 1}`. -/
noncomputable def zariskiULift :
    Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1} :=
  sheafCompose (Opens.grothendieckTopology T) AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
    (zariskiSpaceOpensEquivalence T).inverse.sheafPushforwardContinuous _ _ _

variable {T}

lemma zariskiULift_obj_obj_obj (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (V : TopologicalSpace.Opens T.zariskiSpace) :
    ((zariskiULift T).obj F).obj.obj (op V) =
      AddCommGrpCat.of (ULift.{u + 1} (F.obj.obj (op (zariskiSpaceOpens V)))) :=
  rfl

lemma zariskiULift_map_hom_app_apply
    {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} (φ : F ⟶ G)
    (V : TopologicalSpace.Opens T.zariskiSpace) (x : ((zariskiULift T).obj F).obj.obj (op V)) :
    ((zariskiULift T).map φ).hom.app (op V) x =
      ULift.up (φ.hom.app (op (zariskiSpaceOpens V)) (ULift.down x)) :=
  rfl

variable (T)

instance : (zariskiULift T).Additive where
  map_add := rfl

lemma zariskiULift_preservesHomology : (zariskiULift T).PreservesHomology := by
  let L := zariskiULift T
  have : PreservesLimitsOfShape WalkingParallelPair L := by
    have : PreservesLimitsOfShape WalkingParallelPair
        (L ⋙ sheafToPresheaf _ AddCommGrpCat.{u + 1}) :=
      inferInstanceAs (PreservesLimitsOfShape WalkingParallelPair
        (sheafToPresheaf _ AddCommGrpCat.{u} ⋙
          (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
            (Functor.whiskeringLeft _ _ _).obj (zariskiSpaceOpensEquivalence T).inverse.op))
    exact preservesLimitsOfShape_of_reflects_of_preserves L (sheafToPresheaf _ _)
  have : L.PreservesEpimorphisms := ⟨fun {A B} f hf ↦ by
    have : Sheaf.IsLocallySurjective f :=
      (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} f).mpr hf
    have : Sheaf.IsLocallySurjective (L.map f) := by
      constructor
      intro V s x hx
      obtain ⟨W, g, ⟨t, ht⟩, hxW⟩ :=
        Presheaf.imageSieve_mem (Opens.grothendieckTopology T) f.hom (ULift.down s) x.down hx
      refine ⟨(zariskiSpaceOpensEquivalence T).functor.obj W, homOfLE fun y hy ↦ g.le hy,
        ⟨ULift.up t, ?_⟩, hxW⟩
      exact congrArg ULift.up ht
    infer_instance⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels L

instance : PreservesFiniteLimits (zariskiULift T) :=
  have := zariskiULift_preservesHomology T
  Functor.preservesFiniteLimits_of_preservesHomology _

instance : PreservesFiniteColimits (zariskiULift T) :=
  have := zariskiULift_preservesHomology T
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The universe lift of a flasque sheaf is flasque. -/
instance isFlasque_zariskiULift_obj (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque F.obj] :
    TopCat.Presheaf.IsFlasque ((zariskiULift T).obj F).obj where
  epi {U V} i := by
    refine (AddCommGrpCat.epi_iff_surjective _).mpr fun y ↦ ?_
    obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective
      (F.obj.map ((zariskiSpaceOpensEquivalence T).inverse.op.map i))).mp inferInstance y.down
    exact ⟨ULift.up x, congrArg ULift.up hx⟩

/-- The canonical global section `1` of the constant sheaf `ℤ` on the lifted space, sent to
the canonical global section of the universe lift of the constant sheaf `ℤ` on `T`. -/
noncomputable def zariskiULiftConstantSection :
    AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶
      ((zariskiULift T).obj ((constantSheaf (Opens.grothendieckTopology T)
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).obj.obj (op ⊤) :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    (((constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
      isTerminalTop).unit.app (AddCommGrpCat.of (ULift.{u} ℤ))).hom.comp
        (AddEquiv.ulift.trans AddEquiv.ulift.symm).toAddMonoidHom))

/-- The comparison `ℤ ⟶ L(ℤ)` between the constant sheaf `ℤ` on the lifted space and the
universe lift of the constant sheaf `ℤ` on `T`: it sends the global section `1` to the
global section `1`. -/
noncomputable def zariskiULiftConstant :
    (constantSheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶
      (zariskiULift T).obj ((constantSheaf (Opens.grothendieckTopology T)
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) :=
  ((constantSheafAdj _ AddCommGrpCat.{u + 1} isTerminalTop).homEquiv _ _).symm
    (zariskiULiftConstantSection T)

end AlgebraicGeometry.Scheme

namespace CategoryTheory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} [HasWeakSheafify J AddCommGrpCat]

/-- Morphisms out of the constant sheaf `ℤ` on a site with a terminal object `T` are determined
by the image of the global section `1`. -/
lemma constantSheaf_uliftInt_hom_ext {T : C} (hT : IsTerminal T) {F : Sheaf J AddCommGrpCat}
    {f g : (constantSheaf J AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ F}
    (h : f.hom.app (op T) ((constantSheafAdj J AddCommGrpCat hT).unit.app
        (AddCommGrpCat.of (ULift ℤ)) (ULift.up 1)) =
      g.hom.app (op T) ((constantSheafAdj J AddCommGrpCat hT).unit.app
        (AddCommGrpCat.of (ULift ℤ)) (ULift.up 1))) :
    f = g := by
  apply ((constantSheafAdj J AddCommGrpCat hT).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext n
  obtain ⟨n⟩ := n
  have hn : (ULift.up n : ULift ℤ) = n • ULift.up 1 := by
    ext
    simp
  rw [hn, map_zsmul, map_zsmul]
  exact congrArg (n • ·) h

end CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (T : Scheme.{u})

lemma zariskiULiftConstant_hom_app_unit :
    (zariskiULiftConstant T).hom.app (op ⊤)
        ((constantSheafAdj _ AddCommGrpCat.{u + 1} isTerminalTop).unit.app _ (ULift.up 1)) =
      ULift.up ((constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
        isTerminalTop).unit.app (AddCommGrpCat.of (ULift.{u} ℤ)) (ULift.up 1)) := by
  have h := (constantSheafAdj _ AddCommGrpCat.{u + 1} isTerminalTop).homEquiv_unit _ _
    (zariskiULiftConstant T)
  rw [zariskiULiftConstant, Equiv.apply_symm_apply] at h
  exact (ConcreteCategory.congr_hom h (ULift.up 1)).symm

/-- Morphisms out of the constant sheaf `ℤ` on `T` correspond to morphisms out of the constant
sheaf `ℤ` on the lifted space into the universe lift, by composition with
`zariskiULiftConstant`. -/
theorem zariskiULiftConstant_comp_bijective
    (B : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    Function.Bijective (fun φ : (constantSheaf (Opens.grothendieckTopology T)
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ B ↦
      zariskiULiftConstant T ≫ (zariskiULift T).map φ) := by
  let a := constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u} isTerminalTop
  let a' := constantSheafAdj (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1}
    isTerminalTop
  have key (φ : (constantSheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ B) :
      (zariskiULiftConstant T ≫ (zariskiULift T).map φ).hom.app (op ⊤)
        (a'.unit.app _ (ULift.up 1)) =
      ULift.up (φ.hom.app (op ⊤) (a.unit.app _ (ULift.up 1))) := by
    rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
      zariskiULiftConstant_hom_app_unit]
    rfl
  refine ⟨fun φ ψ h ↦ ?_, fun ψ ↦ ?_⟩
  · refine constantSheaf_uliftInt_hom_ext isTerminalTop (ULift.up_injective ?_)
    rw [← key, ← key]
    exact congrArg (fun f ↦ f.hom.app (op ⊤) (a'.unit.app _ (ULift.up 1))) h
  · let y : B.obj.obj (op ⊤) := ULift.down (ψ.hom.app (op ⊤) (a'.unit.app _ (ULift.up 1)))
    let φ := (a.homEquiv _ _).symm (AddCommGrpCat.ofHom
      ((zmultiplesHom _ y).comp AddEquiv.ulift.toAddMonoidHom))
    have hφ : φ.hom.app (op ⊤) (a.unit.app _ (ULift.up 1)) = y := by
      have h := a.homEquiv_unit _ _ φ
      rw [Equiv.apply_symm_apply] at h
      exact (ConcreteCategory.congr_hom h (ULift.up 1)).symm.trans (one_zsmul y)
    refine ⟨φ, constantSheaf_uliftInt_hom_ext isTerminalTop ?_⟩
    rw [key, hφ]
    rfl

/-- **The universe lift induces bijections on cohomology**: pushing forward along the universe
lift `L` and precomposing with `ℤ ⟶ L(ℤ)` is a bijection `Hᵠ(T, B) ≃ Hᵠ(T, L B)`. The universe
lift is exact and sends injective sheaves to flasque, hence acyclic, sheaves. -/
theorem zariskiULift_mapExtPrecomp_bijective
    (B : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective ((zariskiULift T).mapExtPrecomp (zariskiULiftConstant T) B n) :=
  (zariskiULift T).mapExtPrecomp_bijective_of_subsingleton _
    (fun I _ n ↦
      have : TopCat.Presheaf.IsFlasque I.obj := TopCat.Sheaf.isFlasque_of_injective
      TopCat.Sheaf.IsFlasque.subsingleton_H n ((zariskiULift T).obj I))
    (zariskiULiftConstant_comp_bijective T) B n

end AlgebraicGeometry.Scheme
