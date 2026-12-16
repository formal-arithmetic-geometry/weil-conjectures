/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sheaves.Sheafify
import WeilConjectures.Topology.SpectralClosedRestrictionSurjective

/-!
# Restriction of sheaves of sets to a closed subset of a spectral space

For a closed subset `Z` of a spectral space meeting every point closure in a connected set,
restriction of global sections of a sheaf of sets to `Z` is bijective.

## Implementation details

Injectivity holds because every point specializes to a point of `Z`, where stalks are compared
via the inverse-image stalk isomorphism. Surjectivity is `spectral_closed_restriction_surjective`.

## References

* [Stacks Project, Tags 008H, 09ZG and 0CAM](https://stacks.math.columbia.edu/tag/09ZG)
-/

@[expose] public section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace TopCat

/-- Global sections whose restrictions to `Z` agree have the same germ at every point of `Z`. -/
private theorem restriction_eq_implies_germ_eq
    (X : TopCat.{u}) (Z : Set X) (F : X.Sheaf (Type u))
    (s t : F.obj.obj (op ⊤))
    (h : (((Sheaf.pullbackPushforwardAdjunction (Type u)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of Z ⟶ X)).unit.app F).hom.app
        (op ⊤)) s =
      (((Sheaf.pullbackPushforwardAdjunction (Type u)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of Z ⟶ X)).unit.app F).hom.app
        (op ⊤)) t) (z : Z) :
    Presheaf.germ F.obj ⊤ z.val (by trivial) s = Presheaf.germ F.obj ⊤ z.val (by trivial) t := by
  let i : TopCat.of Z ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  let P := (Presheaf.pullback (Type u) i).obj F.obj
  let η := (Presheaf.pullbackPushforwardAdjunction (Type u) i).unit.app F.obj
  let θ := toSheafify (Opens.grothendieckTopology (TopCat.of Z)) P
  let R := (Sheaf.pullbackPushforwardAdjunction (Type u) i).unit.app F
  let a := (Sheaf.pullbackIso (Type u) i).hom.app F
  have hc : R.hom ≫ ((Sheaf.pushforward (Type u) i).map a).hom =
      η ≫ (Presheaf.pushforward (Type u) i).map θ := by
    have : (Opens.map i).IsContinuous (Opens.grothendieckTopology X)
        (Opens.grothendieckTopology (TopCat.of Z)) := by
      apply Functor.isContinuous_of_coverPreserving
      · exact compatiblePreserving_opens_map i
      · exact coverPreserving_opens_map i
    have e := Adjunction.unit_leftAdjointUniq_hom_app
      (Sheaf.pullbackPushforwardAdjunction (Type u) i)
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
        (Opens.map i) (Type u) (Opens.grothendieckTopology X)
          (Opens.grothendieckTopology (TopCat.of Z))) F
    change R.hom ≫ ((Sheaf.pushforward (Type u) i).map a).hom = _
    exact congrArg (fun f => f.hom) e
  have he : (η.app (op ⊤) ≫ θ.app (op ((Opens.map i).obj ⊤))) s =
      (η.app (op ⊤) ≫ θ.app (op ((Opens.map i).obj ⊤))) t := by
    have e := congrArg (fun f => f.app (op ⊤)) hc
    have hs := congrArg (((Sheaf.pushforward (Type u) i).map a).hom.app (op ⊤)) h
    change (R.hom ≫ ((Sheaf.pushforward (Type u) i).map a).hom).app (op ⊤) s =
      (R.hom ≫ ((Sheaf.pushforward (Type u) i).map a).hom).app (op ⊤) t at hs
    rw [e] at hs
    exact hs
  have hθ := Presheaf.stalkFunctor_map_unit_toSheafify_isIso z (Type u) P
  have hinj := (CategoryTheory.isIso_iff_bijective
    ((Presheaf.stalkFunctor (Type u) z).map θ)).mp hθ
  have he' := congrArg
    (Presheaf.germ (sheafify (Opens.grothendieckTopology (TopCat.of Z)) P)
      ((Opens.map i).obj ⊤) z (by trivial)) he
  have hg : Presheaf.germ P ((Opens.map i).obj ⊤) z (by trivial) (η.app (op ⊤) s) =
      Presheaf.germ P ((Opens.map i).obj ⊤) z (by trivial) (η.app (op ⊤) t) := by
    apply hinj.1
    rw [Presheaf.stalkFunctor_map_germ_apply, Presheaf.stalkFunctor_map_germ_apply]
    simp only [ConcreteCategory.comp_apply] at he'
    convert he' using 1
  apply (CategoryTheory.isIso_iff_bijective
    (Presheaf.stalkPullbackIso (Type u) i F.obj z).hom).mp (inferInstance :
      IsIso (Presheaf.stalkPullbackIso (Type u) i F.obj z).hom) |>.1
  change (Presheaf.germ F.obj ⊤ (i z) (by trivial) ≫
      Presheaf.stalkPullbackHom (Type u) i F.obj z) s =
    (Presheaf.germ F.obj ⊤ (i z) (by trivial) ≫
      Presheaf.stalkPullbackHom (Type u) i F.obj z) t
  rw [Presheaf.germ_stalkPullbackHom]
  simp only [P, η] at hg
  simp only [ConcreteCategory.comp_apply]
  convert hg using 1


/-- For a closed subset `Z` of a spectral space meeting every point closure in a connected set,
restriction of global sections of a sheaf of sets to `Z` is bijective. -/
theorem spectral_closed_restriction
    (X : TopCat.{u}) [SpectralSpace X]
    (Z : Set X) (hZ : IsClosed Z)
    (hconn : ∀ x : X, ConnectedSpace (↥(Z ∩ closure ({x} : Set X))))
    (F : X.Sheaf (Type u)) :
    let i : TopCat.of Z ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    let R := (Sheaf.pullbackPushforwardAdjunction (Type u) i).unit.app F
    Function.Bijective
      (fun s : F.obj.obj (op ⊤) =>
        (R.hom.app (op ⊤)) s) := by
  constructor
  · intro s t h
    apply Presheaf.section_ext F ⊤ s t
    intro x hx
    have : ConnectedSpace (↥(Z ∩ closure ({x} : Set X))) := hconn x
    obtain ⟨z⟩ := (inferInstance : Nonempty (↥(Z ∩ closure ({x} : Set X))))
    have hg := restriction_eq_implies_germ_eq X Z F s t h ⟨z.val, z.property.1⟩
    obtain ⟨W, hzW, i₁, i₂, heq⟩ := Presheaf.germ_eq F.obj z.val (by trivial) (by trivial) s t hg
    have hxW : x ∈ W :=
      (specializes_iff_mem_closure.mpr z.property.2).mem_open W.isOpen hzW
    have hi : i₁ = i₂ := Subsingleton.elim _ _
    rw [← hi] at heq
    simpa only [Presheaf.germ_res_apply] using congrArg (Presheaf.germ F.obj W x hxW) heq
  · exact spectral_closed_restriction_surjective X Z hZ hconn F

end TopCat
