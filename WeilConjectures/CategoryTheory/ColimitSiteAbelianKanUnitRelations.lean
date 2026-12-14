/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.CategoryTheory.ArrowsFunctor
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Algebra.Group.Subgroup.Finsupp
import WeilConjectures.CategoryTheory.ColimitSiteFiniteRestrictionFamilyLift

/-! # Equality of Kan units at one stage

Source: Stacks Project, Sites, Tag 0A35,
independence of presentations in the section construction.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory

/-- If `K` is a left Kan extension of the stage presheaf `A t` along the colimit functor, two
sections of `A t` over `U` with the same image in `K` become equal under the transition map
`θ r b` to some later stage `r`.

Source: Stacks Project, Sites, Tag 0A35, section construction, independence of the presentation
and restriction arrows. -/
theorem raw_abelian_section_kan_unit_relations
    (J : Type u) [SmallCategory J] [IsFiltered J] (F : J ⥤ Cat.{u, u})
    (V : Cocone F)
    (hobjects : IsColimit (Cat.objects.mapCocone V))
    (harrows : IsColimit (Cat.arrows.mapCocone V))
    (i : J) (t : Under i)
    (A : ∀ r : Under i, (F.obj r.right)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (θ : ∀ (r : Under i) (b : t ⟶ r),
      A t ⟶ (F.map b.right).toFunctor.op ⋙ A r)
    (K : V.ptᵒᵖ ⥤ AddCommGrpCat.{u})
    (β : A t ⟶ (V.ι.app t.right).toFunctor.op ⋙ K)
    (hβ : K.IsLeftKanExtension β)
    (U : F.obj t.right) :
    ∀ (x x' : (A t).obj (op U)), β.app (op U) x = β.app (op U) x' →
      ∃ (r : Under i) (b : t ⟶ r),
        (θ r b).app (op U) x = (θ r b).app (op U) x' := by
  classical
  intro x x' h
  have : K.IsLeftKanExtension β := hβ
  let C := CostructuredArrow (V.ι.app t.right).toFunctor.op
    (op ((V.ι.app t.right).toFunctor.obj U))
  let L : C ⥤ AddCommGrpCat.{u} := CostructuredArrow.proj _ _ ⋙ A t
  let c := (Functor.LeftExtension.mk K β).coconeAt
    (op ((V.ι.app t.right).toFunctor.obj U))
  have hc : IsColimit c := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
    K β (op ((V.ι.app t.right).toFunctor.obj U))
  let o : C := CostructuredArrow.mk (𝟙 (op ((V.ι.app t.right).toFunctor.obj U)))
  have hinj : Function.Injective (AddCommGrpCat.Colimits.Quot.desc L c) := by
    apply Function.LeftInverse.injective
      (g := hc.desc (AddCommGrpCat.Colimits.toCocone L
        (AddMonoidHom.id (AddCommGrpCat.Colimits.Quot L))))
    intro z
    exact AddCommGrpCat.Colimits.Quot.desc_toCocone_desc_app L c
      (AddMonoidHom.id _) hc z
  have he : AddCommGrpCat.Colimits.Quot.ι L o x =
      AddCommGrpCat.Colimits.Quot.ι L o x' := by
    apply hinj
    rw [AddCommGrpCat.Colimits.Quot.ι_desc, AddCommGrpCat.Colimits.Quot.ι_desc]
    change (β.app (op U) ≫ K.map (𝟙 _)) x =
      (β.app (op U) ≫ K.map (𝟙 _)) x'
    change K.map (𝟙 _) (β.app (op U) x) = K.map (𝟙 _) (β.app (op U) x')
    exact congrArg (K.map (𝟙 _)) h
  have hm : DFinsupp.single o x - DFinsupp.single o x' ∈
      AddCommGrpCat.Colimits.Relations L := by
    apply (QuotientAddGroup.eq_iff_sub_mem).mp
    exact he
  let R := Σ (j j' : C), (j ⟶ j') × L.obj j
  let rel : R → DFinsupp (fun j ↦ L.obj j) := fun e ↦
    DFinsupp.single e.2.1 (L.map e.2.2.1 e.2.2.2) -
      DFinsupp.single e.1 e.2.2.2
  have hm' : DFinsupp.single o x - DFinsupp.single o x' ∈
      AddSubgroup.closure (Set.range rel) := by
    convert hm using 1
    congr 1
    ext z
    simp only [Set.mem_range, rel, R]
    constructor
    · rintro ⟨⟨j, j', f, s⟩, rfl⟩
      exact ⟨j, j', f, s, rfl⟩
    · rintro ⟨j, j', f, s, rfl⟩
      exact ⟨⟨j, j', f, s⟩, rfl⟩
  obtain ⟨n, hn⟩ := AddSubgroup.exists_finsupp_of_mem_closure_range rel _ hm'
  let objs : Finset C := insert o (n.support.biUnion fun e ↦ {e.1, e.2.1})
  let src (e : n.support) : objs := ⟨e.val.1, by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨e.val, e.property, by simp⟩⟩
  let dst (e : n.support) : objs := ⟨e.val.2.1, by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨e.val, e.property, by simp⟩⟩
  let base : objs := ⟨o, Finset.mem_insert_self _ _⟩
  obtain ⟨r, b, g, hg, hg₀⟩ := colimit_site_finite_restriction_family_lift
    J F V hobjects harrows i t U
    (fun q : objs ↦ q.val.left.unop) (fun q ↦ q.val.hom.unop)
    dst src (fun e : n.support ↦ e.val.2.2.1.left.unop)
    (fun e ↦ by
      exact congrArg Quiver.Hom.unop (CostructuredArrow.w e.val.2.2.1))
    base rfl (by simp [base, o])
  let m (q : C) : (L.obj q) →+ (A r).obj (op ((F.map b.right).toFunctor.obj U)) :=
    if hq : q ∈ objs then
      ((A r).map (g ⟨q, hq⟩).op).hom.comp ((θ r b).app q.left).hom
    else 0
  let φ := DFinsupp.sumAddHom m
  have hφ (e : n.support) : φ (rel e.val) = 0 := by
    have hs : e.val.1 ∈ objs := (src e).property
    have ht : e.val.2.1 ∈ objs := (dst e).property
    simp only [φ, rel, map_sub, DFinsupp.sumAddHom_single, m, dite_eq_left hs, dite_eq_left ht,
      sub_eq_zero]
    have hθ := (θ r b).naturality e.val.2.2.1.left
    have htri := hg e
    have hh := ConcreteCategory.congr_hom hθ e.val.2.2.2
    change (A r).map (g (dst e)).op
        ((θ r b).app e.val.2.1.left (L.map e.val.2.2.1 e.val.2.2.2)) =
      (A r).map (g (src e)).op ((θ r b).app e.val.1.left e.val.2.2.2)
    change (θ r b).app e.val.2.1.left ((A t).map e.val.2.2.1.left e.val.2.2.2) =
      (A r).map ((F.map b.right).toFunctor.map e.val.2.2.1.left.unop).op
        ((θ r b).app e.val.1.left e.val.2.2.2) at hh
    change (A r).map (g (dst e)).op
        ((θ r b).app e.val.2.1.left ((A t).map e.val.2.2.1.left e.val.2.2.2)) =
      (A r).map (g (src e)).op ((θ r b).app e.val.1.left e.val.2.2.2)
    rw [hh]
    change ((A r).map ((F.map b.right).toFunctor.map e.val.2.2.1.left.unop).op ≫
      (A r).map (g (dst e)).op) _ = _
    rw [← (A r).map_comp]
    have ht := congrArg Quiver.Hom.op htri
    simpa only [op_comp] using
      ConcreteCategory.congr_hom (congrArg (A r).map ht) ((θ r b).app e.val.1.left e.val.2.2.2)
  have hz : φ (DFinsupp.single o x - DFinsupp.single o x') = 0 := by
    rw [hn]
    simp only [Finsupp.sum, map_sum, map_zsmul]
    apply Finset.sum_eq_zero
    intro e he
    rw [hφ ⟨e, he⟩, zsmul_zero]
  refine ⟨r, b, ?_⟩
  have hbase : o ∈ objs := Finset.mem_insert_self _ _
  change ((θ r b).app (op U)).hom x = ((θ r b).app (op U)).hom x'
  simp only [φ, map_sub, DFinsupp.sumAddHom_single, m, dite_eq_left hbase] at hz
  change ((A r).map (g base).op).hom (((θ r b).app (op U)).hom x) -
    ((A r).map (g base).op).hom (((θ r b).app (op U)).hom x') = 0 at hz
  have : IsIso (g base) := by rw [hg₀]; infer_instance
  exact (ConcreteCategory.bijective_of_isIso ((A r).map (g base).op)).1
    (sub_eq_zero.mp hz)


end CategoryTheory
