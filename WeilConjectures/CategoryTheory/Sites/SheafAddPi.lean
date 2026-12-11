/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Finite powers of sheaves of abelian groups with sections the families of sections

For a sheaf `F` of abelian groups and a finite type `ι`, the sheaf `Sheaf.addPi F ι` has sections
`ι → F(U)`. It comes with the coordinate projections and inclusions, and it preserves cokernels.

## Main definitions

* `CategoryTheory.Sheaf.addPi`: the sheaf `U ↦ (ι → F(U))`.
* `CategoryTheory.Sheaf.addPiMap`: its functoriality.

## Main statements

* `CategoryTheory.Sheaf.isColimitAddPiCokernelCofork`: `addPi` preserves cokernels.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The presheaf `U ↦ (ι → F(U))`. -/
@[simps]
abbrev addPiPresheaf (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (ι : Type (max u v)) :
    Cᵒᵖ ⥤ AddCommGrpCat.{max u v} where
  obj U := AddCommGrpCat.of (ι → F.obj U)
  map f := AddCommGrpCat.ofHom ((F.map f).hom.compLeft ι)
  map_id U := by
    ext x i
    exact ConcreteCategory.congr_hom (F.map_id U) (x i)
  map_comp f g := by
    ext x i
    exact ConcreteCategory.congr_hom (F.map_comp f g) (x i)

/-- The sheaf `U ↦ (ι → F(U))`. -/
abbrev addPi (F : Sheaf J AddCommGrpCat.{max u v}) (ι : Type (max u v)) :
    Sheaf J AddCommGrpCat.{max u v} where
  obj := addPiPresheaf F.obj ι
  property := by
    rw [Presheaf.isSheaf_iff_isSheaf_forget
      (s := forget AddCommGrpCat.{max u v})]
    let e : (F.obj ⋙ forget AddCommGrpCat) ⋙ coyoneda.obj (op ι) ≅
        addPiPresheaf F.obj ι ⋙ forget AddCommGrpCat :=
      NatIso.ofComponents (fun U ↦ TypeCat.homEquiv.toIso) (fun _ ↦ rfl)
    exact (Presheaf.isSheaf_of_iso_iff e).1 (Presheaf.isSheaf_comp_of_isSheaf J _ _
      ((Presheaf.isSheaf_iff_isSheaf_forget (s := forget AddCommGrpCat.{max u v}) J
        F.obj).1 F.property))

theorem sum_hom_app_apply {F G : Sheaf J AddCommGrpCat.{max u v}} {ι : Type*} (s : Finset ι)
    (f : ι → (F ⟶ G)) (U : Cᵒᵖ) (x : F.obj.obj U) :
    (∑ i ∈ s, f i).hom.app U x = ∑ i ∈ s, (f i).hom.app U x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Sheaf.Hom.add_app]
    change (f a).hom.app U x + (∑ i ∈ s, f i).hom.app U x = _
    rw [ih]

/-- The functoriality of `addPi`. -/
def addPiMap {F G : Sheaf J AddCommGrpCat.{max u v}} (φ : F ⟶ G) (ι : Type (max u v)) :
    addPi F ι ⟶ addPi G ι where
  hom :=
    { app U := AddCommGrpCat.ofHom ((φ.hom.app U).hom.compLeft ι)
      naturality U V f := by
        ext x i
        exact ConcreteCategory.congr_hom (φ.hom.naturality f) (x i) }

@[simp]
theorem addPiMap_hom_app_apply {F G : Sheaf J AddCommGrpCat.{max u v}} (φ : F ⟶ G)
    (ι : Type (max u v)) (U : Cᵒᵖ) (x : ι → F.obj.obj U) (i : ι) :
    (addPiMap φ ι).hom.app U x i = φ.hom.app U (x i) :=
  rfl

/-- The coordinate projection `addPi F ι ⟶ F`. -/
def addPiProj (F : Sheaf J AddCommGrpCat.{max u v}) {ι : Type (max u v)} (i : ι) :
    addPi F ι ⟶ F where
  hom :=
    { app U := AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ : ι ↦ F.obj.obj U) i)
      naturality _ _ _ := rfl }

@[simp]
theorem addPiProj_hom_app_apply (F : Sheaf J AddCommGrpCat.{max u v}) {ι : Type (max u v)}
    (i : ι) (U : Cᵒᵖ) (x : ι → F.obj.obj U) : (addPiProj F i).hom.app U x = x i :=
  rfl

/-- The coordinate inclusion `F ⟶ addPi F ι`. -/
def addPiSingle (F : Sheaf J AddCommGrpCat.{max u v}) {ι : Type (max u v)} [DecidableEq ι]
    (i : ι) : F ⟶ addPi F ι where
  hom :=
    { app U := AddCommGrpCat.ofHom (AddMonoidHom.single (fun _ : ι ↦ F.obj.obj U) i)
      naturality U V f := by
        ext x j
        change Pi.single (M := fun _ ↦ F.obj.obj V) i (F.obj.map f x) j =
          F.obj.map f (Pi.single (M := fun _ ↦ F.obj.obj U) i x j)
        by_cases h : j = i
        · subst h
          simp
        · simp [h] }

@[simp]
theorem addPiSingle_hom_app_apply (F : Sheaf J AddCommGrpCat.{max u v}) {ι : Type (max u v)}
    [DecidableEq ι] (i : ι) (U : Cᵒᵖ) (x : F.obj.obj U) :
    (addPiSingle F i).hom.app U x = Pi.single (M := fun _ ↦ F.obj.obj U) i x :=
  rfl

theorem sum_addPiProj_comp_addPiSingle (F : Sheaf J AddCommGrpCat.{max u v})
    {ι : Type (max u v)} [Fintype ι] [DecidableEq ι] :
    ∑ i : ι, addPiProj F i ≫ addPiSingle F i = 𝟙 (addPi F ι) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  rw [sum_hom_app_apply]
  change ∑ i, Pi.single (M := fun _ ↦ F.obj.obj U) i (x i) = x
  exact Finset.univ_sum_single x

theorem addPiSingle_comp_addPiMap {F G : Sheaf J AddCommGrpCat.{max u v}} (φ : F ⟶ G)
    {ι : Type (max u v)} [DecidableEq ι] (i : ι) :
    addPiSingle F i ≫ addPiMap φ ι = φ ≫ addPiSingle G i := by
  apply Sheaf.hom_ext
  ext U x j
  change φ.hom.app U (Pi.single (M := fun _ ↦ F.obj.obj U) i x j) =
    Pi.single (M := fun _ ↦ G.obj.obj U) i (φ.hom.app U x) j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem addPiMap_comp_addPiProj {F G : Sheaf J AddCommGrpCat.{max u v}} (φ : F ⟶ G)
    {ι : Type (max u v)} (i : ι) : addPiMap φ ι ≫ addPiProj G i = addPiProj F i ≫ φ :=
  rfl

/-- `addPi` preserves cokernels. -/
def isColimitAddPiCokernelCofork {F G H : Sheaf J AddCommGrpCat.{max u v}} {f : F ⟶ G}
    {π : G ⟶ H} {w : f ≫ π = 0} (h : IsColimit (CokernelCofork.ofπ π w)) (ι : Type (max u v))
    [Fintype ι] [DecidableEq ι] :
    IsColimit (CokernelCofork.ofπ (f := addPiMap f ι) (addPiMap π ι) (by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      funext i
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun φ ↦ φ.hom) w) U)
        (x i))) := by
  have hπ : Epi π := Cofork.IsColimit.epi h
  have hz (i : ι) {T : Sheaf J AddCommGrpCat.{max u v}} (t : addPi G ι ⟶ T)
      (ht : addPiMap f ι ≫ t = 0) : f ≫ addPiSingle G i ≫ t = 0 := by
    rw [← Category.assoc, ← addPiSingle_comp_addPiMap, Category.assoc, ht, comp_zero]
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun {T} t ht ↦ ∑ i, addPiProj H i ≫ h.desc (CokernelCofork.ofπ _ (hz i t ht)))
    (fun {T} t ht ↦ ?_) (fun {T} t ht d hd ↦ ?_)
  · rw [Preadditive.comp_sum]
    conv_rhs => rw [← Category.id_comp t, ← sum_addPiProj_comp_addPiSingle,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Category.assoc, addPiMap_comp_addPiProj, Category.assoc]
    erw [h.fac (CokernelCofork.ofπ _ (hz i t ht)) WalkingParallelPair.one]
    simp
  · rw [← Category.id_comp d, ← sum_addPiProj_comp_addPiSingle, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Category.assoc]
    congr 1
    apply hπ.left_cancellation
    erw [h.fac (CokernelCofork.ofπ _ (hz i t ht)) WalkingParallelPair.one]
    change π ≫ addPiSingle H i ≫ d = addPiSingle G i ≫ t
    rw [← hd, ← Category.assoc, ← addPiSingle_comp_addPiMap, Category.assoc]

end CategoryTheory.Sheaf
