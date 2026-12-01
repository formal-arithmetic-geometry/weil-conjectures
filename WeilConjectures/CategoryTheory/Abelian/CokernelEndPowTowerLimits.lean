/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import WeilConjectures.CategoryTheory.Abelian.CokernelEndPowTower

/-!
# Limits of towers of cokernels of powers of an endomorphism

Let `φ` be an endomorphism of an object `A`. This file proves two facts about the cone
`CategoryTheory.Limits.cokernelEndPowTowerCone φ` of projections `A ⟶ A/φⁿ`:

* a functor `F` preserving cokernels maps the tower of `φ` to the tower of `F(φ)`, so that
  the image of the cone under `F` is a limit cone if and only if the cone of `F(φ)` is
  (`CategoryTheory.Limits.isLimitCokernelEndPowTowerConeMapEquiv`);
* in a preadditive category, if the cones of finitely many endomorphisms `φ i` are limit cones,
  then so is the cone of their biproduct
  (`CategoryTheory.Limits.isLimitCokernelEndPowTowerConeBiproductMap`), the reduction of the
  biproduct being the biproduct of the reductions
  (`CategoryTheory.Limits.cokernelEndPowBiproductIso`).
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Limits

section Functor

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasCokernels C] [HasCokernels D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
  [PreservesColimitsOfShape WalkingParallelPair F] {A : C} (φ : End A)

omit [HasZeroMorphisms C] [HasZeroMorphisms D] [HasCokernels C] [HasCokernels D]
  [F.PreservesZeroMorphisms] [PreservesColimitsOfShape WalkingParallelPair F] in
lemma mapEnd_pow_asHom (n : ℕ) : (Functor.mapEnd A F φ ^ n).asHom = F.map (φ ^ n).asHom := by
  rw [← map_pow]
  rfl

/-- The comparison `F(A/φⁿ) ≅ F(A)/F(φ)ⁿ` of the reductions modulo the powers of `φ`. -/
noncomputable def cokernelEndPowMapIso (n : ℕ) :
    F.obj (cokernel (φ ^ n).asHom) ≅ cokernel (Functor.mapEnd A F φ ^ n).asHom :=
  PreservesCokernel.iso F _ ≪≫ cokernelIsoOfEq (mapEnd_pow_asHom F φ n).symm

@[reassoc (attr := simp)]
lemma map_cokernel_π_cokernelEndPowMapIso_hom (n : ℕ) :
    F.map (cokernel.π (φ ^ n).asHom) ≫ (cokernelEndPowMapIso F φ n).hom =
      cokernel.π (Functor.mapEnd A F φ ^ n).asHom := by
  simp [cokernelEndPowMapIso]

@[reassoc (attr := simp)]
lemma cokernel_π_cokernelEndPowMapIso_inv (n : ℕ) :
    cokernel.π (Functor.mapEnd A F φ ^ n).asHom ≫ (cokernelEndPowMapIso F φ n).inv =
      F.map (cokernel.π (φ ^ n).asHom) := by
  rw [Iso.comp_inv_eq, map_cokernel_π_cokernelEndPowMapIso_hom]

@[reassoc]
lemma map_cokernelEndPowTransition_comp_cokernelEndPowMapIso_hom (n : ℕ) :
    F.map (cokernelEndPowTransition φ n) ≫ (cokernelEndPowMapIso F φ n).hom =
      (cokernelEndPowMapIso F φ (n + 1)).hom ≫
        cokernelEndPowTransition (Functor.mapEnd A F φ) n := by
  rw [← cancel_epi (cokernelEndPowMapIso F φ (n + 1)).inv]
  refine coequalizer.hom_ext ?_
  simp [← Functor.map_comp_assoc]

/-- The comparison map from the image under `F` of the tower `n ↦ A/φⁿ` to the tower
`n ↦ F(A)/F(φ)ⁿ`. -/
noncomputable def cokernelEndPowTowerCompHom :
    cokernelEndPowTower φ ⋙ F ⟶ cokernelEndPowTower (Functor.mapEnd A F φ) :=
  NatTrans.ofOpSequence (fun n ↦ (cokernelEndPowMapIso F φ n).hom) fun n ↦ by
    simp only [Functor.comp_map, cokernelEndPowTower_map_succ]
    exact map_cokernelEndPowTransition_comp_cokernelEndPowMapIso_hom F φ n

@[simp]
lemma cokernelEndPowTowerCompHom_app (n : ℕ) :
    (cokernelEndPowTowerCompHom F φ).app (Opposite.op n) = (cokernelEndPowMapIso F φ n).hom :=
  rfl

instance : IsIso (cokernelEndPowTowerCompHom F φ) :=
  have (n : ℕᵒᵖ) : IsIso ((cokernelEndPowTowerCompHom F φ).app n) :=
    (cokernelEndPowMapIso F φ n.unop).isIso_hom
  NatIso.isIso_of_isIso_app _

/-- The image under `F` of the tower `n ↦ A/φⁿ` is the tower `n ↦ F(A)/F(φ)ⁿ`. -/
noncomputable def cokernelEndPowTowerCompIso :
    cokernelEndPowTower φ ⋙ F ≅ cokernelEndPowTower (Functor.mapEnd A F φ) :=
  asIso (cokernelEndPowTowerCompHom F φ)

/-- The image under `F` of the cone `A ⟶ A/φⁿ`, transported along
`cokernelEndPowTowerCompIso`, is the cone `F(A) ⟶ F(A)/F(φ)ⁿ`. -/
noncomputable def cokernelEndPowTowerConeMapIso :
    (Cone.postcompose (cokernelEndPowTowerCompIso F φ).hom).obj
        (F.mapCone (cokernelEndPowTowerCone φ)) ≅
      cokernelEndPowTowerCone (Functor.mapEnd A F φ) :=
  Cone.ext (Iso.refl _) fun ⟨n⟩ ↦ by
    simp only [cokernelEndPowTowerCompIso, Cone.postcompose_obj_π, NatTrans.comp_app,
      Functor.mapCone_π_app, asIso_hom, cokernelEndPowTowerCone_π_app,
      cokernelEndPowTowerCompHom_app]
    exact (map_cokernel_π_cokernelEndPowMapIso_hom F φ n).trans (Category.id_comp _).symm

/-- A functor preserving cokernels maps the cone `A ⟶ A/φⁿ` to a limit cone if and only if the
cone `F(A) ⟶ F(A)/F(φ)ⁿ` is a limit cone. -/
noncomputable def isLimitCokernelEndPowTowerConeMapEquiv :
    IsLimit (F.mapCone (cokernelEndPowTowerCone φ)) ≃
      IsLimit (cokernelEndPowTowerCone (Functor.mapEnd A F φ)) :=
  (IsLimit.postcomposeHomEquiv (cokernelEndPowTowerCompIso F φ) _).symm.trans
    (IsLimit.equivIsoLimit (cokernelEndPowTowerConeMapIso F φ))

end Functor

section Biproduct

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] [HasCokernels C]
  {ι : Type*} [Finite ι] (A : ι → C) (φ : ∀ i, End (A i))

omit [HasCokernels C] in
lemma biproduct_map_end_pow_asHom (n : ℕ) :
    ((End.of (biproduct.map fun i ↦ (φ i).asHom) : End (⨁ A)) ^ n).asHom =
      biproduct.map fun i ↦ (φ i ^ n).asHom := by
  induction n with
  | zero => exact biproduct.hom_ext _ _ fun j ↦ by simp
  | succ n ih =>
    rw [pow_succ, End.mul_asHom, ih]
    exact biproduct.hom_ext _ _ fun j ↦ by simp [pow_succ]

/-- The projection `(⨁ A)/(⨁ φ)ⁿ ⟶ A i/(φ i)ⁿ`. -/
noncomputable def cokernelEndPowBiproductπ (i : ι) (n : ℕ) :
    cokernel ((End.of (biproduct.map fun i ↦ (φ i).asHom) : End (⨁ A)) ^ n).asHom ⟶
      cokernel (φ i ^ n).asHom :=
  cokernel.map _ _ (biproduct.π A i) (biproduct.π A i) (by
    simp [biproduct_map_end_pow_asHom])

@[reassoc (attr := simp)]
lemma cokernel_π_cokernelEndPowBiproductπ (i : ι) (n : ℕ) :
    cokernel.π _ ≫ cokernelEndPowBiproductπ A φ i n =
      biproduct.π A i ≫ cokernel.π (φ i ^ n).asHom :=
  cokernel.π_desc _ _ _

/-- The inclusion `A i/(φ i)ⁿ ⟶ (⨁ A)/(⨁ φ)ⁿ`. -/
noncomputable def cokernelEndPowBiproductι (i : ι) (n : ℕ) :
    cokernel (φ i ^ n).asHom ⟶
      cokernel ((End.of (biproduct.map fun i ↦ (φ i).asHom) : End (⨁ A)) ^ n).asHom :=
  cokernel.map _ _ (biproduct.ι A i) (biproduct.ι A i) (by
    simp [biproduct_map_end_pow_asHom])

@[reassoc (attr := simp)]
lemma cokernel_π_cokernelEndPowBiproductι (i : ι) (n : ℕ) :
    cokernel.π _ ≫ cokernelEndPowBiproductι A φ i n =
      biproduct.ι A i ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

lemma sum_cokernelEndPowBiproductπ_comp_ι [Fintype ι] (n : ℕ) :
    ∑ i, cokernelEndPowBiproductπ A φ i n ≫ cokernelEndPowBiproductι A φ i n = 𝟙 _ := by
  refine coequalizer.hom_ext ?_
  rw [Preadditive.comp_sum, Category.comp_id]
  simp only [cokernel_π_cokernelEndPowBiproductπ_assoc, cokernel_π_cokernelEndPowBiproductι]
  rw [Finset.sum_congr rfl fun i _ ↦ (Category.assoc _ _ _).symm, ← Preadditive.sum_comp,
    biproduct.total, Category.id_comp]

/-- Morphisms into `(⨁ A)/(⨁ φ)ⁿ` are determined by their compositions with the projections to
the `A i/(φ i)ⁿ`. -/
lemma cokernelEndPowBiproduct_hom_ext {X : C} {n : ℕ} {f g : X ⟶
      cokernel ((End.of (biproduct.map fun i ↦ (φ i).asHom) : End (⨁ A)) ^ n).asHom}
    (h : ∀ i, f ≫ cokernelEndPowBiproductπ A φ i n = g ≫ cokernelEndPowBiproductπ A φ i n) :
    f = g := by
  have := Fintype.ofFinite ι
  rw [← Category.comp_id f, ← Category.comp_id g, ← sum_cokernelEndPowBiproductπ_comp_ι,
    Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [← Category.assoc, h]

@[reassoc]
lemma cokernelEndPowTransition_comp_cokernelEndPowBiproductπ (i : ι) (n : ℕ) :
    cokernelEndPowTransition _ n ≫ cokernelEndPowBiproductπ A φ i n =
      cokernelEndPowBiproductπ A φ i (n + 1) ≫ cokernelEndPowTransition (φ i) n :=
  coequalizer.hom_ext (by simp)

/-- The projection from the tower of `⨁ φ` to the tower of `φ i`. -/
noncomputable def cokernelEndPowTowerBiproductπ (i : ι) :
    cokernelEndPowTower (End.of (biproduct.map fun i ↦ (φ i).asHom) : End (⨁ A)) ⟶
      cokernelEndPowTower (φ i) :=
  NatTrans.ofOpSequence (fun n ↦ cokernelEndPowBiproductπ A φ i n) fun n ↦ by
    simp only [cokernelEndPowTower_map_succ]
    exact cokernelEndPowTransition_comp_cokernelEndPowBiproductπ A φ i n

lemma biproduct_lift_comp_cokernel_π_comp_cokernelEndPowBiproductπ {X : C}
    (g : ∀ i, X ⟶ A i) (i : ι) (n : ℕ) :
    (biproduct.lift g ≫ cokernel.π _) ≫ cokernelEndPowBiproductπ A φ i n =
      g i ≫ cokernel.π (φ i ^ n).asHom := by
  simp

lemma comp_cokernel_π_comp_cokernelEndPowBiproductπ {X : C} (m : X ⟶ ⨁ A) (i : ι) (n : ℕ) :
    (m ≫ biproduct.π A i) ≫ cokernel.π (φ i ^ n).asHom =
      (m ≫ cokernel.π _) ≫ cokernelEndPowBiproductπ A φ i n := by
  simp

/-- If the cones `A i ⟶ A i/(φ i)ⁿ` of finitely many endomorphisms are limit cones, then so is
the cone `⨁ A ⟶ (⨁ A)/(⨁ φ)ⁿ` of their biproduct. -/
noncomputable def isLimitCokernelEndPowTowerConeBiproductMap
    (h : ∀ i, IsLimit (cokernelEndPowTowerCone (φ i))) :
    IsLimit (cokernelEndPowTowerCone (End.of (biproduct.map fun i ↦ (φ i).asHom) : End (⨁ A)))
    where
  lift s := biproduct.lift fun i ↦
    (h i).lift ((Cone.postcompose (cokernelEndPowTowerBiproductπ A φ i)).obj s)
  fac s := fun ⟨n⟩ ↦ cokernelEndPowBiproduct_hom_ext A φ fun i ↦
    (biproduct_lift_comp_cokernel_π_comp_cokernelEndPowBiproductπ A φ _ i n).trans
      ((h i).fac ((Cone.postcompose (cokernelEndPowTowerBiproductπ A φ i)).obj s) (.op n))
  uniq s m hm := biproduct.hom_ext (f := A) (m : s.pt ⟶ ⨁ A) _ fun i ↦
    ((h i).uniq ((Cone.postcompose (cokernelEndPowTowerBiproductπ A φ i)).obj s)
      (m ≫ biproduct.π A i) fun ⟨n⟩ ↦
        (comp_cokernel_π_comp_cokernelEndPowBiproductπ A φ m i n).trans
          (congrArg (· ≫ cokernelEndPowBiproductπ A φ i n) (hm (.op n)))).trans
      (biproduct.lift_π (P := s.pt) (fun j ↦
        (h j).lift ((Cone.postcompose (cokernelEndPowTowerBiproductπ A φ j)).obj s)) i).symm

section Iso

variable [Fintype ι] [DecidableEq ι]

/-- The reduction modulo `(⨁ φ)ⁿ` of a finite biproduct, as a bicone over the reductions modulo
the `(φ i)ⁿ`. -/
@[simps]
noncomputable def cokernelEndPowBiproductBicone (n : ℕ) :
    Bicone fun i ↦ cokernel (φ i ^ n).asHom where
  pt := cokernel ((End.of (biproduct.map fun i ↦ (φ i).asHom) : End (⨁ A)) ^ n).asHom
  π i := cokernelEndPowBiproductπ A φ i n
  ι i := cokernelEndPowBiproductι A φ i n
  ι_π i j := coequalizer.hom_ext (by
    by_cases h : i = j
    · subst h
      simp
    · simp [h, biproduct.ι_π_ne_assoc _ h])

/-- **The reduction of a finite biproduct is the biproduct of the reductions**:
`(⨁ A)/(⨁ φ)ⁿ ≅ ⨁ (A i/(φ i)ⁿ)`. -/
noncomputable def cokernelEndPowBiproductIso (n : ℕ) :
    cokernel ((End.of (biproduct.map fun i ↦ (φ i).asHom) : End (⨁ A)) ^ n).asHom ≅
      ⨁ fun i ↦ cokernel (φ i ^ n).asHom :=
  biproduct.uniqueUpToIso _
    (isBilimitOfTotal (cokernelEndPowBiproductBicone A φ n)
      (sum_cokernelEndPowBiproductπ_comp_ι A φ n))

end Iso

end Biproduct

end CategoryTheory.Limits
