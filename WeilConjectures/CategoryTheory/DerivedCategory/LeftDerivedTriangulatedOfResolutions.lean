/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedCommShift
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTriangulated
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Left derived functors computed on a resolving class closed under cones are triangulated

Let `F : K(A) ⥤ D` be a triangulated functor and `LF : D(A) ⥤ D` its left derived functor,
with the shift structure of `Functor.IsLeftDerivedFunctor.commShift`. If every complex has a
quasi-isomorphic resolution in a class of complexes which is closed under mapping cones and on
which the counit is invertible, then `LF` is triangulated.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Functor

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  (LF : DerivedCategory A ⥤ D) (ε : DerivedCategory.Qh ⋙ LF ⟶ F)
  [LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]

/-- A left derived functor computed on a resolving class closed under mapping cones is
triangulated, for the shift structure induced by the derived functor. -/
theorem isTriangulated_leftDerived_of_resolutions (P : CochainComplex A ℤ → Prop)
    (hres : ∀ K : CochainComplex A ℤ, ∃ (K' : CochainComplex A ℤ) (s : K' ⟶ K),
      P K' ∧ QuasiIso s)
    (hcone : ∀ (K L : CochainComplex A ℤ) (f : K ⟶ L), P K → P L →
      P (CochainComplex.mappingCone f))
    (hε : ∀ K : CochainComplex A ℤ, P K →
      IsIso (ε.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K))) :
    letI := IsLeftDerivedFunctor.commShift LF ε
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
    LF.IsTriangulated := by
  let := IsLeftDerivedFunctor.commShift LF ε
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
  have := IsLeftDerivedFunctor.natTrans_commShift LF ε
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
  let Q := DerivedCategory.Qh (C := A)
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  refine isTriangulated_of_rightExtension LF ε ?_
  intro X Z f
  obtain ⟨Z₁, z, hZ₁, hz⟩ := hres (q.objPreimage (Q.objPreimage Z))
  let eZ : Q.obj (q.obj Z₁) ≅ Z :=
    Localization.isoOfHom Q (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (q.map z)
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff z).2 hz) ≪≫
      Q.mapIso (q.objObjPreimageIso _) ≪≫ Q.objObjPreimageIso Z
  let eX : Q.obj (Q.objPreimage X) ≅ X := Q.objObjPreimageIso X
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (eX.hom ≫ f ≫ eZ.inv)
  obtain ⟨X₂, x, hX₂, hx⟩ := hres (q.objPreimage φ.X')
  obtain ⟨g, hg⟩ := q.map_surjective ((q.objObjPreimageIso φ.X').hom ≫ φ.f)
  have hmem : HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
      (q.map x ≫ (q.objObjPreimageIso φ.X').hom ≫ φ.s) :=
    MorphismProperty.comp_mem _ _ _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff x).2 hx)
      (MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) φ.hs)
  have h₁ : Q.map φ.s ≫ eX.hom ≫ f = Q.map φ.f ≫ eZ.hom := by
    rw [← φ.map_s_comp_map Q (Localization.inverts Q _), ← hφ]
    simp
  refine ⟨CochainComplex.mappingCone.triangleh (x ≫ g),
    HomotopyCategory.mappingCone_triangleh_distinguished _, hε _ hX₂, hε _ hZ₁,
    hε _ (hcone _ _ _ hX₂ hZ₁), ⟨Arrow.isoMk (Localization.isoOfHom Q _ _ hmem ≪≫ eX) eZ ?_⟩⟩
  dsimp [CochainComplex.mappingCone.triangleh]
  simp only [CochainComplex.mappingCone.triangle_mor₁, Functor.map_comp,
    Localization.isoOfHom_hom, Category.assoc, h₁]
  erw [hg, Functor.map_comp]
  simp only [Category.assoc]
  rfl

end CategoryTheory.Functor
