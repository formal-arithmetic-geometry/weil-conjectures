/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.SixFunctors.Etale.Derived.Invertible
public import WeilConjectures.SixFunctors.Etale.Derived.TensorStructure
import WeilConjectures.AlgebraicGeometry.EtaleSingleCochainMonoidal

/-! # Associativity and unit laws of the canonical degree-zero tensor comparison -/

@[expose] public section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

universe u uB
open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Etale

attribute [local instance] SymmetricCategory.toBraidedCategory
attribute [local instance] sheafMonoidalCategory sheafBraidedCategory sheafMonoidalClosed

variable {B : Type uB} [Category.{u + 1} B] [Abelian B]
  [IsGrothendieckAbelian.{u + 1} B] [MonoidalCategory B] [MonoidalPreadditive B]
  [SymmetricCategory B] [MonoidalClosed B] [Abelian.HasFunctorialFlatResolution B]
  {X : AlgebraicGeometry.Scheme.{u}}

@[irreducible]
private noncomputable def singleIsoQh :
    DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology B) 0 ≅
      HomologicalComplex.single _ (.up ℤ) 0 ⋙ HomotopyCategory.quotient _ (.up ℤ) ⋙
        DerivedCategory.Qh :=
  DerivedCategory.singleFunctorIsoCompQ _ 0 ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso _).symm

private lemma singleTensorator_eq_transport
    (ms : (HomologicalComplex.single (Sheaf X.smallEtaleTopology B) (.up ℤ) 0).Monoidal)
    (hms : ∀ L M : Sheaf X.smallEtaleTopology B, letI := ms
      Functor.LaxMonoidal.μ
          (HomologicalComplex.single (Sheaf X.smallEtaleTopology B) (.up ℤ) 0) L M =
        (CochainComplex.singleTensorSingleIso L M).hom)
    (A C : Sheaf X.smallEtaleTopology B) (hA : ObjectProperty.flat A) :
    letI := ms
    let e := singleIsoQh (B := B) (X := X)
    letI := Functor.LaxMonoidal.transport e.symm
    (singleFunctorObjTensorIso A C hA).hom =
      Functor.LaxMonoidal.μ (DerivedCategory.singleFunctor _ 0) A C := by
  dsimp only
  let := ms
  let sg := HomologicalComplex.single (Sheaf X.smallEtaleTopology B) (.up ℤ) 0
  let e := singleIsoQh (B := B) (X := X)
  let ls := Functor.LaxMonoidal.transport e.symm
  rw [Functor.LaxMonoidal.transport_μ e.symm]
  simp only [Functor.LaxMonoidal.comp_μ, hms, Category.assoc]
  change (singleFunctorObjTensorIso A C hA).hom =
    (e.hom.app A ⊗ₘ e.hom.app C) ≫
      Functor.LaxMonoidal.μ DerivedCategory.Qh
        ((HomotopyCategory.quotient _ (.up ℤ)).obj (sg.obj A))
        ((HomotopyCategory.quotient _ (.up ℤ)).obj (sg.obj C)) ≫
      DerivedCategory.Qh.map (Functor.LaxMonoidal.μ
        (HomotopyCategory.quotient _ (.up ℤ)) (sg.obj A) (sg.obj C)) ≫
      (HomotopyCategory.quotient _ (.up ℤ) ⋙ DerivedCategory.Qh).map
        (CochainComplex.singleTensorSingleIso A C).hom ≫ e.inv.app (A ⊗ C)
  dsimp [singleFunctorObjTensorIso, DerivedCategory.singleFunctorObjIsoQh,
    CochainComplex.singleTensorSingleIso, e, singleIsoQh, sg]
  simp [CochainComplex.singleTensorSingleIso, singleIsoQh, Functor.map_comp, Category.assoc]

/-- The canonical flat single tensorators preserve the associator (Stacks, Tags 06YQ and 06YU). -/
theorem singleFunctorObjTensorIso_associativity
    (L M N : Sheaf X.smallEtaleTopology B)
    (hL : ObjectProperty.flat L) (hM : ObjectProperty.flat M) :
    (singleFunctorObjTensorIso L M hL).hom ▷
        ((DerivedCategory.singleFunctor _ 0).obj N) ≫
      (singleFunctorObjTensorIso (L ⊗ M) N (ObjectProperty.prop_tensor hL hM)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (α_ L M N).hom =
    (derivedTensorAssociator B X _ _ _).hom ≫
      (DerivedCategory.singleFunctor _ 0).obj L ◁
        (singleFunctorObjTensorIso M N hM).hom ≫
      (singleFunctorObjTensorIso L (M ⊗ N) hL).hom := by
  obtain ⟨ms, hms⟩ := exists_singleCochainMonoidal (C := Sheaf X.smallEtaleTopology B)
  let := ms
  let sg := HomologicalComplex.single (Sheaf X.smallEtaleTopology B) (.up ℤ) 0
  let e := singleIsoQh (B := B) (X := X)
  let ls := Functor.LaxMonoidal.transport e.symm
  have fac (A C : Sheaf X.smallEtaleTopology B) (hA : ObjectProperty.flat A) :
      (singleFunctorObjTensorIso A C hA).hom =
        Functor.LaxMonoidal.μ (DerivedCategory.singleFunctor _ 0) A C :=
    singleTensorator_eq_transport ms hms A C hA
  rw [fac L M hL, fac (L ⊗ M) N (ObjectProperty.prop_tensor hL hM),
    fac M N hM, fac L (M ⊗ N) hL, derivedTensorAssociator_eq]
  exact Functor.LaxMonoidal.associativity _ L M N

private lemma ε_singleFunctor_transport
    (ms : (HomologicalComplex.single (Sheaf X.smallEtaleTopology B) (.up ℤ) 0).Monoidal)
    (hε : letI := ms
      Functor.LaxMonoidal.ε (HomologicalComplex.single (Sheaf X.smallEtaleTopology B) (.up ℤ) 0) =
        𝟙 _) :
    letI := ms
    let e := singleIsoQh (B := B) (X := X)
    letI := Functor.LaxMonoidal.transport e.symm
    Functor.LaxMonoidal.ε (DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology B) 0) =
      (singleFunctorObjUnitIso B X).inv := by
  dsimp only
  let := ms
  let e := singleIsoQh (B := B) (X := X)
  rw [Functor.LaxMonoidal.transport_ε e.symm]
  simp only [Functor.LaxMonoidal.comp_ε, hε]
  simp [e, singleIsoQh, singleFunctorObjUnitIso, DerivedCategory.singleFunctorObjIsoQh]

/-- The left unit law of the canonical flat single tensorators. -/
@[reassoc]
theorem singleFunctorObjTensorIso_leftUnitor (M : Sheaf X.smallEtaleTopology B) :
    (singleFunctorObjTensorIso (𝟙_ _) M (ObjectProperty.prop_unit _)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (λ_ M).hom =
    (singleFunctorObjUnitIso B X).hom ▷ _ ≫ (λ_ _).hom := by
  obtain ⟨ms, hms, hε⟩ := exists_singleCochainMonoidal_ε (C := Sheaf X.smallEtaleTopology B)
  let := ms
  let e := singleIsoQh (B := B) (X := X)
  let ls := Functor.LaxMonoidal.transport e.symm
  have fac := singleTensorator_eq_transport ms hms (𝟙_ _) M (ObjectProperty.prop_unit _)
  have hε' := ε_singleFunctor_transport ms hε
  have hu := Functor.LaxMonoidal.left_unitality (DerivedCategory.singleFunctor _ 0) M
  dsimp only at fac hε'
  rw [fac, hu, hε', ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- The right unit law of the canonical flat single tensorators. -/
@[reassoc]
theorem singleFunctorObjTensorIso_rightUnitor (L : Sheaf X.smallEtaleTopology B)
    (hL : ObjectProperty.flat L) :
    (singleFunctorObjTensorIso L (𝟙_ _) hL).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (ρ_ L).hom =
    _ ◁ (singleFunctorObjUnitIso B X).hom ≫ (ρ_ _).hom := by
  obtain ⟨ms, hms, hε⟩ := exists_singleCochainMonoidal_ε (C := Sheaf X.smallEtaleTopology B)
  let := ms
  let e := singleIsoQh (B := B) (X := X)
  let ls := Functor.LaxMonoidal.transport e.symm
  have fac := singleTensorator_eq_transport ms hms L (𝟙_ _) hL
  have hε' := ε_singleFunctor_transport ms hε
  have hu := Functor.LaxMonoidal.right_unitality (DerivedCategory.singleFunctor _ 0) L
  dsimp only at fac hε'
  rw [fac, hu, hε', ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

end AlgebraicGeometry.Etale
