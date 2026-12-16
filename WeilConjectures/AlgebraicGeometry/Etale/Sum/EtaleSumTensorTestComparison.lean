/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.Etale.LowerShriek.EtaleMap
public import WeilConjectures.AlgebraicGeometry.EtaleConstantRingModuleEquivalence
public import WeilConjectures.CategoryTheory.Site.SiteConstantModuleHomSupplement
public import WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
public import WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
public import WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
public import Mathlib.Algebra.Homology.Additive

/-! # Acyclic tensor tests for étale sum extension

## References

* Stacks Project, More on Étale Cohomology, Tag 0GKF
* Stacks Project, Modules on Sites, Tags 03CV, 093I
* Stacks Project, Homology, Tag 012Z
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- Sum extension on modules over the constant commutative ring sheaf, constructed
by restriction to constant scalars and the published realization functor. -/
def etaleSumTensorTestExtension {U X : Scheme.{u}} (f : U ⟶ X) (hf : Etale f)
    (A : Type (u + 1)) [CommRing A] :
    SheafOfModules.{u + 1} ((sheafCompose U.smallEtaleTopology
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
      ((constantSheaf U.smallEtaleTopology CommRingCat.{u + 1}).obj (CommRingCat.of A))) ⥤
    SheafOfModules.{u + 1} ((sheafCompose X.smallEtaleTopology
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
      ((constantSheaf X.smallEtaleTopology CommRingCat.{u + 1}).obj (CommRingCat.of A))) :=
  SheafOfModules.pushforward.{u + 1} (F := 𝟭 U.Etale)
      (constantModuleHomRingIso U.smallEtaleTopology A).hom ⋙
    etaleConstantModuleRestrictionFunctor U A ⋙
    Etale.etaleLowerShriek (ModuleCat.{u + 1} A) f hf ⋙
    etaleConstantModuleFunctor X A ⋙
    SheafOfModules.pushforward.{u + 1} (F := 𝟭 X.Etale)
      (constantModuleHomRingIso X.smallEtaleTopology A).inv

set_option backward.isDefEq.respectTransparency false in
private theorem constantRingTransport_equivalence (T : Scheme.{u})
    (A : Type (u + 1)) [CommRing A] :
    (SheafOfModules.pushforward.{u + 1} (J := T.smallEtaleTopology)
      (K := T.smallEtaleTopology) (F := 𝟭 T.Etale)
      (S := (constantSheaf T.smallEtaleTopology RingCat.{u + 1}).obj (RingCat.of A))
      (R := (sheafCompose T.smallEtaleTopology
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
          ((constantSheaf T.smallEtaleTopology CommRingCat.{u + 1}).obj (CommRingCat.of A)))
      (constantModuleHomRingIso T.smallEtaleTopology A).hom).IsEquivalence ∧
    (SheafOfModules.pushforward.{u + 1} (J := T.smallEtaleTopology)
      (K := T.smallEtaleTopology) (F := 𝟭 T.Etale)
      (R := (constantSheaf T.smallEtaleTopology RingCat.{u + 1}).obj (RingCat.of A))
      (S := (sheafCompose T.smallEtaleTopology
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
          ((constantSheaf T.smallEtaleTopology CommRingCat.{u + 1}).obj (CommRingCat.of A)))
      (constantModuleHomRingIso T.smallEtaleTopology A).inv).IsEquivalence := by
  let : (CategoryTheory.Equivalence.refl (C := T.Etale)).functor.IsContinuous
      T.smallEtaleTopology T.smallEtaleTopology := by
    change (𝟭 T.Etale).IsContinuous T.smallEtaleTopology T.smallEtaleTopology
    infer_instance
  let : (CategoryTheory.Equivalence.refl (C := T.Etale)).inverse.IsContinuous
      T.smallEtaleTopology T.smallEtaleTopology := by
    change (𝟭 T.Etale).IsContinuous T.smallEtaleTopology T.smallEtaleTopology
    infer_instance
  let eT := SheafOfModules.pushforwardPushforwardEquivalence.{u + 1}
    (CategoryTheory.Equivalence.refl (C := T.Etale))
    (constantModuleHomRingIso T.smallEtaleTopology A).hom
    (constantModuleHomRingIso T.smallEtaleTopology A).inv (by
      ext W x
      simp only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
        ObjectProperty.FullSubcategory.comp_hom,
        SheafOfModules.pushforwardIdHom_hom, Functor.sheafPushforwardContinuousNatTrans_app_hom,
        ObjectProperty.ι_obj, NatTrans.comp_app, PresheafOfModules.pushforwardIdHom_app,
        Functor.whiskerRight_app, Functor.op_obj, Functor.id_obj, Opposite.op_unop, NatTrans.op_app,
        Functor.comp_map, Category.id_comp, SheafOfModules.pushforwardCompHom_hom,
        PresheafOfModules.pushforwardCompHom_app,
        RingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CategoryTheory.Equivalence.refl,
        Equivalence.counit, Iso.refl_hom, NatTrans.id_app, op_id,
        CategoryTheory.Functor.map_id]
      exact congrArg (fun f ↦ f.hom.app W x)
        (constantModuleHomRingIso T.smallEtaleTopology A).inv_hom_id.symm) (by
      ext W x
      simp only [ObjectProperty.FullSubcategory.comp_hom, SheafOfModules.pushforwardCompHom_hom,
        ObjectProperty.ι_obj, sheafCompose_obj_obj,
        Functor.sheafPushforwardContinuousNatTrans_app_hom,
        NatTrans.comp_app, PresheafOfModules.pushforwardCompHom_app, Functor.comp_obj,
        Functor.op_obj, Functor.id_obj, Opposite.op_unop, Functor.whiskerRight_app, NatTrans.op_app,
        Category.assoc, RingCat.hom_comp, CommRingCat.forgetToRingCat_obj, RingHom.coe_comp,
        Function.comp_apply, SheafOfModules.pushforwardIdHom_hom,
        PresheafOfModules.pushforwardIdHom_app, RingCat.hom_id, CategoryTheory.Equivalence.refl,
        Equivalence.unit, Iso.refl_hom, NatTrans.id_app, op_id,
        CategoryTheory.Functor.map_id]
      exact congrArg (fun f ↦ f.hom.app W x)
        (constantModuleHomRingIso T.smallEtaleTopology A).hom_inv_id)
  exact ⟨eT.isEquivalence_functor, eT.isEquivalence_inverse⟩

set_option backward.isDefEq.respectTransparency false in
/-- The transported sum extension is exact. -/
theorem etaleSumTensorTestExtension_exact {U X : Scheme.{u}} (f : U ⟶ X) (hf : Etale f)
    (A : Type (u + 1)) [CommRing A] :
    exactFunctor _ _ (etaleSumTensorTestExtension f hf A)   := by
  let := etaleConstantModuleFunctor_isEquivalence X A
  let : (etaleConstantModuleRestrictionFunctor U A).IsEquivalence :=
    Functor.IsEquivalence.mk' (etaleConstantModuleFunctor U A)
      (etaleConstantModuleCounitIso U A).symm (etaleConstantModuleUnitIso U A).symm
  let := (constantRingTransport_equivalence U A).1
  let := (constantRingTransport_equivalence X A).2
  let := (Etale.etaleLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} A) f hf).isLeftAdjoint
  apply (exactFunctor_iff _).mpr
  constructor <;> dsimp only [etaleSumTensorTestExtension] <;> infer_instance

/-- Apply the exact transported extension degreewise. -/
def etaleSumTensorTestComplexExtension {U X : Scheme.{u}} (f : U ⟶ X) (hf : Etale f)
    (A : Type (u + 1)) [CommRing A] :=
  let h := etaleSumTensorTestExtension_exact f hf A
  let : PreservesFiniteLimits (etaleSumTensorTestExtension f hf A) := h.1
  let := Functor.additive_of_preserves_binary_products (etaleSumTensorTestExtension f hf A)
  (etaleSumTensorTestExtension f hf A).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Modules over the canonical constant commutative ring sheaf. -/
abbrev EtaleSumTensorTestModule (T : Scheme.{u}) (A : Type (u + 1)) [CommRing A] :=
  SheafOfModules.{u + 1} ((sheafCompose T.smallEtaleTopology
    (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
    ((constantSheaf T.smallEtaleTopology CommRingCat.{u + 1}).obj (CommRingCat.of A)))

/-- The canonical realization of constant-coefficient module sheaves. -/
def etaleSumTensorTestRealization (T : Scheme.{u}) (A : Type (u + 1)) [CommRing A] :
    Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} A) ⥤ EtaleSumTensorTestModule T A :=
  etaleConstantModuleFunctor T A ⋙
    SheafOfModules.pushforward.{u + 1} (F := 𝟭 T.Etale)
      (constantModuleHomRingIso T.smallEtaleTopology A).inv

/-- The canonical realization is an equivalence: both its constant-scalar functor and
its transport along a ring isomorphism are equivalences. -/
theorem etaleSumTensorTestRealization_isEquivalence (T : Scheme.{u})
    (A : Type (u + 1)) [CommRing A] :
    (etaleSumTensorTestRealization T A).IsEquivalence := by
  let := etaleConstantModuleFunctor_isEquivalence T A
  let := (constantRingTransport_equivalence T A).2
  dsimp only [etaleSumTensorTestRealization]
  infer_instance

/-- Realization applied degreewise to an unbounded complex. -/
def etaleSumTensorTestRealizationComplex (T : Scheme.{u}) (A : Type (u + 1))
    [CommRing A] :=
  letI := etaleConstantModuleFunctor_isEquivalence T A
  haveI : (etaleConstantModuleFunctor T A).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  haveI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 T.Etale)
      (constantModuleHomRingIso T.smallEtaleTopology A).inv).PreservesZeroMorphisms :=
    ⟨fun _ _ ↦ rfl⟩
  (etaleConstantModuleFunctor T A ⋙
    SheafOfModules.pushforward.{u + 1} (F := 𝟭 T.Etale)
      (constantModuleHomRingIso T.smallEtaleTopology A).inv).mapHomologicalComplex
        (ComplexShape.up ℤ)

/-- The actual direct-sum total tensor, with Koszul differential. -/
def etaleSumTensorTestTotal (T : Scheme.{u}) (A : Type (u + 1)) [CommRing A]
    (B P : CochainComplex (EtaleSumTensorTestModule T A) ℤ) :=
  let R := (constantSheaf T.smallEtaleTopology CommRingCat.{u + 1}).obj (CommRingCat.of A)
  letI := SheafOfModules.isMonoidal_W_independentCoefficients R
  letI := SheafOfModules.monoidalCategory R
  letI := SheafOfModules.preservesZeroMorphisms_curriedTensor_independentCoefficients R
  letI := SheafOfModules.preservesZeroMorphisms_curriedTensor_obj_independentCoefficients R
  CochainComplex.mapBifunctor B P (MonoidalCategory.curriedTensor _)

end AlgebraicGeometry.Scheme
