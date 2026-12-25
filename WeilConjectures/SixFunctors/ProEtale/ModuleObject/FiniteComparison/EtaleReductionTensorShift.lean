/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.BraidingShift
public import WeilConjectures.CategoryTheory.Right.RightExactTensorShiftCancellation
public import WeilConjectures.Mathlib.CategoryTheory.Shift.Adjunction
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralShift
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.DerivedShift
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTensorBraiding
public import WeilConjectures.SmoothPurity.OrientationTransitionShift
public import WeilConjectures.Tactic.ExactModProofs
public import WeilConjectures.Tactic.TransportExact

/-!
# The tensor isomorphism of the reduction modulo `ℓⁿ` commutes with the shifts
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace CategoryTheory

namespace Functor.TensorIso

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
  [∀ X : C, ((curriedTensor C).obj X).CommShift ℤ] [∀ X : D, ((curriedTensor D).obj X).CommShift ℤ]
  {F : C ⥤ D} [F.CommShift ℤ]

/-- For a fixed `X`, the tensor isomorphism `F (X ⊗ -) ≅ F X ⊗ F -`, as a natural
transformation. -/
abbrev natTransLeft (τ : F.TensorIso) (X : C) :
    (curriedTensor C).obj X ⋙ F ⟶ F ⋙ (curriedTensor D).obj (F.obj X) :=
  (τ.app X).hom

/-- The tensor isomorphism of a composite commutes with the shifts in the second variable if
those of the factors do. -/
lemma commShift_comp_natTransLeft [∀ X : E, ((curriedTensor E).obj X).CommShift ℤ]
    (τF : F.TensorIso) {G : D ⥤ E} [G.CommShift ℤ] (τG : G.TensorIso) (X : C)
    [NatTrans.CommShift (τF.natTransLeft X) ℤ] [NatTrans.CommShift (τG.natTransLeft (F.obj X)) ℤ] :
    NatTrans.CommShift ((τF.comp τG).natTransLeft X) ℤ := by
  have h : (τF.comp τG).natTransLeft X =
      (Functor.associator _ F G).inv ≫ Functor.whiskerRight (τF.natTransLeft X) G ≫
        (Functor.associator F _ G).hom ≫ Functor.whiskerLeft F (τG.natTransLeft (F.obj X)) ≫
        (Functor.associator F G _).inv := by
    ext Y
    simp [comp]
  rw [h]
  infer_instance

/-- The tensor isomorphism of the inverse of an equivalence commutes with the shifts in the
second variable if that of the equivalence does. -/
lemma commShift_inverse_natTransLeft (e : C ≌ D) [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ]
    [e.CommShift ℤ] [∀ {X Y : D} (f : X ⟶ Y), NatTrans.CommShift ((curriedTensor D).map f) ℤ]
    (τ : e.functor.TensorIso) [∀ X, NatTrans.CommShift (τ.natTransLeft X) ℤ] (A : D) :
    NatTrans.CommShift ((inverse e τ).natTransLeft A) ℤ := by
  let i : (curriedTensor C).obj (e.inverse.obj A) ⋙ e.functor ≅
      e.functor ⋙ (curriedTensor D).obj (e.functor.obj (e.inverse.obj A)) := τ.app _
  have : NatTrans.CommShift i.hom ℤ := inferInstanceAs
    (NatTrans.CommShift (τ.natTransLeft (e.inverse.obj A)) ℤ)
  have h : Functor.whiskerRight ((inverse e τ).natTransLeft A) e.functor =
      (Functor.associator _ e.inverse e.functor).hom ≫
        Functor.whiskerLeft _ e.counitIso.hom ≫ (Functor.rightUnitor _).hom ≫
        (curriedTensor D).map (e.counitIso.inv.app A) ≫ (Functor.leftUnitor _).inv ≫
        Functor.whiskerRight e.counitIso.inv _ ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft e.inverse i.inv ≫ (Functor.associator _ _ _).inv := by
    ext B
    change e.functor.map ((inverse e τ).iso A B).hom = _
    rw [inverse, ofCompIso_iso_hom, ofIso_iso_hom]
    simp only [i, id, ofComponents]
    have hu : (e.unitIso.hom.app (e.inverse.obj A) ⊗ₘ e.unitIso.hom.app (e.inverse.obj B)) ≫
        (e.inverse.map (e.counitIso.hom.app A) ⊗ₘ e.inverse.map (e.counitIso.hom.app B)) = 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    have hu' := congrArg e.functor.map hu
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def] at hu'
    simp only [Functor.map_comp, Category.assoc, Functor.map_id] at hu'
    dsimp only [Functor.id_obj, Functor.comp_obj] at hu'
    simp [MonoidalCategory.tensorHom_def, hu']
  exact NatTrans.CommShift.of_comp_faithful (G := e.functor) (by rw [h]; infer_instance)

end Functor.TensorIso

namespace Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ X : C, ((curriedTensor C).obj X).CommShift ℤ] [∀ X : D, ((curriedTensor D).obj X).CommShift ℤ]
  {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) (δ : L.TensorIso)

/-- For a fixed `A`, the transposed tensor maps `G A ⊗ G X ⟶ G (A ⊗ X)` of an adjunction
`L ⊣ G` with a tensor isomorphism `δ` of `L`, as a natural transformation. -/
@[simps]
noncomputable def tensorTransposeNatTrans (A : D) :
    G ⋙ (curriedTensor C).obj (G.obj A) ⟶ (curriedTensor D).obj A ⋙ G where
  app X := adj.tensorTranspose δ A X
  naturality _ _ g := adj.tensorTranspose_natural_right δ A g

/-- The transposed tensor maps of an adjunction compatible with the shifts commute with the
shifts in the second variable, if the tensor isomorphism of the left adjoint does. -/
lemma commShift_tensorTransposeNatTrans [L.CommShift ℤ] [G.CommShift ℤ] [adj.CommShift ℤ]
    [∀ {X Y : D} (f : X ⟶ Y), NatTrans.CommShift ((curriedTensor D).map f) ℤ] (A : D)
    [NatTrans.CommShift (δ.natTransLeft (G.obj A)) ℤ] :
    NatTrans.CommShift (adj.tensorTransposeNatTrans δ A) ℤ :=
  NatTrans.CommShift.of_homEquiv adj
    ((Functor.associator G _ L).hom ≫ Functor.whiskerLeft G (δ.natTransLeft (G.obj A)) ≫
      (Functor.associator G L _).inv ≫
      Functor.whiskerLeft (G ⋙ L) ((curriedTensor D).map (adj.counit.app A)) ≫
      Functor.whiskerRight adj.counit _ ≫ (Functor.leftUnitor _).hom) _ (fun X ↦ by
        simp only [tensorTransposeNatTrans_app, tensorTranspose, NatTrans.comp_app,
          Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
          curriedTensor_map_app, Functor.whiskerRight_app, curriedTensor_obj_map,
          Functor.leftUnitor_hom_app, Category.id_comp,
          MonoidalCategory.tensorHom_def]
        erw [Category.comp_id]
        rfl)

end Adjunction

end CategoryTheory

namespace AlgebraicGeometry.ProEtale


/-- The tensor isomorphism of the derived equivalence `Φ` of the two finite-coefficient models
commutes with the shifts in the second variable. -/
instance commShift_finiteCoefficientDerivedEquivalenceTensorIso_natTransLeft (X : Scheme.{u})
    (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T] (K) :
    NatTrans.CommShift
      (((finiteCoefficientModEquivalence X T).functor.mapDerivedCategoryTensorIsoOfTensorIso
        (finiteCoefficientModEquivalenceTensorIso X T)).natTransLeft K) ℤ := by
  let := finiteCoefficientModEquivalenceFunctorMonoidal X T
  have := Functor.preservesFlat_of_isEquivalence_of_tensorIso _
    (finiteCoefficientModEquivalenceTensorIso X T)
  have h : ((finiteCoefficientModEquivalence X T).functor.mapDerivedCategoryTensorIsoOfTensorIso
      (finiteCoefficientModEquivalenceTensorIso X T)).natTransLeft K =
      (finiteCoefficientModEquivalence X T).functor.mapDerivedCategoryTensorComparisonApp K := by
    ext M
    have e := Functor.mapDerivedCategoryTensorIsoOfTensorIso_iso_hom _ _
      (fun A B ↦ (finiteCoefficientModEquivalenceFunctorMonoidal_δ X T A B).symm) K M
    change ((Functor.mapDerivedCategoryTensorIsoOfTensorIso _
      (finiteCoefficientModEquivalenceTensorIso X T)).iso K M).hom =
      ((finiteCoefficientModEquivalence X T).functor.mapDerivedCategoryTensorComparison.app K).app M
    exact_mod_proofs e
  rw [h]
  infer_instance

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtale.CondensedRing


open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] (E : Type) [Field E]
  [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
  [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)

section Ambient

variable (X : Over (Spec (.of k)))

/-- The tensor isomorphism of the left adjoint `Ψ = Φ⁻¹ ∘ ν^*` of the étale reading commutes with
the shifts in the second variable. -/
instance commShift_ambientEtaleReadingLeftAdjointTensorIso_natTransLeft (A) :
    NatTrans.CommShift ((ambientEtaleReadingLeftAdjointTensorIso ℓ E n X).natTransLeft A) ℤ := by
  let := commShiftTensorLeftFamily (Profinite.integersModPowRingObj ℓ E n) X.left
  let : ∀ K : DerivedCategory (Sheaf (Scheme.ProEt.topology X.left)
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))),
      ((curriedTensor _).obj K).CommShift ℤ := fun K ↦ DerivedCategory.commShiftTensorLeft _ K
  let : ∀ K : DerivedCategory (Sheaf X.left.smallEtaleTopology
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))),
      ((curriedTensor _).obj K).CommShift ℤ := fun K ↦ DerivedCategory.commShiftTensorLeft _ K
  -- Synthesizing this family inside the next application makes the kernel identify two spellings
  -- of the shift structures of the derived tensor product, which is very slow.
  have : ∀ {M N : DerivedCategory (Sheaf (Scheme.ProEt.topology X.left)
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)))} (f : M ⟶ N),
      NatTrans.CommShift ((curriedTensor _).map f) ℤ := fun _ ↦ inferInstance
  have := Functor.TensorIso.commShift_inverse_natTransLeft
    (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n))
    ((finiteCoefficientModEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategoryTensorIsoOfTensorIso
      (finiteCoefficientModEquivalenceTensorIso X.left (PadicAlgCl.integersModPow ℓ E n)))
    ((D(ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).obj A)
  have : NatTrans.CommShift (Functor.TensorIso.natTransLeft (asIso (ν^*(X.left)[ModuleCat.{u + 1}
      (integersModPowCoeff.{u} ℓ E n)]).mapDerivedCategoryTensorComparison) A) ℤ :=
    Functor.commShift_mapDerivedCategoryTensorComparisonApp _ A
  exact_mod_proofs Functor.TensorIso.commShift_comp_natTransLeft
    (asIso (ν^*(X.left)[ModuleCat.{u + 1}
      (integersModPowCoeff.{u} ℓ E n)]).mapDerivedCategoryTensorComparison)
    (Functor.TensorIso.inverse
      (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n))
      ((finiteCoefficientModEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategoryTensorIsoOfTensorIso
          (finiteCoefficientModEquivalenceTensorIso X.left (PadicAlgCl.integersModPow ℓ E n)))) A

/-- The étale reading `ρ_X = Rν_* ∘ Φ` commutes with the shifts. -/
noncomputable instance commShift_ambientEtaleReading : (ambientEtaleReading ℓ E n X).CommShift ℤ :=
  Functor.CommShift.comp _ _

/-- The adjunction `Φ⁻¹ ∘ ν^* ⊣ ρ_X` is compatible with the shifts. -/
instance commShift_ambientEtaleReadingAdjunction :
    (ambientEtaleReadingAdjunction ℓ E n X).CommShift ℤ :=
  inferInstanceAs (((derivedComparisonAdjunction
    (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) X.left).comp
      (finiteCoefficientDerivedEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E n)).symm.toAdjunction).CommShift ℤ)

/-- The lax tensor structure `ρ A ⊗ ρ B ⟶ ρ (A ⊗ B)` of the étale reading commutes with the shifts
in the second variable. -/
instance commShift_ambientEtaleReading_tensorTransposeNatTrans (A) :
    NatTrans.CommShift ((ambientEtaleReadingAdjunction ℓ E n X).tensorTransposeNatTrans
      (ambientEtaleReadingLeftAdjointTensorIso ℓ E n X) A) ℤ := by
  let := commShiftTensorLeftFamily (Profinite.integersModPowRingObj ℓ E n) X.left
  let : ∀ K : DerivedCategory (Sheaf X.left.smallEtaleTopology
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))),
      ((curriedTensor _).obj K).CommShift ℤ := fun K ↦ DerivedCategory.commShiftTensorLeft _ K
  exact Adjunction.commShift_tensorTransposeNatTrans _ _ A
end Ambient

section Reduction

variable {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom]

/-- The derived extension of scalars along `𝒪_{E,X} ⟶ (𝒪_E ⧸ ℓⁿ)_X` commutes with the shifts in
a way compatible with its counit. -/
instance commShift_leftDerivedFunctorCounit_integersModPowReduction (X : Scheme.{u}) :
    NatTrans.CommShift
      (Mod.extendScalars (integersModPowReduction X ℓ E n)).leftDerivedFunctorCounit ℤ :=
  Functor.commShift_leftDerivedFunctorCounit_of_adjunction _ _
    (Mod.extendRestrictAdjunction (integersModPowReduction X ℓ E n))

/-- The tensor isomorphism `red(K ⊗ M) ≅ red K ⊗ red M` of the condensed reduction modulo `ℓⁿ`,
for fixed `K`, as a natural transformation. -/
@[simps]
noncomputable def boundedConstructibleIntegersModPowReductionTensorNatTrans
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (curriedTensor _).obj K ⋙ (boundedConstructibleIntegersModPowReduction Y.left ℓ E n ⋙
        (boundedConstructible _).ι) ⟶
      (boundedConstructibleIntegersModPowReduction Y.left ℓ E n ⋙ (boundedConstructible _).ι) ⋙
        (curriedTensor _).obj ((boundedConstructible _).ι.obj
          ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K)) where
  app M := (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n K M).hom
  naturality _ _ g :=
    boundedConstructibleIntegersModPowReductionTensorIso_hom_natural_right ℓ E n K g

/-- The tensor isomorphism of the condensed reduction modulo `ℓⁿ` commutes with the shifts in the
second variable. -/
instance commShift_boundedConstructibleIntegersModPowReductionTensorNatTrans
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    NatTrans.CommShift (boundedConstructibleIntegersModPowReductionTensorNatTrans ℓ E n K) ℤ := by
  let := commShiftTensorLeftFamily (Profinite.integersModPowRingObj ℓ E n) Y.left
  let := commShiftTensorLeftFamily (Profinite.padicIntegersRingObj ℓ E) Y.left
  let := Mod.extendScalarsMonoidal (integersModPowReduction Y.left ℓ E n)
  let Q := boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n
  have := Functor.commShift_leftDerivedTensorComparisonLeft
    (Mod.extendScalars (integersModPowReduction Y.left ℓ E n)) K.obj
  have h : boundedConstructibleIntegersModPowReductionTensorNatTrans ℓ E n K =
      Functor.whiskerLeft _ Q.hom ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (ObjectProperty.tensorLeftCompιIso _ K).hom _ ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (boundedConstructible _).ι
          (Functor.leftDerivedTensorComparisonLeft
            (Mod.extendScalars (integersModPowReduction Y.left ℓ E n)) K.obj) ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight Q.inv _ ≫
        Functor.whiskerLeft _ ((curriedTensor _).map (Q.inv.app K)) := by
    ext M
    have hc : ∀ L, Q.hom.app L = 𝟙 _ := fun _ ↦ rfl
    have hc' : ∀ L, Q.inv.app L = 𝟙 _ := fun _ ↦ rfl
    have ht : (ObjectProperty.tensorLeftCompιIso _ K).hom.app M = 𝟙 _ := by
      simp [ObjectProperty.tensorLeftCompιIso, ObjectProperty.tensorLeftIsoLift,
        ObjectProperty.liftFullSubcategoryCompιIso]
      rfl
    simp only [boundedConstructibleIntegersModPowReductionTensorNatTrans_app,
      boundedConstructibleIntegersModPowReductionTensorIso, Iso.trans_hom, Iso.app_hom,
      Iso.symm_hom, tensorIso_inv, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
      curriedTensor_map_app, Iso.app_inv, asIso_hom, ht]
    simp [Q, hc, hc']
  rw [h]
  infer_instance


/-- The lax tensor maps `ρ A ⊗ ρ B ⟶ ρ (A ⊗ B)` of the étale reading at reductions modulo `ℓⁿ`,
for a fixed `A = red K`, as a natural isomorphism. -/
noncomputable def ambientEtaleReadingTensorMapReductionIso
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructibleIntegersModPowReduction Y.left ℓ E n ⋙ (boundedConstructible _).ι) ⋙
        (ambientEtaleReading ℓ E n Y ⋙ (curriedTensor _).obj ((ambientEtaleReading ℓ E n Y).obj
          ((boundedConstructible _).ι.obj
            ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K)))) ≅
      (boundedConstructibleIntegersModPowReduction Y.left ℓ E n ⋙ (boundedConstructible _).ι) ⋙
        ((curriedTensor _).obj ((boundedConstructible _).ι.obj
          ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K)) ⋙
            ambientEtaleReading ℓ E n Y) :=
  NatIso.ofComponents (fun M ↦ asIso (ambientEtaleReadingTensorMap ℓ E n Y _
      ((boundedConstructible _).ι.obj
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj M))))
    (fun _ ↦ ambientEtaleReadingTensorMap_natural_right ℓ E n Y _ _)

instance commShift_ambientEtaleReadingTensorMapReductionIso_hom
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    NatTrans.CommShift (ambientEtaleReadingTensorMapReductionIso ℓ E n K).hom ℤ := by
  let := commShiftTensorLeftFamily (Profinite.integersModPowRingObj ℓ E n) Y.left
  have h : (ambientEtaleReadingTensorMapReductionIso ℓ E n K).hom = Functor.whiskerLeft _
      ((ambientEtaleReadingAdjunction ℓ E n Y).tensorTransposeNatTrans
        (ambientEtaleReadingLeftAdjointTensorIso ℓ E n Y) _) := by
    ext
    rfl
  rw [h]
  infer_instance

/-- The canonical tensor isomorphism of the reduction modulo `ℓⁿ` read on the étale site, for a
fixed `K`, as a natural transformation of functors to which the shift structures of the factors
apply. -/
noncomputable def etaleReductionTensorNatTrans'
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (curriedTensor _).obj K ⋙
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n ⋙ (boundedConstructible _).ι) ⋙
          ambientEtaleReading ℓ E n Y) ⟶
      ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n ⋙ (boundedConstructible _).ι) ⋙
          ambientEtaleReading ℓ E n Y) ⋙
        (curriedTensor _).obj ((etaleReduction ℓ E n Y).obj K) :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (boundedConstructibleIntegersModPowReductionTensorNatTrans ℓ E n K) _ ≫
    (Functor.associator _ _ _).hom ≫ (ambientEtaleReadingTensorMapReductionIso ℓ E n K).inv ≫
    (Functor.associator _ _ _).inv

instance commShift_etaleReductionTensorNatTrans'
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    NatTrans.CommShift (etaleReductionTensorNatTrans' ℓ E n K) ℤ := by
  let := commShiftTensorLeftFamily (Profinite.integersModPowRingObj ℓ E n) Y.left
  dsimp only [etaleReductionTensorNatTrans']
  infer_instance

lemma etaleReductionTensorNatTrans'_app
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReductionTensorNatTrans' ℓ E n K).app M = (etaleReductionTensorIso ℓ E n K M).hom := by
  simp [etaleReductionTensorNatTrans', ambientEtaleReadingTensorMapReductionIso,
    etaleReductionTensorIso_hom]

/-- **The reduction modulo `ℓⁿ`, read on the étale site, commutes with the shifts**:
`red(K⟦m⟧) ≅ (red K)⟦m⟧`, the commutation of the condensed reduction with the shifts
(`boundedConstructibleIntegersModPowReductionShiftIso`) followed by the one of the étale
reading. -/
noncomputable def etaleReductionShiftIso (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)
    (m : ℤ) :
    (etaleReduction ℓ E n Y).obj (K⟦m⟧) ≅ (shiftFunctor _ m).obj ((etaleReduction ℓ E n Y).obj K) :=
  (finiteEtaleReading ℓ E n Y).mapIso
      (boundedConstructibleIntegersModPowReductionShiftIso ℓ E n Y.left K m) ≪≫
    ((finiteEtaleReading ℓ E n Y).commShiftIso m).app _

/-- The commutation of `finiteEtaleReading = ρ ∘ ι` with the shifts is the composite of those of
`ι` and of the étale reading `ρ`. -/
lemma finiteEtaleReading_commShiftIso_hom_app
    (C : Dᵇc(Y.left)⟦Profinite.integersModPowRingObj ℓ E n⟧) (m : ℤ) :
    ((finiteEtaleReading ℓ E n Y).commShiftIso m).hom.app C =
      (ambientEtaleReading ℓ E n Y).map (((boundedConstructible _).ι.commShiftIso m).hom.app C) ≫
        ((ambientEtaleReading ℓ E n Y).commShiftIso m).hom.app
          ((boundedConstructible _).ι.obj C) := by
  -- Identify the commutations with the shifts before evaluating them: comparing the two
  -- evaluations directly makes the kernel unfold both shift structures.
  have h : (finiteEtaleReading ℓ E n Y).commShiftIso m =
      ((boundedConstructible _).ι ⋙ ambientEtaleReading ℓ E n Y).commShiftIso m := rfl
  rw [h]
  exact Functor.commShiftIso_comp_hom_app (boundedConstructible _).ι
    (ambientEtaleReading ℓ E n Y) m C

lemma commShiftIso_hom_app_eq_etaleReductionShiftIso_hom
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) (m : ℤ) :
    (((boundedConstructibleIntegersModPowReduction Y.left ℓ E n ⋙ (boundedConstructible _).ι) ⋙
        ambientEtaleReading ℓ E n Y).commShiftIso m).hom.app K =
      (etaleReductionShiftIso ℓ E n K m).hom := by
  rewrite [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app, Functor.map_comp,
    Category.assoc, etaleReductionShiftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    ← boundedConstructibleIntegersModPowReduction_commShiftIso_hom_app,
    finiteEtaleReading_commShiftIso_hom_app]
  -- The two sides only differ by the spelling of objects (e.g. `etaleReduction` against
  -- `ambientEtaleReading ∘ ι ∘ red`), which `rfl` would make the kernel unfold.
  transport_rfl

/-- **The canonical tensor isomorphism of the reduction modulo `ℓⁿ` commutes with the shifts in
the second variable**: for `K` fixed, the isomorphisms `red(K ⊗ M) ≅ red K ⊗ red M` are compatible
with `K ⊗ M⟦m⟧ ≅ (K ⊗ M)⟦m⟧`, `red K ⊗ (red M)⟦m⟧ ≅ (red K ⊗ red M)⟦m⟧` and
`σ_m : red(-⟦m⟧) ≅ (red -)⟦m⟧` (`etaleReductionShiftIso`). -/
theorem etaleReduction_map_commShiftIso_tensorLeft
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) (m : ℤ) :
    (etaleReduction ℓ E n Y).map ((((curriedTensor _).obj K).commShiftIso m).hom.app M) ≫
        (etaleReductionShiftIso ℓ E n (K ⊗ M) m).hom ≫
        (etaleReductionTensorIso ℓ E n K M).hom⟦m⟧' =
      (etaleReductionTensorIso ℓ E n K (M⟦m⟧)).hom ≫
        (etaleReduction ℓ E n Y).obj K ◁ (etaleReductionShiftIso ℓ E n M m).hom ≫
        (((curriedTensor _).obj ((etaleReduction ℓ E n Y).obj K)).commShiftIso m).hom.app
          ((etaleReduction ℓ E n Y).obj M) := by
  let := commShiftTensorLeftFamily (Profinite.integersModPowRingObj ℓ E n) Y.left
  have h := NatTrans.shift_app_comm (etaleReductionTensorNatTrans' ℓ E n K) m M
  rw [Functor.commShiftIso_comp_hom_app (F := (curriedTensor _).obj K),
    Functor.commShiftIso_comp_hom_app
      (F := (boundedConstructibleIntegersModPowReduction Y.left ℓ E n ⋙
      (boundedConstructible _).ι) ⋙ ambientEtaleReading ℓ E n Y),
    commShiftIso_hom_app_eq_etaleReductionShiftIso_hom,
    commShiftIso_hom_app_eq_etaleReductionShiftIso_hom, etaleReductionTensorNatTrans'_app,
    etaleReductionTensorNatTrans'_app, Category.assoc] at h
  exact h
end Reduction

end AlgebraicGeometry.ProEtale.CondensedRing
