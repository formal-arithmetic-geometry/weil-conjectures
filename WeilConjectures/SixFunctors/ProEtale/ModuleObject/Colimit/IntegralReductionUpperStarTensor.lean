/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.TensorHomOfWhisker
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionMonoidal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullMonoidal

/-!
# The pullback comparison of the condensed reduction modulo `ℓⁿ` is monoidal

The comparison `(f^* K)_{𝒪_E ⧸ ℓⁿ} ≅ f^* (K_{𝒪_E ⧸ ℓⁿ})` of bounded constructible condensed
`𝒪_E`-complexes (`ProEtale.CondensedRing.boundedConstructibleUpperStarIntegersModPowReductionIso`)
is compatible with the tensor comparisons of the pullbacks and of the reduction
(`ProEtale.CondensedRing.boundedConstructibleIntegersModPowReductionTensorIso_upperStar`). It is
the restriction to bounded constructible complexes of the monoidality of the derived (Pull)
isomorphism for an arbitrary coefficient change
(`ProEtale.CondensedRing.comparisonCompatible_derivedUpperStarExtendScalarsIso`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

section Ambient

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **(Pull) is monoidal**, componentwise: for an arbitrary coefficient change `a`, the
comparison `T(Lf^* K) ≅ Lf^*(T K)` commutes with the tensor comparisons of `Lf^*` and of the
derived extension of scalars `T`. -/
theorem derivedUpperStarExtendScalarsIso_hom_app_tensor_comp
    (K M : DerivedCategory
      (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))) :
    (derivedUpperStarExtendScalarsIso a f).hom.app (K ⊗ M) ≫
        L((f)^*⟦Λ'⟧).map (((derivedExtendScalarsTensorIso a Y).hom.app K).app M) ≫
        ((leftDerivedUpperStarTensor Λ' f).app
          (L(Mod.extendScalars (coefficientMap a Y)).obj K)).app
          (L(Mod.extendScalars (coefficientMap a Y)).obj M) =
      L(Mod.extendScalars (coefficientMap a X)).map
          (((leftDerivedUpperStarTensor Λ f).app K).app M) ≫
        ((derivedExtendScalarsTensorIso a X).hom.app (L((f)^*⟦Λ⟧).obj K)).app
          (L((f)^*⟦Λ⟧).obj M) ≫
        ((derivedUpperStarExtendScalarsIso a f).hom.app K ⊗ₘ
          (derivedUpperStarExtendScalarsIso a f).hom.app M) := by
  have h := comparisonCompatible_derivedUpperStarExtendScalarsIso a f K M
  dsimp only [Functor.comp_obj, curriedTensor_obj_obj, Iso.symm_inv, Iso.symm_hom,
    curriedTensor_map_app, curriedTensor_obj_map] at h
  have hh := eq_comp_tensorHom_of_eq_comp_whiskerRight_whiskerLeft _ _ _ _ _
    ((derivedUpperStarExtendScalarsIso a f).app K) ((derivedUpperStarExtendScalarsIso a f).app M) h
  rw [Iso.app_hom, Iso.app_hom] at hh
  exact hh

end Ambient

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [IsSeparated X.hom] in
/-- The tensor isomorphism of the reduction modulo `ℓⁿ` on bounded constructible complexes is the
tensor comparison `derivedExtendScalarsTensorIso` of the ambient derived extension of scalars. -/
lemma boundedConstructibleIntegersModPowReductionTensorIso_hom
    (A B : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n A B).hom =
      ((derivedExtendScalarsTensorIso (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n)
        X.left).hom.app A.obj).app B.obj := by
  rw [boundedConstructibleIntegersModPowReductionTensorIso, derivedExtendScalarsTensorIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, asIso_hom, tensorIso_inv,
    boundedConstructibleIntegersModPowReductionCompatibility, ObjectProperty.liftCompιIso,
    Iso.refl_hom, NatTrans.id_app]
  erw [Category.id_comp, id_tensorHom_id, Category.comp_id]

section Condensed

variable [TopologicalSpace.NoetherianSpace X.left] [TopologicalSpace.NoetherianSpace Y.left]

/-- Through the inclusions, the restricted (Pull) isomorphism for the reduction modulo `ℓⁿ` is
`integersModPowReductionUpperStarIso` on the underlying complexes. -/
@[reassoc]
lemma ι_map_boundedConstructibleUpperStarIntegersModPowReductionIso_hom_app_comp (f : X ⟶ Y)
    (A : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructible _).ι.map
        ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n f).hom.app A) ≫
      (boundedConstructibleUpperStarCompatibility (Profinite.integersModPowRingObj ℓ E n) ℓ
        f).hom.app _ =
    (integersModPowReductionUpperStarIso ℓ E n f.left).hom.app A.obj := by
  simp only [Functor.comp_obj, boundedConstructibleUpperStarIntegersModPowReductionIso,
    Functor.whiskeringRight_obj_obj, boundedConstructibleIntegersModPowReductionCompatibility,
    ObjectProperty.liftCompιIso, boundedConstructibleUpperStarCompatibility,
    Functor.FullyFaithful.preimageIso_hom, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Iso.refl_hom, Category.assoc, Functor.isoWhiskerRight_hom,
    Iso.refl_inv, Functor.FullyFaithful.whiskeringRight_preimage_app, NatTrans.comp_app,
    ObjectProperty.ι_obj, Functor.associator_hom_app, Functor.whiskerLeft_app, NatTrans.id_app,
    ObjectProperty.lift_obj_obj, Functor.associator_inv_app, Functor.whiskerRight_app,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, ObjectProperty.homMk_hom,
    ObjectProperty.ι_map]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id]

/-- **The condensed pullback comparison of the reduction modulo `ℓⁿ` is monoidal**: through the
inclusions of bounded constructible complexes, the comparison
`(f^* K)_{𝒪_E ⧸ ℓⁿ} ≅ f^* (K_{𝒪_E ⧸ ℓⁿ})` intertwines the comparison `δ` of the pullback of
bounded constructible `𝒪_E`-complexes with the tensor comparison of the derived pullback of
`𝒪_E ⧸ ℓⁿ`-module objects, through the tensor isomorphisms of the reduction. -/
theorem boundedConstructibleIntegersModPowReductionTensorIso_upperStar (f : X ⟶ Y)
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructible _).ι.map ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).map
        (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) K M)) ≫
      (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n _ _).hom ≫
      ((boundedConstructible _).ι.map
          ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n f).hom.app K) ≫
          (boundedConstructibleUpperStarCompatibility (Profinite.integersModPowRingObj ℓ E n) ℓ
            f).hom.app _ ⊗ₘ
        (boundedConstructible _).ι.map
          ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n f).hom.app M) ≫
          (boundedConstructibleUpperStarCompatibility (Profinite.integersModPowRingObj ℓ E n) ℓ
            f).hom.app _) =
    (boundedConstructible _).ι.map
        ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n f).hom.app (K ⊗ M)) ≫
      (boundedConstructibleUpperStarCompatibility (Profinite.integersModPowRingObj ℓ E n) ℓ
        f).hom.app _ ≫
      (L((f.left)^*⟦Profinite.integersModPowRingObj ℓ E n⟧)).map
        (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n K M).hom ≫
      ((leftDerivedUpperStarTensor (Profinite.integersModPowRingObj ℓ E n) f.left).app _).app
        _ := by
  have hδ : (boundedConstructible _).ι.map ((boundedConstructibleIntegersModPowReduction X.left ℓ E
      n).map (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) K M)) =
      L(Mod.extendScalars (integersModPowReduction X.left ℓ E n)).map
        (((leftDerivedUpperStarTensor (Profinite.padicIntegersRingObj ℓ E) f.left).app
          K.obj).app M.obj) :=
    rfl
  rw [hδ, boundedConstructibleIntegersModPowReductionTensorIso_hom,
    boundedConstructibleIntegersModPowReductionTensorIso_hom,
    ι_map_boundedConstructibleUpperStarIntegersModPowReductionIso_hom_app_comp_assoc,
    ι_map_boundedConstructibleUpperStarIntegersModPowReductionIso_hom_app_comp,
    ι_map_boundedConstructibleUpperStarIntegersModPowReductionIso_hom_app_comp]
  refine Eq.trans ?_ ((derivedUpperStarExtendScalarsIso_hom_app_tensor_comp
    (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) f.left K.obj M.obj).symm.trans ?_)
  · rfl
  · rfl

end Condensed

end AlgebraicGeometry.ProEtale.CondensedRing
