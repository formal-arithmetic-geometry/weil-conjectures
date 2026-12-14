/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsMonoidal
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsMonoidal
public import WeilConjectures.CategoryTheory.ModuleObjects.ConstantRingSheafUnitProj
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRings
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldModuleSheafMonoidal

/-!
# Change of finite coefficient rings in the two models is monoidal

Let `ρ : T →+* T'` be a homomorphism of finite discrete commutative rings and `X` a scheme. The
identification `ProEtale.finiteCoefficientModEquivalenceComapIso` of restriction of scalars of
module objects along `T_X ⟶ T'_X` with restriction of scalars of pro-étale sheaves of modules
along `ρ` is compatible with the tensor products: with the lax monoidal structures of both
restrictions of scalars and the tensor isomorphisms
`ProEtale.finiteCoefficientModEquivalenceTensorIso`
(`ProEtale.map_μ_comap_comp_finiteCoefficientModEquivalenceComapIso_hom_app`), and with the units
(`ProEtale.map_ε_comap_comp_finiteCoefficientModEquivalenceComapIso_hom_app`). Both sides are
read on underlying abelian sheaves, where the identification is the identity and the tensor
isomorphisms become the tensor maps of the underlying abelian sheaf functors
(`ProEtale.tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom`,
`ProEtale.ε_comp_map_finiteCoefficientModEquivalenceUnitIso_inv`). We also record the
naturality of these tensor isomorphisms in both variables
(`ProEtale.finiteCoefficientModEquivalenceTensorIso_hom_naturality`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory MonObj

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (X : Scheme.{u}) {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] (ρ : T →+* T')

/-- **The change of finite coefficient rings is monoidal**: the identification
`finiteCoefficientModEquivalenceComapIso` of the two restrictions of scalars along `ρ` is
compatible with their lax monoidal structures and the tensor isomorphisms
`finiteCoefficientModEquivalenceTensorIso`. -/
lemma map_μ_comap_comp_finiteCoefficientModEquivalenceComapIso_hom_app
    (M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T') X)) :
    letI := Mod.comapLaxMonoidal (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
        continuous_of_discreteTopology) X)
    (finiteCoefficientModEquivalence X T).functor.map
        (Functor.LaxMonoidal.μ (Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) X)) M N) ≫
      (finiteCoefficientModEquivalenceComapIso X ρ).hom.app (M ⊗ N) =
    (((finiteCoefficientModEquivalenceTensorIso X T).hom.app _).app _) ≫
      ((finiteCoefficientModEquivalenceComapIso X ρ).hom.app M ⊗ₘ
        (finiteCoefficientModEquivalenceComapIso X ρ).hom.app N) ≫
      Functor.LaxMonoidal.μ (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift) _ _ ≫
      (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift).map
        (((finiteCoefficientModEquivalenceTensorIso X T').inv.app M).app N) := by
  let F := sheafCompose (Scheme.ProEt.topology X)
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})
  let F' := sheafCompose (Scheme.ProEt.topology X)
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T')) Ab.{u + 1})
  let ψ := coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) X
  let := Mod.comapLaxMonoidal ψ
  have hc : ∀ M, F.map ((finiteCoefficientModEquivalenceComapIso X ρ).hom.app M) = 𝟙 _ := fun M ↦
    (Sheaf.sheafCompose_map_isoOfSheafComposeForget₂_hom_app (Λ := ULift.{u + 1} T) _ _ M).trans
      rfl
  have h' : Functor.LaxMonoidal.μ F' ((finiteCoefficientModEquivalence X T').functor.obj M)
      ((finiteCoefficientModEquivalence X T').functor.obj N) ≫
      F'.map (((finiteCoefficientModEquivalenceTensorIso X T').inv.app M).app N) =
      Mod.tensorObjπ M N := by
    rw [← tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom_assoc, ← F'.map_comp,
      ← NatTrans.comp_app, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, NatTrans.id_app,
      F'.map_id]
    exact Category.comp_id _
  apply F.map_injective
  rw [← cancel_epi (Mod.tensorObjπ ((Mod.comap ψ).obj M) ((Mod.comap ψ).obj N))]
  simp only [Functor.map_comp]
  rw [tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom_assoc,
    ← Functor.LaxMonoidal.μ_natural_assoc, hc, hc, hc]
  erw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp,
    Sheaf.μ_sheafComposeForget₂_comp_map_μ_restrictScalars_assoc]
  exact (Mod.tensorObjπ_comapTensorHom_hom ψ M N).trans h'.symm


/-- The tensor isomorphism `finiteCoefficientModEquivalenceTensorIso` is natural in both
variables. -/
@[reassoc]
lemma finiteCoefficientModEquivalenceTensorIso_hom_naturality
    {A A' B B' : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)} (f : A ⟶ A') (g : B ⟶ B') :
    (finiteCoefficientModEquivalence X T).functor.map (f ⊗ₘ g) ≫
        (((finiteCoefficientModEquivalenceTensorIso X T).hom.app A').app B') =
      (((finiteCoefficientModEquivalenceTensorIso X T).hom.app A).app B) ≫
        ((finiteCoefficientModEquivalence X T).functor.map f ⊗ₘ
          (finiteCoefficientModEquivalence X T).functor.map g) := by
  have h₁ :=
    NatTrans.congr_app ((finiteCoefficientModEquivalenceTensorIso X T).hom.naturality f) B
  have h₂ := ((finiteCoefficientModEquivalenceTensorIso X T).hom.app A').naturality g
  dsimp at h₁ h₂
  rw [MonoidalCategory.tensorHom_def, Functor.map_comp, Category.assoc, h₂, reassoc_of% h₁,
    MonoidalCategory.tensorHom_def]


variable (T) in
/-- On underlying abelian sheaves, the unit map of the underlying abelian sheaf functor followed by
the inverse of the unit isomorphism `finiteCoefficientModEquivalenceUnitIso` is the unit of the
coefficient ring `T_X`. -/
@[reassoc]
lemma ε_comp_map_finiteCoefficientModEquivalenceUnitIso_inv :
    Functor.LaxMonoidal.ε (sheafCompose (Scheme.ProEt.topology X)
        (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})) ≫
      (sheafCompose (Scheme.ProEt.topology X)
        (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        (finiteCoefficientModEquivalenceUnitIso X T).inv =
    η[condensedRingObj (Profinite.continuousMapRingObj T) X] := by
  rw [finiteCoefficientModEquivalenceUnitIso, Iso.trans_inv, Functor.map_comp,
    Sheaf.ε_comp_map_modToSheafModuleUnitIso_inv_assoc]
  exact IsMonHom.one_hom (constRingSheafToCondensedRingObj X T)

/-- **The change of finite coefficient rings is monoidal**, unit version: the identification
`finiteCoefficientModEquivalenceComapIso` is compatible with the units of the lax monoidal
restrictions of scalars and the unit isomorphisms `finiteCoefficientModEquivalenceUnitIso`. -/
lemma map_ε_comap_comp_finiteCoefficientModEquivalenceComapIso_hom_app :
    letI := Mod.comapLaxMonoidal (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
        continuous_of_discreteTopology) X)
    (finiteCoefficientModEquivalence X T).functor.map
        (Functor.LaxMonoidal.ε (Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) X))) ≫
      (finiteCoefficientModEquivalenceComapIso X ρ).hom.app (𝟙_ _) =
    (finiteCoefficientModEquivalenceUnitIso X T).hom ≫
      Functor.LaxMonoidal.ε (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift) ≫
      (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift).map
        (finiteCoefficientModEquivalenceUnitIso X T').inv := by
  let F := sheafCompose (Scheme.ProEt.topology X)
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})
  let ψ := coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) X
  let := Mod.comapLaxMonoidal ψ
  have hc : F.map ((finiteCoefficientModEquivalenceComapIso X ρ).hom.app (𝟙_ _)) = 𝟙 _ :=
    (Sheaf.sheafCompose_map_isoOfSheafComposeForget₂_hom_app (Λ := ULift.{u + 1} T) _ _ _).trans
      rfl
  rw [← cancel_epi (finiteCoefficientModEquivalenceUnitIso X T).inv, Iso.inv_hom_id_assoc]
  apply Sheaf.unit_hom_ext_of_ε_sheafComposeForget₂
  simp only [Functor.map_comp]
  rw [ε_comp_map_finiteCoefficientModEquivalenceUnitIso_inv_assoc, hc,
    Sheaf.ε_sheafComposeForget₂_comp_map_ε_restrictScalars_assoc]
  erw [Category.comp_id]
  exact (IsMonHom.one_hom ψ).trans (ε_comp_map_finiteCoefficientModEquivalenceUnitIso_inv X T').symm

end AlgebraicGeometry.ProEtale
