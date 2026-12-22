/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsShortExact
public import WeilConjectures.CategoryTheory.ModuleObjects.Symmetric
public import WeilConjectures.CategoryTheory.Sites.SheafComposeBraided
public import WeilConjectures.PoincareDuality.Biduality.EtaleReductionDualizingUnit
public import WeilConjectures.SixFunctors.ProEtale.Adic.ForgetMonoidalAdjunction
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRingsMonoidal

/-!
# The comparison of the two finite-coefficient models is strong monoidal

For a finite discrete commutative ring `T` and a scheme `X`, the functor of the equivalence
`ProEtale.finiteCoefficientModEquivalence` from module objects over `Λ_X = p_X^* T̲` to
pro-étale sheaves of `T`-modules is strong monoidal
(`ProEtale.finiteCoefficientModEquivalenceFunctorMonoidal`, not an instance), with tensorator
the inverse of `ProEtale.finiteCoefficientModEquivalenceTensorIso` and unit isomorphism
`ProEtale.finiteCoefficientModEquivalenceUnitIso`. It is also compatible with the braidings
(`ProEtale.finiteCoefficientModEquivalence_map_braiding_hom`).

The coherence conditions are checked on underlying abelian sheaves, where the tensor isomorphism
and the unit isomorphism become the lax monoidal structure maps of the underlying abelian sheaf
functor. For the unitors we use that a morphism of module objects out of `𝟙 ⊗_R A` (resp.
`A ⊗_R 𝟙`) is determined by its restriction along `η ▷ A` (resp. `A ◁ η`)
(`CategoryTheory.Mod.unit_tensor_hom_ext`, `CategoryTheory.Mod.tensor_unit_hom_ext`).
-/

@[expose] public section

universe v u

open CategoryTheory Limits MonoidalCategory BraidedCategory MonObj

open scoped CategoryTheory.Obj

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
  [SymmetricCategory C] {R : C} [MonObj R] [IsCommMonObj R]

/-- By `R`-linearity, a morphism out of `𝟙 ⊗_R A` is determined by its restriction along
`A ≅ 𝟙 ⊗ A ⟶ R ⊗ A ⟶ 𝟙 ⊗_R A`. -/
lemma tensorObjπ_unit_comp {A B : Mod C R} (φ : 𝟙_ (Mod C R) ⊗ A ⟶ B) :
    tensorObjπ (𝟙_ (Mod C R)) A ≫ φ.hom =
      R ◁ ((λ_ A.X).inv ≫ η[R] ▷ A.X ≫ tensorObjπ (𝟙_ (Mod C R)) A ≫ φ.hom) ≫ γ[R,B.X] := by
  have hφ : γ[R,(𝟙_ (Mod C R) ⊗ A).X] ≫ φ.hom = R ◁ φ.hom ≫ γ[R,B.X] :=
    IsModHom.smul_hom (f := φ.hom)
  rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, ← hφ]
  erw [whiskerLeft_tensorπ_smul_assoc]
  have h : R ◁ (λ_ A.X).inv ≫ R ◁ η[R] ▷ A.X ≫ (α_ R R A.X).inv =
      (ρ_ R).inv ▷ A.X ≫ (R ◁ η[R]) ▷ A.X := by monoidal
  erw [reassoc_of% h]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  have hm : ((ρ_ R).inv ≫ R ◁ η[R]) ≫ γ[R,(𝟙_ (Mod C R)).X] = 𝟙 R :=
    (Category.assoc _ _ _).trans (((ρ_ R).inv ≫= MonObj.mul_one R).trans (Iso.inv_hom_id _))
  erw [hm]
  rw [id_whiskerRight, Category.id_comp]

/-- Two morphisms of module objects out of `𝟙 ⊗ A` agree as soon as they agree after
precomposition with `η ▷ A : A ≅ 𝟙 ⊗ A ⟶ R ⊗ A` and the projection to `𝟙 ⊗_R A`. -/
lemma unit_tensor_hom_ext {A B : Mod C R} {φ ψ : 𝟙_ (Mod C R) ⊗ A ⟶ B}
    (h : η[R] ▷ A.X ≫ tensorObjπ (𝟙_ (Mod C R)) A ≫ φ.hom =
      η[R] ▷ A.X ≫ tensorObjπ (𝟙_ (Mod C R)) A ≫ ψ.hom) :
    φ = ψ := by
  ext
  rw [← cancel_epi (tensorObjπ (𝟙_ (Mod C R)) A), tensorObjπ_unit_comp φ,
    tensorObjπ_unit_comp ψ, h]

/-- Two morphisms of module objects out of `A ⊗ 𝟙` agree as soon as they agree after
precomposition with `A ◁ η : A ≅ A ⊗ 𝟙 ⟶ A ⊗ R` and the projection to `A ⊗_R 𝟙`. -/
lemma tensor_unit_hom_ext {A B : Mod C R} {φ ψ : A ⊗ 𝟙_ (Mod C R) ⟶ B}
    (h : A.X ◁ η[R] ≫ tensorObjπ A (𝟙_ (Mod C R)) ≫ φ.hom =
      A.X ◁ η[R] ≫ tensorObjπ A (𝟙_ (Mod C R)) ≫ ψ.hom) :
    φ = ψ := by
  rw [← cancel_epi (β_ (𝟙_ (Mod C R)) A).hom]
  refine unit_tensor_hom_ext ?_
  simp only [comp_hom', braiding_hom_hom, tensorObjπ_braidingHomX_assoc]
  erw [braiding_naturality_left_assoc, braiding_naturality_left_assoc, h]

end CategoryTheory.Mod

namespace AlgebraicGeometry.ProEtale

variable (X : Scheme.{u}) (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T]

/-- The equivalence `finiteCoefficientModEquivalence` is compatible with the left unitors. -/
lemma finiteCoefficientModEquivalence_map_leftUnitor_hom
    (A : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)) :
    (finiteCoefficientModEquivalence X T).functor.map (λ_ A).hom =
      (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) (𝟙_ _) A).hom ≫
        (finiteCoefficientModEquivalenceUnitIso X T).hom ▷ _ ≫ (λ_ _).hom := by
  let U := sheafCompose (Scheme.ProEt.topology X)
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})
  obtain ⟨ψ, hψ⟩ := (finiteCoefficientModEquivalence X T).fullyFaithfulFunctor.full.map_surjective
    ((Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) (𝟙_ _) A).hom ≫
        (finiteCoefficientModEquivalenceUnitIso X T).hom ▷ _ ≫ (λ_ _).hom)
  rw [← hψ]
  congr 1
  refine Mod.unit_tensor_hom_ext ?_
  have h : ψ.hom = U.map ((finiteCoefficientModEquivalence X T).functor.map ψ) := rfl
  rw [h, hψ, Mod.tensorObjπ_leftUnitor_hom_hom, Functor.map_comp, Functor.map_comp]
  have h₁ : η[condensedRingObj (Profinite.continuousMapRingObj T) X] ▷ A.X ≫
      γ[condensedRingObj (Profinite.continuousMapRingObj T) X,A.X] = (λ_ A.X).hom :=
    ModObj.one_smul A.X
  rw [h₁, Functor.TensorIso.iso, Iso.app_hom, Iso.app_hom,
    tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom_assoc]
  have h₂ : (Functor.LaxMonoidal.ε U ≫ U.map (finiteCoefficientModEquivalenceUnitIso X T).inv) ▷
        U.obj ((finiteCoefficientModEquivalence X T).functor.obj A) ≫
      Functor.LaxMonoidal.μ U _ _ ≫
      U.map ((finiteCoefficientModEquivalenceUnitIso X T).hom ▷ _) ≫
      U.map (λ_ ((finiteCoefficientModEquivalence X T).functor.obj A)).hom =
      (λ_ (U.obj ((finiteCoefficientModEquivalence X T).functor.obj A))).hom := by
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc, Category.assoc,
      ← U.map_comp, Iso.inv_hom_id, U.map_id, Category.comp_id]
    exact (Functor.LaxMonoidal.left_unitality (F := U) _).symm
  rw [ε_comp_map_finiteCoefficientModEquivalenceUnitIso_inv] at h₂
  exact h₂.symm

/-- The equivalence `finiteCoefficientModEquivalence` is compatible with the right unitors. -/
lemma finiteCoefficientModEquivalence_map_rightUnitor_hom
    (A : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)) :
    (finiteCoefficientModEquivalence X T).functor.map (ρ_ A).hom =
      (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) A (𝟙_ _)).hom ≫
        _ ◁ (finiteCoefficientModEquivalenceUnitIso X T).hom ≫ (ρ_ _).hom := by
  let U := sheafCompose (Scheme.ProEt.topology X)
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})
  obtain ⟨ψ, hψ⟩ := (finiteCoefficientModEquivalence X T).fullyFaithfulFunctor.full.map_surjective
    ((Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) A (𝟙_ _)).hom ≫
        _ ◁ (finiteCoefficientModEquivalenceUnitIso X T).hom ≫ (ρ_ _).hom)
  rw [← hψ]
  congr 1
  refine Mod.tensor_unit_hom_ext ?_
  have h : ψ.hom = U.map ((finiteCoefficientModEquivalence X T).functor.map ψ) := rfl
  rw [h, hψ, Functor.map_comp, Functor.map_comp]
  erw [Mod.tensorObjπ_regular_rightUnitor_hom]
  rw [braiding_naturality_right_assoc]
  have h₁ : η[condensedRingObj (Profinite.continuousMapRingObj T) X] ▷ A.X ≫
      γ[condensedRingObj (Profinite.continuousMapRingObj T) X,A.X] = (λ_ A.X).hom :=
    ModObj.one_smul A.X
  rw [h₁, braiding_leftUnitor, Functor.TensorIso.iso, Iso.app_hom, Iso.app_hom,
    tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom_assoc]
  have h₂ : U.obj ((finiteCoefficientModEquivalence X T).functor.obj A) ◁
        (Functor.LaxMonoidal.ε U ≫ U.map (finiteCoefficientModEquivalenceUnitIso X T).inv) ≫
      Functor.LaxMonoidal.μ U _ _ ≫
      U.map (_ ◁ (finiteCoefficientModEquivalenceUnitIso X T).hom) ≫
      U.map (ρ_ ((finiteCoefficientModEquivalence X T).functor.obj A)).hom =
      (ρ_ (U.obj ((finiteCoefficientModEquivalence X T).functor.obj A))).hom := by
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, ← U.map_comp, Iso.inv_hom_id, U.map_id, Category.comp_id]
    exact (Functor.LaxMonoidal.right_unitality (F := U) _).symm
  rw [ε_comp_map_finiteCoefficientModEquivalenceUnitIso_inv] at h₂
  exact h₂.symm

/-- The equivalence `finiteCoefficientModEquivalence` is compatible with the associators. -/
lemma finiteCoefficientModEquivalence_map_associator_hom
    (A B C : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)) :
    (finiteCoefficientModEquivalence X T).functor.map (α_ A B C).hom ≫
        (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) A (B ⊗ C)).hom ≫
        _ ◁ (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) B C).hom =
      (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) (A ⊗ B) C).hom ≫
        (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) A B).hom ▷ _ ≫
        (α_ _ _ _).hom := by
  let U := sheafCompose (Scheme.ProEt.topology X)
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})
  apply U.map_injective
  rw [← cancel_epi (Mod.tensorObjπ A B ▷ C.X ≫ Mod.tensorObjπ (A ⊗ B) C)]
  have hα : U.map ((finiteCoefficientModEquivalence X T).functor.map (α_ A B C).hom) =
    (α_ A B C).hom.hom := rfl
  have e₁ := tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom X T B C
  have e₂ := tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom X T A B
  have key : (α_ (U.obj ((finiteCoefficientModEquivalence X T).functor.obj A))
        (U.obj ((finiteCoefficientModEquivalence X T).functor.obj B))
        (U.obj ((finiteCoefficientModEquivalence X T).functor.obj C))).hom ≫
      U.obj ((finiteCoefficientModEquivalence X T).functor.obj A) ◁ Mod.tensorObjπ B C ≫
      Functor.LaxMonoidal.μ U _ ((finiteCoefficientModEquivalence X T).functor.obj (B ⊗ C)) ≫
      U.map (_ ◁ ((finiteCoefficientModEquivalenceTensorIso X T).hom.app B).app C) =
    Mod.tensorObjπ A B ▷ U.obj ((finiteCoefficientModEquivalence X T).functor.obj C) ≫
      Functor.LaxMonoidal.μ U ((finiteCoefficientModEquivalence X T).functor.obj (A ⊗ B)) _ ≫
      U.map (((finiteCoefficientModEquivalenceTensorIso X T).hom.app A).app B ▷ _) ≫
      U.map (α_ _ _ _).hom := by
    rw [← Functor.LaxMonoidal.μ_natural_right, ← MonoidalCategory.whiskerLeft_comp_assoc, e₁,
      ← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc, e₂]
    exact (Functor.LaxMonoidal.associativity (F := U) _ _ _).symm
  simp only [Functor.TensorIso.iso, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [hα, Mod.tensorObjπ_associator_hom_assoc,
    tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom_assoc,
    tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom_assoc]
  exact key

/-- **The equivalence `finiteCoefficientModEquivalence` is strong monoidal**, with tensorator the
inverse of `finiteCoefficientModEquivalenceTensorIso` and unit isomorphism
`finiteCoefficientModEquivalenceUnitIso`. -/
@[instance_reducible]
noncomputable def finiteCoefficientModEquivalenceFunctorMonoidal :
    (finiteCoefficientModEquivalence X T).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (finiteCoefficientModEquivalenceUnitIso X T).symm
      μIso A B := (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) A B).symm
      μIso_hom_natural_left f A' :=
        NatTrans.congr_app ((finiteCoefficientModEquivalenceTensorIso X T).inv.naturality f) A'
      μIso_hom_natural_right A' f :=
        ((finiteCoefficientModEquivalenceTensorIso X T).inv.app A').naturality f
      associativity A B C := by
        dsimp only [Iso.symm_hom]
        rw [← cancel_mono (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T)
            A (B ⊗ C)).hom, ← cancel_mono (_ ◁ (Functor.TensorIso.iso
            (finiteCoefficientModEquivalenceTensorIso X T) B C).hom)]
        simp only [Category.assoc, finiteCoefficientModEquivalence_map_associator_hom,
          Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id,
          whiskerLeft_inv_hom]
      left_unitality A := by
        dsimp only [Iso.symm_hom]
        rw [finiteCoefficientModEquivalence_map_leftUnitor_hom, Iso.inv_hom_id_assoc,
          inv_hom_whiskerRight_assoc]
      right_unitality A := by
        dsimp only [Iso.symm_hom]
        rw [finiteCoefficientModEquivalence_map_rightUnitor_hom, Iso.inv_hom_id_assoc,
          whiskerLeft_inv_hom_assoc] }

/-- The comonoidal tensorator of `finiteCoefficientModEquivalenceFunctorMonoidal` is
`finiteCoefficientModEquivalenceTensorIso`. -/
lemma finiteCoefficientModEquivalenceFunctorMonoidal_δ
    (A B : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)) :
    letI := finiteCoefficientModEquivalenceFunctorMonoidal X T
    Functor.OplaxMonoidal.δ (finiteCoefficientModEquivalence X T).functor A B =
      (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) A B).hom :=
  rfl

/-- The counit of `finiteCoefficientModEquivalenceFunctorMonoidal` is
`finiteCoefficientModEquivalenceUnitIso`. -/
lemma finiteCoefficientModEquivalenceFunctorMonoidal_η :
    letI := finiteCoefficientModEquivalenceFunctorMonoidal X T
    Functor.OplaxMonoidal.η (finiteCoefficientModEquivalence X T).functor =
      (finiteCoefficientModEquivalenceUnitIso X T).hom :=
  rfl
/-- The equivalence `finiteCoefficientModEquivalence` is compatible with the braidings. -/
lemma finiteCoefficientModEquivalence_map_braiding_hom
    (A B : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)) :
    (finiteCoefficientModEquivalence X T).functor.map (β_ A B).hom ≫
        (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) B A).hom =
      (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso X T) A B).hom ≫
        (β_ _ _).hom := by
  let U := sheafCompose (Scheme.ProEt.topology X)
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})
  apply U.map_injective
  rw [← cancel_epi (Mod.tensorObjπ A B)]
  have hβ : U.map ((finiteCoefficientModEquivalence X T).functor.map (β_ A B).hom) =
    (β_ A B).hom.hom := rfl
  have key : (β_ (U.obj ((finiteCoefficientModEquivalence X T).functor.obj A))
        (U.obj ((finiteCoefficientModEquivalence X T).functor.obj B))).hom ≫
      Functor.LaxMonoidal.μ U ((finiteCoefficientModEquivalence X T).functor.obj B)
        ((finiteCoefficientModEquivalence X T).functor.obj A) =
    Functor.LaxMonoidal.μ U ((finiteCoefficientModEquivalence X T).functor.obj A)
        ((finiteCoefficientModEquivalence X T).functor.obj B) ≫
      U.map (β_ _ _).hom :=
    (Functor.LaxBraided.braided (F := U) _ _).symm
  simp only [Functor.TensorIso.iso, Iso.app_hom, Functor.map_comp]
  rw [hβ, Mod.braiding_hom_hom, Mod.tensorObjπ_braidingHomX_assoc,
    tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom,
    tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom_assoc]
  exact key

/-- The braiding compatibility of `finiteCoefficientModEquivalenceFunctorMonoidal`, in terms of
its comonoidal tensorator. -/
lemma finiteCoefficientModEquivalenceFunctorMonoidal_map_braiding_hom_δ
    (A B : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)) :
    letI := finiteCoefficientModEquivalenceFunctorMonoidal X T
    (finiteCoefficientModEquivalence X T).functor.map (β_ A B).hom ≫
        Functor.OplaxMonoidal.δ (finiteCoefficientModEquivalence X T).functor B A =
      Functor.OplaxMonoidal.δ (finiteCoefficientModEquivalence X T).functor A B ≫
        (β_ ((finiteCoefficientModEquivalence X T).functor.obj A)
          ((finiteCoefficientModEquivalence X T).functor.obj B)).hom :=
  finiteCoefficientModEquivalence_map_braiding_hom X T A B

end AlgebraicGeometry.ProEtale
