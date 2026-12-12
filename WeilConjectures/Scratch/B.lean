module

public import WeilConjectures.Scratch.A
public import WeilConjectures.Scratch.Sh2
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerivedSingle
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsRestrictScalarsMate
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionPullbackShift

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'}
  (hρ : Function.Surjective ρ) {a : Λ} (ha : RingHom.ker ρ = Ideal.span {a})

/-- The commutation `Le^* ⋙ Ψ ⟶ Ψ ⋙ Le^*` of the reduction of coefficients with the derived
pullback is the inverse of the commutation induced by `e^*(Λ' ⊗_Λ -) ≅ Λ' ⊗_Λ e^*(-)`. -/
lemma derivedExtendScalarsPullbackMap_eq' {U X : Scheme.{u}} (e : U ⟶ X) :
    derivedExtendScalarsPullbackMap hρ ha e =
      (leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ e).inv := by
  rw [derivedExtendScalarsPullbackMap, ← mateEquiv_leftDerivedUpperStarEtaleSheafExtendScalarsIso_inv]
  exact (mateEquiv _ _).symm_apply_apply _

/-- **The commutation of `Ψ` with `Le^*` on a flat sheaf placed in degree zero.** -/
lemma derivedExtendScalarsPullbackMap_app_singleFunctor {U X : Scheme.{u}} (e : U ⟶ X)
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (hF : ObjectProperty.flat F)
    (hF' : ObjectProperty.flat ((e)^*[ModuleCat.{u + 1} Λ].obj F)) :
    haveI := preservesKFlatQuasiIso_extendScalars hρ ha X
    haveI := preservesKFlatQuasiIso_extendScalars hρ ha U
    (derivedExtendScalarsPullbackMap hρ ha e).app ((DerivedCategory.singleFunctor _ 0).obj F) ≫
        (L((e)^*[ModuleCat.{u + 1} Λ'])).map
          ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
            hF).hom ≫
        (singleFunctorCompLeftDerivedUpperStarIso _ e).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((sheafExtendScalarsCompUpperStarIso ρ e).hom.app F) =
      (derivedExtendScalars hρ ha U).map
          ((singleFunctorCompLeftDerivedUpperStarIso _ e).hom.app F) ≫
        ((Sheaf.extendScalars U.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
          hF').hom := by
  have h := leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_singleFunctor ρ e F
  rw [Functor.puritySingleComparison_app_eq_of_flat _ hF,
    Functor.puritySingleComparison_app_eq_of_flat _ hF'] at h
  rw [derivedExtendScalarsPullbackMap_eq', ← cancel_epi
    ((leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ e).hom.app _), Iso.hom_inv_id_app_assoc]
  exact h.symm

omit [CommRing Λ] [CommRing Λ'] in
/-- Bookkeeping for `derivedExtendScalarsTateObjectIso_hom_pullback`. -/
private lemma pullback_aux {D : Type*} [Category D] {A₀ A₁ A₂ B C Z P₁ P₂ P₃ P₄ P₅ Q₁ Q₂ R₁ S₁ S₂ : D}
    {a₁ : A₀ ⟶ A₁} {a₂ : A₁ ⟶ A₂} {k : A₂ ⟶ B} {s : B ⟶ C} {t : C ⟶ Z} {p : A₀ ⟶ P₁}
    {q₁ : P₁ ⟶ P₂} {q₂ : P₂ ⟶ P₃} {q₃ : P₃ ⟶ P₄} {q₄ : P₄ ⟶ P₅} {q₅ : P₅ ⟶ Z} {b₁ : A₀ ⟶ Q₁}
    {b₂ : Q₁ ⟶ Q₂} {b₃ : Q₂ ⟶ A₂} {k' : Q₂ ⟶ R₁} {x : R₁ ⟶ B} {p' : Q₁ ⟶ P₂} {σ : P₃ ⟶ S₁}
    {y : S₁ ⟶ R₁} {z : S₁ ⟶ S₂} {w : S₂ ⟶ C} {σ' : P₄ ⟶ S₂}
    (h₁ : a₁ ≫ a₂ = b₁ ≫ b₂ ≫ b₃) (h₂ : b₃ ≫ k = k' ≫ x) (h₃ : p' ≫ q₂ ≫ σ ≫ y = b₂ ≫ k')
    (h₄ : b₁ ≫ p' = p ≫ q₁) (h₅ : y ≫ x ≫ s = z ≫ w) (h₆ : q₃ ≫ σ' = σ ≫ z)
    (h₇ : σ' ≫ w ≫ t = q₄ ≫ q₅) :
    a₁ ≫ a₂ ≫ k ≫ s ≫ t = p ≫ q₁ ≫ q₂ ≫ q₃ ≫ q₄ ≫ q₅ := by
  rw [← Category.assoc, h₁, Category.assoc, Category.assoc, reassoc_of% h₂, ← reassoc_of% h₃,
    reassoc_of% h₄, reassoc_of% h₅, ← reassoc_of% h₆, h₇]

variable [NeZero (ringChar Λ)] [NeZero (ringChar Λ')]

/-- **The identifications `Ψ Λ_X(d) ≅ Λ'_X(d)` are compatible with the derived pullbacks.** -/
lemma derivedExtendScalarsTateObjectIso_hom_pullback {U X : Scheme.{u}} (e : U ⟶ X)
    [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] (d : ℕ) :
    (derivedExtendScalars hρ ha U).map (leftDerivedUpperStarTateObjectIso e (d : ℤ)).hom ≫
        (derivedExtendScalarsTateObjectIso hρ ha U d).hom =
      (derivedExtendScalarsPullbackMap hρ ha e).app _ ≫
        (L((e)^*[ModuleCat.{u + 1} Λ'])).map (derivedExtendScalarsTateObjectIso hρ ha X d).hom ≫
        (leftDerivedUpperStarTateObjectIso e (d : ℤ)).hom := by
  haveI := preservesKFlatQuasiIso_extendScalars hρ ha X
  haveI := preservesKFlatQuasiIso_extendScalars hρ ha U
  have hπ := (comp_toInvertibleExponentBase (Λ := Λ) e).symm
  let θ := (upperStarComp (ModuleCat.{u + 1} Λ) e _ _ hπ).app ((tateSheafTensorInverse Λ).zpow d)
  have hθ : θ.inv = (upperStarComp (ModuleCat.{u + 1} Λ) e _ _ hπ).inv.app
    ((tateSheafTensorInverse Λ).zpow d) := rfl
  have hF' : ObjectProperty.flat ((e)^*[ModuleCat.{u + 1} Λ].obj (tateTwistSheaf Λ X d)) :=
    ObjectProperty.prop_of_iso _ θ (flat_tateTwistSheaf Λ U d)
  have hA := leftDerivedUpperStar_map_tateTwistObjectIsoSingleFunctor Λ e d
  have hA' := leftDerivedUpperStar_map_tateTwistObjectIsoSingleFunctor Λ' e d
  have hK := derivedExtendScalarsPullbackMap_app_singleFunctor hρ ha e
    (flat_tateTwistSheaf Λ X d) hF'
  have hκ := (Sheaf.extendScalars U.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat_naturality
    hF' (flat_tateTwistSheaf Λ U d) θ.inv
  have hSh := sheafExtendScalarsTateTwistSheafIso_hom_pullback ρ e d
  have hσ' := (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ') e).hom.naturality
    (sheafExtendScalarsTateTwistSheafIso ρ X d).hom
  have hpb := (derivedExtendScalarsPullbackMap hρ ha e).naturality
    (tateTwistObjectIsoSingleFunctor Λ X d).hom
  simp only [derivedExtendScalarsTateObjectIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.map_comp, Category.assoc]
  rw [hθ] at hκ
  have s₁ := congrArg (derivedExtendScalars hρ ha U).map hA
  simp only [Functor.map_comp] at s₁
  have hκ' : (derivedExtendScalars hρ ha U).map ((DerivedCategory.singleFunctor _ 0).map
      ((upperStarComp (ModuleCat.{u + 1} Λ) e _ _ hπ).inv.app ((tateSheafTensorInverse Λ).zpow d))) ≫
      ((Sheaf.extendScalars U.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
        (flat_tateTwistSheaf Λ U d)).hom = _ := hκ
  have hSh' := congrArg (DerivedCategory.singleFunctor (Sheaf U.smallEtaleTopology
    (ModuleCat.{u + 1} Λ')) 0).map hSh
  simp only [Functor.map_comp] at hSh'
  simp only [Functor.comp_map] at hσ' hpb
  have hA'' := hA' =≫ (tateTwistObjectIsoSingleFunctor Λ' U d).inv
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hA''
  have hA''' : (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ') e).hom.app
      (tateTwistSheaf Λ' X d) ≫ (DerivedCategory.singleFunctor _ 0).map
        ((upperStarComp (ModuleCat.{u + 1} Λ') e _ _
          (comp_toInvertibleExponentBase (Λ := Λ') e).symm).inv.app
          ((tateSheafTensorInverse Λ').zpow d)) ≫ (tateTwistObjectIsoSingleFunctor Λ' U d).inv =
      (L((e)^*[ModuleCat.{u + 1} Λ'])).map (tateTwistObjectIsoSingleFunctor Λ' X d).inv ≫
        (leftDerivedUpperStarTateTwistObjectIso Λ' e d).hom := by
    rw [← hA'', ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  exact pullback_aux s₁.symm hκ' hK hpb hSh' hσ' hA'''

end AlgebraicGeometry.Etale
