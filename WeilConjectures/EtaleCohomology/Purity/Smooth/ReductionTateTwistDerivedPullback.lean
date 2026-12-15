/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionPullbackShift
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistIntegersModPow
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistPullback
public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.TwistPullback
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerivedSingle
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsRestrictScalarsMate

/-!
# The Tate shift datum of the reduction of coefficients on every scheme

Let `ρ : Λ →+* Λ'` be a surjective morphism of commutative rings of positive characteristics with
principal kernel and `Ψ = - ⊗ᴸ_Λ Λ'` the derived extension of scalars of étale sheaves. The
identifications `Ψ(Λ_X(m)[2m]) ≅ Λ'_X(m)[2m]`, `m ∈ ℤ`
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateShiftIso`), defined on every scheme `X` on
which the characteristics are invertible, are compatible with the derived pullbacks
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateShiftIso_hom_pullback`). Hence the Tate shift
datum of `Ψ`, defined by pulling these identifications back from `Spec ℤ[1/n]`
(`AlgebraicGeometry.Etale.reductionTateShiftData`), is given on every `X` by them
(`AlgebraicGeometry.Etale.reductionTateShiftData_iso`,
`AlgebraicGeometry.Etale.reductionTateShiftData_iso_hom_eq`). In weight one, the
compatibility with the derived pullbacks is
`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso_one_hom_pullback`.

The proof works in degree zero: `Λ_X(m)` is the flat sheaf `(μₙ ⊗ Λ)^{⊗ m}` placed in degree
zero, on which the commutation `Le^* ⋙ Ψ ⟶ Ψ ⋙ Le^*` is the sheaf-level commutation of the
extension of scalars with the pullback
(`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackMap_app_singleFunctor`), and the sheaf-level
statement is `AlgebraicGeometry.Etale.sheafExtendScalarsTateTwistSheafIso_hom_pullback`.

## Implementation details

`derivedExtendScalarsTateObjectIso` is unfolded by rewriting with the private lemma
`derivedExtendScalarsTateObjectIso_hom_eq` rather than by unfolding the definition: this keeps the
instance arguments of the composite syntactically equal to those of the compatibility lemmas.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

-- `AlgebraicGeometry.Etale.sheafExtendScalarsTateTwistSheafIso` and
-- `AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso` extend scalars along the instance
-- below. Using it here too keeps the sheaves `Λ' ⊗_Λ F` syntactically equal on both sides, so
-- that the kernel does not have to unfold the extension of scalars to identify them.
attribute [local instance 5000] instEssentiallySmallEtale_reductionTateTwist


variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'}
  (hρ : Function.Surjective ρ) {a : Λ} (ha : RingHom.ker ρ = Ideal.span {a})

/-- **The commutation of `Ψ` with `Le^*` on a flat sheaf placed in degree zero**: on `F[0]`,
the commutation `Ψ(Le^* F[0]) ⟶ Le^*(Ψ F[0])` is `e^*(Λ' ⊗_Λ F) ≅ Λ' ⊗_Λ e^* F`, through the
comparisons `Ψ(G[0]) ≅ (Λ' ⊗_Λ G)[0]` and `Le^*(G[0]) ≅ (e^* G)[0]`. -/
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
  have hpb : derivedExtendScalarsPullbackMap hρ ha e =
      (leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ e).inv := by
    rw [derivedExtendScalarsPullbackMap,
      ← mateEquiv_leftDerivedUpperStarEtaleSheafExtendScalarsIso_inv]
    exact (mateEquiv _ _).symm_apply_apply _
  rw [hpb, ← cancel_epi
    ((leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ e).hom.app _), Iso.hom_inv_id_app_assoc]
  exact h.symm

omit [CommRing Λ] [CommRing Λ'] in
/-- Bookkeeping for `derivedExtendScalarsTateObjectIso_hom_pullback`. -/
private lemma pullback_aux {D : Type*} [Category D]
    {A₀ A₁ A₂ B C Z P₁ P₂ P₃ P₄ P₅ Q₁ Q₂ R₁ S₁ S₂ : D}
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

/-- `AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`, unfolded. -/
private lemma derivedExtendScalarsTateObjectIso_hom_eq (X : Scheme.{u}) [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] (m : ℤ) :
    (derivedExtendScalarsTateObjectIso hρ ha X m).hom =
      haveI := preservesKFlatQuasiIso_extendScalars hρ ha X
      (derivedExtendScalars hρ ha X).map (tateTwistObjectIsoSingleFunctor Λ X m).hom ≫
        ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
          (flat_tateTwistSheaf Λ X m)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map (sheafExtendScalarsTateTwistSheafIso ρ X m).hom ≫
        (tateTwistObjectIsoSingleFunctor Λ' X m).inv :=
  rfl

/-- **The identifications `Ψ Λ_X(m) ≅ Λ'_X(m)` are compatible with the derived pullbacks.** -/
lemma derivedExtendScalarsTateObjectIso_hom_pullback {U X : Scheme.{u}} (e : U ⟶ X)
    [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] (m : ℤ) :
    (derivedExtendScalars hρ ha U).map (leftDerivedUpperStarTateObjectIso e m).hom ≫
        (derivedExtendScalarsTateObjectIso hρ ha U m).hom =
      (derivedExtendScalarsPullbackMap hρ ha e).app _ ≫
        (L((e)^*[ModuleCat.{u + 1} Λ'])).map (derivedExtendScalarsTateObjectIso hρ ha X m).hom ≫
        (leftDerivedUpperStarTateObjectIso e m).hom := by
  have := preservesKFlatQuasiIso_extendScalars hρ ha X
  have := preservesKFlatQuasiIso_extendScalars hρ ha U
  have hπ := (comp_toInvertibleExponentBase (Λ := Λ) e).symm
  let θ := (upperStarComp (ModuleCat.{u + 1} Λ) e _ _ hπ).app ((tateSheafTensorInverse Λ).zpow m)
  have hθ : θ.inv = (upperStarComp (ModuleCat.{u + 1} Λ) e _ _ hπ).inv.app
    ((tateSheafTensorInverse Λ).zpow m) := rfl
  have hF' : ObjectProperty.flat ((e)^*[ModuleCat.{u + 1} Λ].obj (tateTwistSheaf Λ X m)) :=
    ObjectProperty.prop_of_iso _ θ (flat_tateTwistSheaf Λ U m)
  have hA := leftDerivedUpperStar_map_tateTwistObjectIsoSingleFunctor Λ e m
  have hA' := leftDerivedUpperStar_map_tateTwistObjectIsoSingleFunctor Λ' e m
  have hK := derivedExtendScalarsPullbackMap_app_singleFunctor hρ ha e
    (flat_tateTwistSheaf Λ X m) hF'
  have hκ := Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_naturality
    (Sheaf.extendScalars U.smallEtaleTopology ρ) hF' (flat_tateTwistSheaf Λ U m) θ.inv
  have hSh := sheafExtendScalarsTateTwistSheafIso_hom_pullback ρ e m
  have hσ' := (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ') e).hom.naturality
    (sheafExtendScalarsTateTwistSheafIso ρ X m).hom
  have hpb := (derivedExtendScalarsPullbackMap hρ ha e).naturality
    (tateTwistObjectIsoSingleFunctor Λ X m).hom
  rw [derivedExtendScalarsTateObjectIso_hom_eq, derivedExtendScalarsTateObjectIso_hom_eq]
  simp only [Functor.map_comp, Category.assoc]
  rw [hθ] at hκ
  have s₁ := congrArg (derivedExtendScalars hρ ha U).map hA
  simp only [Functor.map_comp] at s₁
  have hκ' : (derivedExtendScalars hρ ha U).map ((DerivedCategory.singleFunctor _ 0).map
      ((upperStarComp (ModuleCat.{u + 1} Λ) e _ _ hπ).inv.app
        ((tateSheafTensorInverse Λ).zpow m))) ≫
      ((Sheaf.extendScalars U.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
        (flat_tateTwistSheaf Λ U m)).hom = _ := hκ
  have hSh' := congrArg (DerivedCategory.singleFunctor (Sheaf U.smallEtaleTopology
    (ModuleCat.{u + 1} Λ')) 0).map hSh
  simp only [Functor.map_comp] at hSh'
  simp only [Functor.comp_map] at hσ' hpb
  have hA'' := hA' =≫ (tateTwistObjectIsoSingleFunctor Λ' U m).inv
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hA''
  have hA''' : (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ') e).hom.app
      (tateTwistSheaf Λ' X m) ≫ (DerivedCategory.singleFunctor _ 0).map
        ((upperStarComp (ModuleCat.{u + 1} Λ') e _ _
          (comp_toInvertibleExponentBase (Λ := Λ') e).symm).inv.app
          ((tateSheafTensorInverse Λ').zpow m)) ≫ (tateTwistObjectIsoSingleFunctor Λ' U m).inv =
      (L((e)^*[ModuleCat.{u + 1} Λ'])).map (tateTwistObjectIsoSingleFunctor Λ' X m).inv ≫
        (leftDerivedUpperStarTateTwistObjectIso Λ' e m).hom := by
    rw [← hA'', ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  exact pullback_aux s₁.symm hκ' hK hpb hSh' hσ' hA'''

/-- **The identifications `Ψ Λ_X(1) ≅ Λ'_X(1)` are compatible with the derived pullbacks**: the
case `m = 1` of `AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso_hom_pullback`,
written with the isomorphism `AlgebraicGeometry.Etale.derivedExtendScalarsPullbackIso`. -/
lemma derivedExtendScalarsTateObjectIso_one_hom_pullback {U X : Scheme.{u}} (e : U ⟶ X)
    [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] :
    (derivedExtendScalars hρ ha U).map (leftDerivedUpperStarTateObjectIso (Λ := Λ) e 1).hom ≫
        (derivedExtendScalarsTateObjectIso hρ ha U 1).hom =
      (derivedExtendScalarsPullbackIso hρ ha e).hom.app _ ≫
        (L((e)^*[ModuleCat.{u + 1} Λ'])).map (derivedExtendScalarsTateObjectIso hρ ha X 1).hom ≫
        (leftDerivedUpperStarTateObjectIso (Λ := Λ') e 1).hom :=
  derivedExtendScalarsTateObjectIso_hom_pullback hρ ha e 1

attribute [local instance] derivedExtendScalarsCommShift

/-- **The identifications `Ψ(Λ_X(m)[2m]) ≅ Λ'_X(m)[2m]` are compatible with the derived
pullbacks.** -/
lemma derivedExtendScalarsTateShiftIso_hom_pullback {U X : Scheme.{u}} (e : U ⟶ X)
    [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] (m : ℤ) :
    (derivedExtendScalars hρ ha U).map (leftDerivedUpperStarTateShiftIso Λ e m).hom ≫
        (derivedExtendScalarsTateShiftIso hρ ha U m).hom =
      (derivedExtendScalarsPullbackMap hρ ha e).app _ ≫
        (L((e)^*[ModuleCat.{u + 1} Λ'])).map (derivedExtendScalarsTateShiftIso hρ ha X m).hom ≫
        (leftDerivedUpperStarTateShiftIso Λ' e m).hom := by
  have h₀ := derivedExtendScalarsTateObjectIso_hom_pullback hρ ha e m
  have hc := NatTrans.shift_app_comm (derivedExtendScalarsPullbackMap hρ ha e) (2 * m)
    (tateObject Λ X m)
  have hΨ := ((derivedExtendScalars hρ ha U).commShiftIso (2 * m)).hom.naturality
    (leftDerivedUpperStarTateObjectIso e m).hom
  have hL := ((L((e)^*[ModuleCat.{u + 1} Λ'])).commShiftIso (2 * m)).hom.naturality
    (derivedExtendScalarsTateObjectIso hρ ha X m).hom
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_obj, Functor.comp_map,
    Category.assoc] at hc hΨ hL
  simp only [leftDerivedUpperStarTateShiftIso, derivedExtendScalarsTateShiftIso, Iso.trans_hom,
    Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hΨ, ← Functor.map_comp, h₀, Functor.map_comp, Functor.map_comp,
    reassoc_of% hc, ← reassoc_of% hL]


/-- **The Tate shift datum of the reduction is `Ψ(Λ_X(m)[2m]) ≅ Λ'_X(m)[2m]` on every `X`**: the
identifications pulled back from `Spec ℤ[1/n]` (`AlgebraicGeometry.Etale.reductionTateShiftData`)
are `AlgebraicGeometry.Etale.derivedExtendScalarsTateShiftIso`, for `m ∈ ℤ`. -/
theorem reductionTateShiftData_iso (X : Scheme.{u}) [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] (m : ℤ) :
    (reductionTateShiftData hρ ha).iso X m = derivedExtendScalarsTateShiftIso hρ ha X m := by
  have := HasInvertibleExponent.of_ringHom ρ (invertibleExponentBase.{u} Λ)
  have h := derivedExtendScalarsTateShiftIso_hom_pullback hρ ha
    (toInvertibleExponentBase (Λ := Λ) X) m
  ext
  simp only [reductionTateShiftData, DerivedExtendScalarsTateShiftData.ofBase,
    derivedExtendScalarsTateShiftIsoOfPullback, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_hom, derivedExtendScalarsPullbackIso_hom]
  rw [← h, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- **The Tate shift datum of the reduction in terms of the Tate twists**: in every weight `m ∈ ℤ`,
its component at `X` is `Ψ(Λ_X(m)[2m]) ≅ (Ψ Λ_X(m))[2m] ≅ Λ'_X(m)[2m]`. -/
lemma reductionTateShiftData_iso_hom_eq (X : Scheme.{u}) [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] (m : ℤ) :
    ((reductionTateShiftData hρ ha).iso X m).hom =
      ((derivedExtendScalars hρ ha X).commShiftIso (2 * m)).hom.app _ ≫
        (derivedExtendScalarsTateObjectIso hρ ha X m).hom⟦2 * m⟧' := by
  rw [reductionTateShiftData_iso]
  rfl

end AlgebraicGeometry.Etale
