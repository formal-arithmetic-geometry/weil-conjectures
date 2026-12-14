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
identifications `Ψ(Λ_X(d)[2d]) ≅ Λ'_X(d)[2d]`, `d ∈ ℕ`
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateShiftIso`), defined on every scheme `X` on
which the characteristics are invertible, are compatible with the derived pullbacks
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateShiftIso_hom_pullback`). Hence the Tate shift
datum of `Ψ`, defined by pulling these identifications back from `Spec ℤ[1/n]`
(`AlgebraicGeometry.Etale.reductionTateShiftData`), is given on every `X` by them
(`AlgebraicGeometry.Etale.reductionTateShiftData_iso`,
`AlgebraicGeometry.Etale.reductionTateShiftData_iso_hom_natCast`). In weight one, the
compatibility with the derived pullbacks is
`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso_one_hom_pullback`.

The proof works in degree zero: `Λ_X(d)` is the flat sheaf `(μₙ ⊗ Λ)^{⊗ d}` placed in degree
zero, on which the commutation `Le^* ⋙ Ψ ⟶ Ψ ⋙ Le^*` is the sheaf-level commutation of the
extension of scalars with the pullback
(`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackMap_app_singleFunctor`), and the sheaf-level
statement is `AlgebraicGeometry.Etale.sheafExtendScalarsTateTwistSheafIso_hom_pullback`.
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

/-- `AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`, unfolded. Rewriting with this
lemma, rather than unfolding the definition, keeps the instance arguments of the composite
syntactically equal to those of the compatibility lemmas used below. -/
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

/-- **The identifications `Ψ Λ_X(d) ≅ Λ'_X(d)` are compatible with the derived pullbacks.** -/
lemma derivedExtendScalarsTateObjectIso_hom_pullback {U X : Scheme.{u}} (e : U ⟶ X)
    [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] (d : ℕ) :
    (derivedExtendScalars hρ ha U).map (leftDerivedUpperStarTateObjectIso e (d : ℤ)).hom ≫
        (derivedExtendScalarsTateObjectIso hρ ha U d).hom =
      (derivedExtendScalarsPullbackMap hρ ha e).app _ ≫
        (L((e)^*[ModuleCat.{u + 1} Λ'])).map (derivedExtendScalarsTateObjectIso hρ ha X d).hom ≫
        (leftDerivedUpperStarTateObjectIso e (d : ℤ)).hom := by
  have := preservesKFlatQuasiIso_extendScalars hρ ha X
  have := preservesKFlatQuasiIso_extendScalars hρ ha U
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
  have hκ := Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_naturality
    (Sheaf.extendScalars U.smallEtaleTopology ρ) hF' (flat_tateTwistSheaf Λ U d) θ.inv
  have hSh := sheafExtendScalarsTateTwistSheafIso_hom_pullback ρ e d
  have hσ' := (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ') e).hom.naturality
    (sheafExtendScalarsTateTwistSheafIso ρ X d).hom
  have hpb := (derivedExtendScalarsPullbackMap hρ ha e).naturality
    (tateTwistObjectIsoSingleFunctor Λ X d).hom
  rw [derivedExtendScalarsTateObjectIso_hom_eq, derivedExtendScalarsTateObjectIso_hom_eq]
  simp only [Functor.map_comp, Category.assoc]
  rw [hθ] at hκ
  have s₁ := congrArg (derivedExtendScalars hρ ha U).map hA
  simp only [Functor.map_comp] at s₁
  have hκ' : (derivedExtendScalars hρ ha U).map ((DerivedCategory.singleFunctor _ 0).map
      ((upperStarComp (ModuleCat.{u + 1} Λ) e _ _ hπ).inv.app
        ((tateSheafTensorInverse Λ).zpow d))) ≫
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

/-- **The identifications `Ψ Λ_X(1) ≅ Λ'_X(1)` are compatible with the derived pullbacks**: the
case `d = 1` of `AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso_hom_pullback`, with the
weight written as the integer `1`. -/
lemma derivedExtendScalarsTateObjectIso_one_hom_pullback {U X : Scheme.{u}} (e : U ⟶ X)
    [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] :
    (derivedExtendScalars hρ ha U).map (leftDerivedUpperStarTateObjectIso (Λ := Λ) e 1).hom ≫
        (derivedExtendScalarsTateObjectIso hρ ha U 1).hom =
      (derivedExtendScalarsPullbackIso hρ ha e).hom.app _ ≫
        (L((e)^*[ModuleCat.{u + 1} Λ'])).map (derivedExtendScalarsTateObjectIso hρ ha X 1).hom ≫
        (leftDerivedUpperStarTateObjectIso (Λ := Λ') e 1).hom := by
  have h := derivedExtendScalarsTateObjectIso_hom_pullback hρ ha e 1
  rw [Nat.cast_one] at h
  exact h

attribute [local instance] derivedExtendScalarsCommShift

/-- **The identifications `Ψ(Λ_X(d)[2d]) ≅ Λ'_X(d)[2d]` are compatible with the derived
pullbacks.** -/
lemma derivedExtendScalarsTateShiftIso_hom_pullback {U X : Scheme.{u}} (e : U ⟶ X)
    [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ' U] [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] (d : ℕ) :
    (derivedExtendScalars hρ ha U).map (leftDerivedUpperStarTateShiftIso Λ e (d : ℤ)).hom ≫
        (derivedExtendScalarsTateShiftIso hρ ha U d).hom =
      (derivedExtendScalarsPullbackMap hρ ha e).app _ ≫
        (L((e)^*[ModuleCat.{u + 1} Λ'])).map (derivedExtendScalarsTateShiftIso hρ ha X d).hom ≫
        (leftDerivedUpperStarTateShiftIso Λ' e (d : ℤ)).hom := by
  have h₀ := derivedExtendScalarsTateObjectIso_hom_pullback hρ ha e d
  have hc := NatTrans.shift_app_comm (derivedExtendScalarsPullbackMap hρ ha e) (2 * (d : ℤ))
    (tateObject Λ X d)
  have hΨ := ((derivedExtendScalars hρ ha U).commShiftIso (2 * (d : ℤ))).hom.naturality
    (leftDerivedUpperStarTateObjectIso e (d : ℤ)).hom
  have hL := ((L((e)^*[ModuleCat.{u + 1} Λ'])).commShiftIso (2 * (d : ℤ))).hom.naturality
    (derivedExtendScalarsTateObjectIso hρ ha X d).hom
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_obj, Functor.comp_map,
    Category.assoc] at hc hΨ hL
  simp only [leftDerivedUpperStarTateShiftIso, derivedExtendScalarsTateShiftIso, Iso.trans_hom,
    Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hΨ, ← Functor.map_comp, h₀, Functor.map_comp, Functor.map_comp,
    reassoc_of% hc, ← reassoc_of% hL]


/-- **The Tate shift datum of the reduction is `Ψ(Λ_X(d)[2d]) ≅ Λ'_X(d)[2d]` on every `X`**: the
identifications pulled back from `Spec ℤ[1/n]` (`AlgebraicGeometry.Etale.reductionTateShiftData`)
are `AlgebraicGeometry.Etale.derivedExtendScalarsTateShiftIso`, for `d ∈ ℕ`. -/
theorem reductionTateShiftData_iso (X : Scheme.{u}) [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] (d : ℕ) :
    (reductionTateShiftData hρ ha).iso X d = derivedExtendScalarsTateShiftIso hρ ha X d := by
  have := HasInvertibleExponent.of_ringHom ρ (invertibleExponentBase.{u} Λ)
  have h := derivedExtendScalarsTateShiftIso_hom_pullback hρ ha
    (toInvertibleExponentBase (Λ := Λ) X) d
  ext
  simp only [reductionTateShiftData, DerivedExtendScalarsTateShiftData.ofBase,
    derivedExtendScalarsTateShiftIsoOfPullback, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_hom, derivedExtendScalarsPullbackIso_hom]
  rw [← h, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- **The Tate shift datum of the reduction in terms of the Tate twists**: in every weight `d ∈ ℕ`,
its component at `X` is `Ψ(Λ_X(d)[2d]) ≅ (Ψ Λ_X(d))[2d] ≅ Λ'_X(d)[2d]`. -/
lemma reductionTateShiftData_iso_hom_natCast (X : Scheme.{u}) [HasInvertibleExponent Λ X]
    [HasInvertibleExponent Λ' X] (d : ℕ) :
    ((reductionTateShiftData hρ ha).iso X d).hom =
      ((derivedExtendScalars hρ ha X).commShiftIso (2 * (d : ℤ))).hom.app _ ≫
        (derivedExtendScalarsTateObjectIso hρ ha X d).hom⟦2 * (d : ℤ)⟧' := by
  rw [reductionTateShiftData_iso]
  rfl

end AlgebraicGeometry.Etale
