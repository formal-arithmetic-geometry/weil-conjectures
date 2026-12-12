module

public import WeilConjectures.Scratch.B

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'}
  (hρ : Function.Surjective ρ) {a : Λ} (ha : RingHom.ker ρ = Ideal.span {a})
  [NeZero (ringChar Λ)] [NeZero (ringChar Λ')]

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
  haveI := HasInvertibleExponent.of_ringHom ρ (invertibleExponentBase.{u} Λ)
  have h := derivedExtendScalarsTateShiftIso_hom_pullback hρ ha
    (toInvertibleExponentBase (Λ := Λ) X) d
  ext
  simp only [reductionTateShiftData, DerivedExtendScalarsTateShiftData.ofBase,
    derivedExtendScalarsTateShiftIsoOfPullback, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_hom, derivedExtendScalarsPullbackIso_hom, Category.assoc]
  rw [← h, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

end AlgebraicGeometry.Etale
