/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.Constructible

/-!
# Derived scalar extension preserves `Dᵇctf` on the étale site

Let `R ⟶ S` be a homomorphism of finite commutative rings whose exponent is invertible on a
scheme `X` of finite type over a field. Derived extension of scalars
`Ψ = - ⊗ᴸ_R S : D(X_ét, R) ⥤ D(X_ét, S)` carries bounded constructible complexes of finite Tor
amplitude to bounded constructible complexes of finite Tor amplitude
(`AlgebraicGeometry.Etale.constructibleFiniteTor_leftDerivedSheafExtendScalars`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {R S : Type (u + 1)} [CommRing R] [CommRing S] [Algebra R S] [Finite R] [Finite S]

/-- **Derived scalar extension preserves `Dᵇctf`**: for a homomorphism `R ⟶ S` of finite rings
whose exponent is invertible on a scheme `X` of finite type over a field, `K ⊗ᴸ_R S` is bounded
constructible of finite Tor amplitude whenever `K` is. -/
theorem constructibleFiniteTor_leftDerivedSheafExtendScalars {k : Type u} [Field k]
    {X : Scheme.{u}} (aX : X ⟶ Spec (.of k)) [LocallyOfFiniteType aX] [QuasiCompact aX]
    [HasInvertibleExponent R X]
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))}
    (hK : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} R) X K) :
    Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} S) X
      ((L(sheafExtendScalars (algebraMap R S) X)).obj K) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace aX
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian aX }
  obtain ⟨hKb, a, b, ht⟩ := hK
  obtain ⟨Pc, ⟨hPz, hPflat⟩, hPc, ⟨e⟩⟩ :=
    (hasTorAmplitudeIn_iff_exists_flatConstructibleModel R (min a b) b (min_le_right _ _)
      K hKb).1 (hasTorAmplitudeIn_of_torAmplitudeIn (ht.mono (min_le_left _ _) le_rfl))
  have : Pc.IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ hPz i (.inr hi)
  let E := sheafExtendScalars (algebraMap R S) X
  have := E.isIso_leftDerivedFunctorCounit_app_of_kFlat Pc
    (CochainComplex.kFlat_of_isStrictlyLE_of_flat Pc b hPflat)
  let Pe := (E.mapHomologicalComplex (.up ℤ)).obj Pc
  let eL : (L(E)).obj K ≅ DerivedCategory.Q.obj Pe :=
    (L(E)).mapIso (e ≪≫ ((DerivedCategory.quotientCompQhIso _).app Pc).symm) ≪≫
      asIso (E.leftDerivedFunctorCounit.app ((HomotopyCategory.quotient _ _).obj Pc)) ≪≫
      DerivedCategory.Qh.mapIso ((E.mapHomotopyCategoryFactors (.up ℤ)).app Pc) ≪≫
      (DerivedCategory.quotientCompQhIso _).app Pe
  refine (DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} S) X).prop_of_iso eL.symm ?_
  have hz (n : ℤ) (hn : IsZero (Pc.X n)) : IsZero (Pe.X n) := E.map_isZero hn
  have : CochainComplex.IsStrictlyGE Pe (min a b) := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ hz i (hPz i (.inl hi))
  have : CochainComplex.IsStrictlyLE Pe b := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ hz i (hPz i (.inr hi))
  exact DerivedCategory.constructibleFiniteTor_Q_obj Pe (min a b) b
    (fun n ↦ ProEtale.flat_etaleSheafExtendScalars_obj (hPflat n)) (fun n ↦
      have := hPc n
      ProEtale.isConstructibleSheaf_etaleSheafExtendScalars_obj (algebraMap R S) (Pc.X n))

end AlgebraicGeometry.Etale
