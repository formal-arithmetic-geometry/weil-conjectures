/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateInvCounit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsCompIso
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsCompShriek
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsLowerShriek
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsUpperShriek

/-!
# The counit of `Rf_! ⊣ f^!` and the composition of coefficient changes

For a coefficient change `Λ ⟶ Λ'` with extensions of scalars `T`, write
`c_! : Rf_! ⋙ T ≅ T ⋙ Rf_!` for the comparison of compactly supported direct images and
`c^! : f^! ⋙ T ⟶ T ⋙ f^!` for the mate of `c_!⁻¹` under the adjunctions `Rf_! ⊣ f^!`.

* **Counit.** `ε'_{T N} ∘ Rf_!(c^!_N) ∘ c_!(f^! N) = T(ε_N)`
  (`CategoryTheory.hom_app_comp_map_mateEquiv_app_comp_counit`), for
  - the comparison `ProEtale.CondensedRing.derivedLowerShriekHom` along a flat coefficient change
    and `ProEtale.CondensedRing.derivedLowerShriekHomOfCompactification` along an arbitrary one, on
    unbounded derived categories, given right adjoints of `Rf_!` and assuming the comparison
    invertible;
  - the coefficient changes `𝒪_E ⟶ E`, `E ⟶ F`, `E ⟶ ℚ̄_ℓ` and `𝒪_E ⟶ ℚ̄_ℓ` on bounded
    constructible complexes, with `c^!` written as the mate of `c_!⁻¹` (the exchanges
    `boundedConstructibleUpperShriekExtendScalars` etc. are these mates by definition).
* **Transitivity.** For `c = a ≫ b` not necessarily flat, the comparison
  `derivedLowerShriekHomOfCompactification c` is the composite of those for `a` and `b`
  (`ProEtale.CondensedRing.derivedLowerShriekHomOfCompactification_comp_app`), and so is the `f^!`
  comparison
  (`ProEtale.CondensedRing.mateEquiv_inv_derivedLowerShriekHomOfCompactification_comp_app`).
  On bounded constructible complexes, the `f^!` comparison for `𝒪_E ⟶ ℚ̄_ℓ` is the composite of
  those for `𝒪_E ⟶ E` and `E ⟶ ℚ̄_ℓ`
  (`ProEtale.CondensedRing.boundedConstructibleUpperShriekIntegersToPadicAlgCl_app`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme TwoSquare

section Unbounded

variable {Λ Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] [MonObj Λ''] [IsCommMonObj Λ'']
  (a : Λ ⟶ Λ') [IsMonHom a] (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c]
  {X Y : Scheme.{u}}

section OfCompactification

variable {f : X ⟶ Y} (cf : Compactification f)

/-- The components of the change-of-coefficients map for `Rf_!(c)`. -/
lemma derivedLowerShriekHomOfCompactification_app
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))) :
    (derivedLowerShriekHomOfCompactification a cf).app K =
      (derivedUpperStarExtendScalarsPushHom a cf.g).app (D((cf.i)_!open⟦Λ⟧).obj K) ≫
        R((cf.g)_*⟦Λ'⟧).map ((derivedOpenImmersionShriekIso a cf.i).hom.app K) := by
  simp only [derivedLowerShriekHomOfCompactification, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]

/-- **The change-of-coefficients map for `Rf_!(c)` is transitive**, for coefficient changes which
need not be flat: for `c = a ≫ b`, the comparison `Rf_!(c) ⋙ T_c ⟶ T_c ⋙ Rf_!(c)` is the
composite of the comparisons for `a` and `b`, up to the transitivity isomorphisms
`T_c ≅ T_a ⋙ T_b` (`Mod.derivedExtendScalarsCompIso`) on `Y` and on `X`. -/
theorem derivedLowerShriekHomOfCompactification_comp_app (hc : a ≫ b = c)
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))) :
    (derivedLowerShriekHomOfCompactification c cf).app K =
      (Mod.derivedExtendScalarsCompIso (coefficientMap a Y) (coefficientMap b Y)
          (coefficientMap c Y) (coefficientMap_comp_eq a b c hc Y)).hom.app
          (Rf_!(cf)⟦Λ⟧.obj K) ≫
        L(Mod.extendScalars (coefficientMap b Y)).map
          ((derivedLowerShriekHomOfCompactification a cf).app K) ≫
        (derivedLowerShriekHomOfCompactification b cf).app
          (L(Mod.extendScalars (coefficientMap a X)).obj K) ≫
        Rf_!(cf)⟦Λ''⟧.map ((Mod.derivedExtendScalarsCompIso (coefficientMap a X)
          (coefficientMap b X) (coefficientMap c X)
          (coefficientMap_comp_eq a b c hc X)).inv.app K) := by
  simp only [derivedLowerShriekHomOfCompactification_app]
  simp only [derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp a b c cf.g hc,
    derivedOpenImmersionShriekIso_hom_app_comp a b c cf.i hc]
  have hn := (derivedUpperStarExtendScalarsPushHom b cf.g).naturality
    ((derivedOpenImmersionShriekIso a cf.i).hom.app K)
  simp only [Functor.comp_map] at hn
  have hθ : R((cf.g)_*⟦Λ''⟧).map
        ((Mod.derivedExtendScalarsCompIso (coefficientMap a _) (coefficientMap b _)
          (coefficientMap c _) (coefficientMap_comp_eq a b c hc cf.Z)).inv.app
          (D((cf.i)_!open⟦Λ⟧).obj K)) ≫
      R((cf.g)_*⟦Λ''⟧).map
        ((Mod.derivedExtendScalarsCompIso (coefficientMap a _) (coefficientMap b _)
          (coefficientMap c _) (coefficientMap_comp_eq a b c hc cf.Z)).hom.app
          (D((cf.i)_!open⟦Λ⟧).obj K)) = 𝟙 _ := by
    simp [← Functor.map_comp]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hθ, reassoc_of% hn]
  rfl

variable {UΛ : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) ⥤
      DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))}
    {UΛ' : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ' Y)) ⥤
      DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ' X))}
    {UΛ'' : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ'' Y)) ⥤
      DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ'' X))}

/-- **The `f^!` comparison is transitive in the coefficients**, for coefficient changes which
need not be flat. Let `Rf_!(c) ⊣ f^!` over `Λ`, `Λ'` and `Λ''`, and suppose that the
change-of-coefficients maps for `Rf_!(c)` along `a`, `b` and `c = a ≫ b` are isomorphisms. The
`f^!` comparisons `f^! ⋙ T ⟶ T ⋙ f^!`, the mates of their inverses, compose: the one for `c` is
the composite of those for `a` and `b`, up to the transitivity isomorphisms `T_c ≅ T_a ⋙ T_b`. -/
theorem mateEquiv_inv_derivedLowerShriekHomOfCompactification_comp_app (hc : a ≫ b = c)
    (adj : Rf_!(cf)⟦Λ⟧ ⊣ UΛ) (adj' : Rf_!(cf)⟦Λ'⟧ ⊣ UΛ') (adj'' : Rf_!(cf)⟦Λ''⟧ ⊣ UΛ'')
    [IsIso (derivedLowerShriekHomOfCompactification a cf)]
    [IsIso (derivedLowerShriekHomOfCompactification b cf)]
    [IsIso (derivedLowerShriekHomOfCompactification c cf)]
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))) :
    (mateEquiv adj adj''
        (TwoSquare.mk _ _ _ _ (inv (derivedLowerShriekHomOfCompactification c cf)))).app K =
      (Mod.derivedExtendScalarsCompIso (coefficientMap a X) (coefficientMap b X)
          (coefficientMap c X) (coefficientMap_comp_eq a b c hc X)).hom.app (UΛ.obj K) ≫
        L(Mod.extendScalars (coefficientMap b X)).map ((mateEquiv adj adj'
          (TwoSquare.mk _ _ _ _ (inv (derivedLowerShriekHomOfCompactification a cf)))).app K) ≫
        (mateEquiv adj' adj''
          (TwoSquare.mk _ _ _ _ (inv (derivedLowerShriekHomOfCompactification b cf)))).app
          (L(Mod.extendScalars (coefficientMap a Y)).obj K) ≫
        UΛ''.map ((Mod.derivedExtendScalarsCompIso (coefficientMap a Y) (coefficientMap b Y)
          (coefficientMap c Y) (coefficientMap_comp_eq a b c hc Y)).inv.app K) :=
  mateEquiv_inv_app_comp_of_app_comp adj adj' adj''
    (Mod.derivedExtendScalarsCompIso _ _ _ (coefficientMap_comp_eq a b c hc X))
    (Mod.derivedExtendScalarsCompIso _ _ _ (coefficientMap_comp_eq a b c hc Y))
    (derivedLowerShriekHomOfCompactification a cf) (derivedLowerShriekHomOfCompactification b cf)
    (derivedLowerShriekHomOfCompactification c cf)
    (fun M => by rw [derivedLowerShriekHomOfCompactification_comp_app a b c cf hc M]) K

/-- **Scalar extension of the counit of `Rf_!(c) ⊣ f^!` is the counit**, for a coefficient change
which need not be flat: if the change-of-coefficients map `c_!` for `Rf_!(c)` is an isomorphism
and `c^!` is the mate of its inverse, then `ε'_{T N} ∘ Rf_!(c^!_N) ∘ c_!(f^! N) = T(ε_N)`. -/
theorem derivedLowerShriekHomOfCompactification_app_comp_counit (adj : Rf_!(cf)⟦Λ⟧ ⊣ UΛ)
    (adj' : Rf_!(cf)⟦Λ'⟧ ⊣ UΛ') [IsIso (derivedLowerShriekHomOfCompactification a cf)]
    (N : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))) :
    (derivedLowerShriekHomOfCompactification a cf).app (UΛ.obj N) ≫
        Rf_!(cf)⟦Λ'⟧.map ((mateEquiv adj adj'
          (TwoSquare.mk _ _ _ _ (inv (derivedLowerShriekHomOfCompactification a cf)))).app N) ≫
        adj'.counit.app (L(Mod.extendScalars (coefficientMap a Y)).obj N) =
      L(Mod.extendScalars (coefficientMap a Y)).map (adj.counit.app N) :=
  app_comp_map_mateEquiv_inv_app_comp_counit adj adj' _ N

end OfCompactification

section Flat

variable [∀ X : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a X))]
  (f : X ⟶ Y) [HasCompactification f]
  {UΛ : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)) ⥤
      DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))}
    {UΛ' : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ' Y)) ⥤
      DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ' X))}

/-- **Scalar extension of the counit of `Rf_! ⊣ f^!` is the counit**, for a flat coefficient
change: if the comparison `c_! : Rf_! ⋙ T ⟶ T ⋙ Rf_!` is an isomorphism and `c^!` is the mate of
its inverse, then `ε'_{T N} ∘ Rf_!(c^!_N) ∘ c_!(f^! N) = T(ε_N)`. -/
theorem derivedLowerShriekHom_app_comp_counit (adj : R(f)_!⟦Λ⟧ ⊣ UΛ)
    (adj' : R(f)_!⟦Λ'⟧ ⊣ UΛ') [IsIso (derivedLowerShriekHom a f)]
    (N : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))) :
    (derivedLowerShriekHom a f).app (UΛ.obj N) ≫
        R(f)_!⟦Λ'⟧.map ((mateEquiv adj adj'
          (TwoSquare.mk _ _ _ _ (inv (derivedLowerShriekHom a f)))).app N) ≫
        adj'.counit.app (L(Mod.extendScalars (coefficientMap a Y)).obj N) =
      L(Mod.extendScalars (coefficientMap a Y)).map (adj.counit.app N) :=
  app_comp_map_mateEquiv_inv_app_comp_counit adj adj' _ N

end Flat

end Unbounded

section BoundedConstructible

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)
  {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (f : X ⟶ Y)

/-- **Scalar extension of the counit of `Rf_! ⊣ f^!` is the counit**, for `𝒪_E ⟶ E` on bounded
constructible complexes: `ε'_{T N} ∘ Rf_!(β_N) ∘ c_!(f^! N) = T(ε_N)`, where `c_!` is the
(Shriek) comparison and `β` the exchange for `f^!`, the mate of `c_!⁻¹`
(`boundedConstructibleUpperShriekExtendScalars_eq_mateEquiv`). -/
theorem boundedConstructibleLowerShriekExtendScalarsIso_hom_app_comp_counit
    (N : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f).hom.app
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val f).obj N) ≫
        (ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E f).map
          ((mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
            (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
            (TwoSquare.mk _ _ _ _
              (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f).inv)).app N) ≫
        (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f).counit.app
          ((boundedConstructibleExtendScalars Y.left ℓ E).obj N) =
      (boundedConstructibleExtendScalars Y.left ℓ E).map
        ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f).counit.app N) :=
  hom_app_comp_map_mateEquiv_app_comp_counit
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
    (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f) N

/-- **Scalar extension of the counit of `Rf_! ⊣ f^!` is the counit**, for `E ⟶ ℚ̄_ℓ` on bounded
constructible complexes: `ε'_{T N} ∘ Rf_!(β_N) ∘ c_!(f^! N) = T(ε_N)`, where `β` is the mate of
`c_!⁻¹` (`boundedConstructibleUpperShriekToPadicAlgCl_eq_mateEquiv`). -/
theorem boundedConstructibleLowerShriekToPadicAlgClIso_hom_app_comp_counit
    (N : Dᵇc(Y.left)⟦Profinite.continuousMapRingObj E.val⟧) :
    (boundedConstructibleLowerShriekToPadicAlgClIso ℓ E f).hom.app
        ((ContinuousMapRingObj.boundedConstructibleUpperShriek ℓ E f).obj N) ≫
        (boundedConstructibleLowerShriek ℓ f).map
          ((mateEquiv (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
            (boundedConstructibleUpperShriekAdjunction ℓ f)
            (TwoSquare.mk _ _ _ _
              (boundedConstructibleLowerShriekToPadicAlgClIso ℓ E f).inv)).app N) ≫
        (boundedConstructibleUpperShriekAdjunction ℓ f).counit.app
          ((boundedConstructibleToPadicAlgCl Y.left ℓ E).obj N) =
      (boundedConstructibleToPadicAlgCl Y.left ℓ E).map
        ((ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f).counit.app N) :=
  hom_app_comp_map_mateEquiv_app_comp_counit
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
    (boundedConstructibleUpperShriekAdjunction ℓ f)
    (boundedConstructibleLowerShriekToPadicAlgClIso ℓ E f) N

/-- **Scalar extension of the counit of `Rf_! ⊣ f^!` is the counit**, for finite subextensions
`E ≤ F` on bounded constructible complexes: `ε'_{T N} ∘ Rf_!(β_N) ∘ c_!(f^! N) = T(ε_N)`, where
`β` (`boundedConstructibleUpperShriekExtendScalarsSubfield`) is the mate of `c_!⁻¹`. -/
theorem boundedConstructibleLowerShriekExtendScalarsSubfieldIso_hom_app_comp_counit
    {E F : PadicAlgCl.FiniteIntermediateField ℓ} (h : E ≤ F)
    (N : Dᵇc(Y.left)⟦Profinite.continuousMapRingObj E.val⟧) :
    (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h f).hom.app
        ((ContinuousMapRingObj.boundedConstructibleUpperShriek ℓ E f).obj N) ≫
        (ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ F f).map
          ((mateEquiv (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
            (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ F f)
            (TwoSquare.mk _ _ _ _
              (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h f).inv)).app N) ≫
        (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ F f).counit.app
          ((boundedConstructibleExtendScalarsSubfield Y.left ℓ h).obj N) =
      (boundedConstructibleExtendScalarsSubfield Y.left ℓ h).map
        ((ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f).counit.app N) :=
  hom_app_comp_map_mateEquiv_app_comp_counit
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ F f)
    (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h f) N

/-- **Scalar extension of the counit of `Rf_! ⊣ f^!` is the counit**, for the composite
`𝒪_E ⟶ E ⟶ ℚ̄_ℓ` on bounded constructible complexes: `ε'_{T N} ∘ Rf_!(β_N) ∘ c_!(f^! N) = T(ε_N)`,
where `c_!` is the inverse of `boundedConstructibleLowerShriekIntegersToPadicAlgClIso` and `β`
(`boundedConstructibleUpperShriekIntegersToPadicAlgCl`) is the mate of `c_!⁻¹`. -/
theorem boundedConstructibleLowerShriekIntegersToPadicAlgClIso_inv_app_comp_counit
    (N : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E f).inv.app
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val f).obj N) ≫
        (boundedConstructibleLowerShriek ℓ f).map
          ((mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
            (boundedConstructibleUpperShriekAdjunction ℓ f)
            (TwoSquare.mk _ _ _ _
              (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E f).hom)).app N) ≫
        (boundedConstructibleUpperShriekAdjunction ℓ f).counit.app
          ((boundedConstructibleExtendScalars Y.left ℓ E ⋙
            boundedConstructibleToPadicAlgCl Y.left ℓ E).obj N) =
      (boundedConstructibleExtendScalars Y.left ℓ E ⋙
          boundedConstructibleToPadicAlgCl Y.left ℓ E).map
        ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f).counit.app N) :=
  hom_app_comp_map_mateEquiv_app_comp_counit
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (boundedConstructibleUpperShriekAdjunction ℓ f)
    (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E f).symm N

/-- The exchange for `f^!` along `𝒪_E ⟶ ℚ̄_ℓ` is the mate of the horizontal composite of the
inverses of the (Shriek) comparisons along `𝒪_E ⟶ E` and `E ⟶ ℚ̄_ℓ`. -/
lemma boundedConstructibleUpperShriekIntegersToPadicAlgCl_eq_mateEquiv :
    boundedConstructibleUpperShriekIntegersToPadicAlgCl ℓ E f =
      mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
        (boundedConstructibleUpperShriekAdjunction ℓ f)
        (Functor.isoHComp (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f).symm
          (boundedConstructibleLowerShriekToPadicAlgClIso ℓ E f).symm).hom :=
  rfl

/-- **The `f^!` comparison is transitive** for `𝒪_E ⟶ E ⟶ ℚ̄_ℓ` on bounded constructible
complexes: the exchange `β` for the composite
(`boundedConstructibleUpperShriekIntegersToPadicAlgCl`) is `T'_X(β_{𝒪_E,E})` followed by
`β_{E,ℚ̄_ℓ}` at `T_Y N`, where `β_{𝒪_E,E}` and `β_{E,ℚ̄_ℓ}` are the mates of the inverses of the
(Shriek) comparisons
(`boundedConstructibleUpperShriekExtendScalars_eq_mateEquiv`,
`boundedConstructibleUpperShriekToPadicAlgCl_eq_mateEquiv`). -/
theorem boundedConstructibleUpperShriekIntegersToPadicAlgCl_app
    (N : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleUpperShriekIntegersToPadicAlgCl ℓ E f).app N =
      (boundedConstructibleToPadicAlgCl X.left ℓ E).map
          ((mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
            (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
            (TwoSquare.mk _ _ _ _
              (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f).inv)).app N) ≫
        (mateEquiv (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
            (boundedConstructibleUpperShriekAdjunction ℓ f)
            (TwoSquare.mk _ _ _ _ (boundedConstructibleLowerShriekToPadicAlgClIso ℓ E f).inv)).app
          ((boundedConstructibleExtendScalars Y.left ℓ E).obj N) :=
  (congrArg (fun t ↦ NatTrans.app t N)
    (boundedConstructibleUpperShriekIntegersToPadicAlgCl_eq_mateEquiv ℓ E f)).trans
    (mateEquiv_hComp_app (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
      (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
      (boundedConstructibleUpperShriekAdjunction ℓ f)
      (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f).symm.hom
      (boundedConstructibleLowerShriekToPadicAlgClIso ℓ E f).symm.hom N)

end BoundedConstructible

end AlgebraicGeometry.ProEtale.CondensedRing
