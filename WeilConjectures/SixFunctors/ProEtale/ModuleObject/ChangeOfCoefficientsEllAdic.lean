/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.OverPullbackFiniteType
public import WeilConjectures.Compactification.Over
public import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsCompIso
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsLowerShriek
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.Compatibility
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.ExtendScalarsConstructible
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionConstructible
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.TwoColimitEssSurjGenerators
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProjectionFormulaExtendScalars
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedPullIsoNonFlat
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushIntegersModPowFinal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushIntegralDerivedIso
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushPadicIntegersFinite
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushPadicSubfieldFinite
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushResidueFinal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ReductionConstructible

/-!
# Change of `ℓ`-adic coefficients for `Rf_*` and `Rf_!`

Fix a prime `ℓ`. The elementary `ℓ`-adic coefficient changes
(`ProEtale.CondensedRing.ellAdicCoefficientChange`) are the morphisms of commutative condensed
rings
* `𝒪_E ⟶ E` (inverting `ℓ`),
* `E ⟶ F` and `𝒪_E ⟶ 𝒪_F` for finite subextensions `E ≤ F` of `ℚ̄_ℓ / ℚ_ℓ`,
* `E ⟶ ℚ̄_ℓ`,
* `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` and `𝒪_E ⟶ 𝔽_E` (reductions),

and `ProEtale.CondensedRing.ellAdicCoefficientChangeComposite` is the class of their (nonempty)
finite composites. For such a composite `Λ ⟶ Λ'`, in the namespace
`ProEtale.CondensedRing.ellAdicCoefficientChangeComposite`:

* the derived extension of scalars `Λ' ⊗ᴸ_Λ -` preserves bounded constructible complexes on a
  noetherian scheme (`boundedConstructible_extendScalars`);
* **direct images**: for a quasi-compact quasi-separated morphism `f : X ⟶ Y` with `X`
  noetherian, the comparison `(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an isomorphism for every bounded
  constructible `K` (`isIso_derivedUpperStarExtendScalarsPushHom_app`);
* **compactly supported direct images**: for a compactification `X ⟶[i] Z ⟶[g] Y` of `f` with
  `Z` noetherian, the comparison `(Rf_! K)_{Λ'} ⟶ Rf_!(K_{Λ'})` is an isomorphism for every
  bounded constructible `K` (`isIso_derivedLowerShriekHomOfCompactification_app`).

In particular both hold for morphisms of separated schemes of finite type over a field
(`isIso_derivedUpperStarExtendScalarsPushHom_app_of_over`,
`isIso_derivedLowerShriekHomOfCompactification_app_of_over`).

For each elementary change, (Push) holds on bounded below complexes: for the flat ones this is
the derived (Push) of the flat theory, the two comparisons agreeing
(`ProEtale.CondensedRing.derivedUpperStarExtendScalarsPushHom_eq_derivedPushHom`). Composites are
handled by the transitivity of the comparison
(`ProEtale.CondensedRing.isIso_derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp`),
bounded constructible complexes being bounded below and preserved by each elementary change. The
compactly supported case is the proper case at `j_! K`, extension by zero preserving bounded
constructible complexes.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

/-- A morphism of commutative ring objects as a morphism of `CommMon`. -/
noncomputable abbrev toCommMonHom {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] :
    CommMon.mk Λ ⟶ CommMon.mk Λ' :=
  CommMon.homMk (Mon.ofHom a)

section

variable {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})}

/-- The underlying morphism `A.X ⟶ B.X` of commutative ring objects of a morphism of `CommMon`. -/
abbrev ofCommMonHom (a : A ⟶ B) : A.X ⟶ B.X :=
  a.hom.hom

instance (a : A ⟶ B) : IsMonHom (ofCommMonHom a) :=
  inferInstanceAs (IsMonHom a.hom.hom)

end

section Transfer

/-! The comparison for a morphism `b` of `CommMon` which is `toCommMonHom a` up to equality is
identified with the comparison for `a` as natural transformations, before evaluating at an
object: comparing the components directly makes the elaborator and the kernel unfold the
comparison. -/

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] {X Y : Scheme.{u}} (f : X ⟶ Y)
  {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} (b : A ⟶ B)
  (hA : A = CommMon.mk Λ) (hB : B = CommMon.mk Λ') (hb : HEq b (toCommMonHom a))
  (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X)))

include hA hB hb in
/-- Let `P` be a property of complexes over every coefficient ring. If (Push) for `a` is
invertible on complexes satisfying `P`, so is (Push) for a morphism `b` of `CommMon` equal to
`toCommMonHom a`, at every `K` satisfying `P`. -/
lemma isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq
    (P : ∀ (Λ₀ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ₀]
      [IsCommMonObj Λ₀], ObjectProperty (DerivedCategory (Mod (Sheaf (ProEt.topology X)
        Ab.{u + 1}) (condensedRingObj Λ₀ X))))
    (hK : P A.X K)
    (h : ∀ K' : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)), P Λ K' →
        IsIso ((derivedUpperStarExtendScalarsPushHom a f).app K')) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom b) f).app K) := by
  subst hA hB
  cases hb
  have e : derivedUpperStarExtendScalarsPushHom (ofCommMonHom (toCommMonHom a)) f =
      derivedUpperStarExtendScalarsPushHom a f := rfl
  rw [e]
  exact h K hK

include hA hB hb in
/-- For a flat `a`: if the derived (Push) of the flat theory is invertible on complexes in
degrees `≥ n`, so is (Push) for a morphism `b` of `CommMon` equal to `toCommMonHom a`. -/
private lemma isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq_of_derivedPushHom
    (n : ℤ) [K.IsGE n]
    [∀ X : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a X))]
    (h : ∀ (K' : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) [K'.IsGE n], IsIso ((derivedPushHom a f).app K')) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom b) f).app K) :=
  isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq a f b hA hB hb K
    (fun _ _ _ K' ↦ K'.IsGE n) ‹_› fun K' _ ↦ by
      rw [derivedUpperStarExtendScalarsPushHom_eq_derivedPushHom]
      exact h K'

end Transfer

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The elementary `ℓ`-adic coefficient changes: `𝒪_E ⟶ E`, `E ⟶ F` and `𝒪_E ⟶ 𝒪_F` for
`E ≤ F`, `E ⟶ ℚ̄_ℓ`, `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` and `𝒪_E ⟶ 𝔽_E`, for finite subextensions `E, F` of
`ℚ̄_ℓ / ℚ_ℓ`. -/
inductive ellAdicCoefficientChange :
    MorphismProperty (CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}))
  | padicIntegersToSubfield (E : FiniteIntermediateField ℓ) :
      ellAdicCoefficientChange (toCommMonHom (padicIntegersRingObjToContinuousMapRingObj ℓ E))
  | subfieldMap {E F : FiniteIntermediateField ℓ} (h : E ≤ F) :
      ellAdicCoefficientChange (toCommMonHom (Profinite.padicSubfieldRingObjMap ℓ h))
  | integersMap {E F : FiniteIntermediateField ℓ} (h : E ≤ F) :
      ellAdicCoefficientChange (toCommMonHom (finiteCoefficientIntegersPointMap ℓ h))
  | subfieldToPadicAlgCl (E : FiniteIntermediateField ℓ) :
      ellAdicCoefficientChange (toCommMonHom (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E))
  | integersModPow (E : FiniteIntermediateField ℓ) (n : ℕ) :
      ellAdicCoefficientChange
        (toCommMonHom (Profinite.padicIntegersRingObjToIntegersModPow ℓ E.val n))
  | residueField (E : FiniteIntermediateField ℓ) :
      ellAdicCoefficientChange (toCommMonHom (Profinite.padicIntegersRingObjToResidueField ℓ E.val))

/-- The finite (nonempty) composites of elementary `ℓ`-adic coefficient changes. -/
inductive ellAdicCoefficientChangeComposite :
    MorphismProperty (CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}))
  | of {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} (a : A ⟶ B)
      (ha : ellAdicCoefficientChange ℓ a) : ellAdicCoefficientChangeComposite a
  | comp_of {A B C : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} (a : A ⟶ B)
      (b : B ⟶ C) (ha : ellAdicCoefficientChangeComposite a)
      (hb : ellAdicCoefficientChange ℓ b) : ellAdicCoefficientChangeComposite (a ≫ b)

variable {ℓ}

namespace ellAdicCoefficientChange

variable {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} {a : A ⟶ B}

/-- An elementary `ℓ`-adic coefficient change preserves bounded constructible complexes on a
noetherian scheme. -/
theorem boundedConstructible_extendScalars (ha : ellAdicCoefficientChange ℓ a) {X : Scheme.{u}}
    [IsNoetherian X]
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X)))
    (hK : boundedConstructible (condensedRingObj A.X X) K) :
    boundedConstructible (condensedRingObj B.X X)
      ((L(Mod.extendScalars (coefficientMap (ofCommMonHom a) X))).obj K) := by
  cases ha with
  | padicIntegersToSubfield E =>
    exact boundedConstructible_leftDerivedExtendScalars_obj
      (padicIntegersRingObjToContinuousMapRingObj ℓ E) K hK
  | subfieldMap h =>
    exact boundedConstructible_leftDerivedExtendScalars_obj
      (Profinite.padicSubfieldRingObjMap ℓ h) K hK
  | integersMap h =>
    exact boundedConstructible_leftDerivedExtendScalars_obj
      (finiteCoefficientIntegersPointMap ℓ h) K hK
  | subfieldToPadicAlgCl E =>
    exact boundedConstructible_leftDerivedExtendScalars_obj
      (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) K hK
  | integersModPow E n =>
    exact boundedConstructible_derivedExtendScalars_integersModPowReduction X ℓ E.val n K hK
  | residueField E =>
    exact boundedConstructible_derivedExtendScalars_residueField X ℓ E.val K hK

/-- **(Push) for an elementary `ℓ`-adic coefficient change**: for a quasi-compact
quasi-separated `f : X ⟶ Y`, the comparison `(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an isomorphism for
every bounded below `K`. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app (ha : ellAdicCoefficientChange ℓ a)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X)))
    (n : ℤ) [K.IsGE n] :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom a) f).app K) := by
  cases ha with
  | padicIntegersToSubfield E =>
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq_of_derivedPushHom
      (padicIntegersRingObjToContinuousMapRingObj ℓ E) f _ rfl rfl HEq.rfl K n
      fun K' _ ↦ isIso_derivedPushHom_app_padicIntegers_of_isGE ℓ E f K' n
  | subfieldMap h =>
    have (Z : Scheme.{u}) : PreservesFiniteLimits
        (Mod.extendScalars (coefficientMap (Profinite.padicSubfieldRingObjMap ℓ h) Z)) :=
      preservesFiniteLimits_extendScalars_padicSubfieldRingObjMap ℓ Z h
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq_of_derivedPushHom
      (Profinite.padicSubfieldRingObjMap ℓ h) f _ rfl rfl HEq.rfl K n
      fun _ _ ↦ inferInstance
  | integersMap h =>
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq_of_derivedPushHom
      (finiteCoefficientIntegersPointMap ℓ h) f _ rfl rfl HEq.rfl K n
      fun _ _ ↦ inferInstance
  | subfieldToPadicAlgCl E =>
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq_of_derivedPushHom
      (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) f _ rfl rfl HEq.rfl K n
      fun K' _ ↦ isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE ℓ E f K' n
  | integersModPow E m =>
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E.val m) f _ rfl rfl HEq.rfl K
      (fun _ _ _ K' ↦ K'.IsGE n) ‹_›
      fun K' _ ↦ isIso_derivedUpperStarExtendScalarsPushHom_integersModPow_app ℓ E.val m f K' n
  | residueField E =>
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq
      (Profinite.padicIntegersRingObjToResidueField ℓ E.val) f _ rfl rfl HEq.rfl K
      (fun _ _ _ K' ↦ K'.IsGE n) ‹_›
      fun K' _ ↦ isIso_derivedUpperStarExtendScalarsPushHom_residueField_app ℓ E.val f K' n

end ellAdicCoefficientChange

namespace ellAdicCoefficientChangeComposite

variable {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} {a : A ⟶ B}

/-- A composite of elementary `ℓ`-adic coefficient changes preserves bounded constructible
complexes on a noetherian scheme. -/
theorem boundedConstructible_extendScalars (ha : ellAdicCoefficientChangeComposite ℓ a)
    {X : Scheme.{u}} [IsNoetherian X]
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X)))
    (hK : boundedConstructible (condensedRingObj A.X X) K) :
    boundedConstructible (condensedRingObj B.X X)
      ((L(Mod.extendScalars (coefficientMap (ofCommMonHom a) X))).obj K) := by
  induction ha with
  | of a ha => exact ha.boundedConstructible_extendScalars K hK
  | comp_of a b _ hb ih =>
    exact (boundedConstructible _).prop_of_iso
      ((Mod.derivedExtendScalarsCompIso (coefficientMap (ofCommMonHom a) X)
        (coefficientMap (ofCommMonHom b) X) (coefficientMap (ofCommMonHom (a ≫ b)) X)
        (coefficientMap_comp_eq (ofCommMonHom a) (ofCommMonHom b) _ rfl X)).app K).symm
      (hb.boundedConstructible_extendScalars _ (ih K hK))

/-- **(Push) for a composite of elementary `ℓ`-adic coefficient changes**: for a quasi-compact
quasi-separated morphism `f : X ⟶ Y` with `X` noetherian, the comparison
`(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an isomorphism for every bounded constructible `K`. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app (ha : ellAdicCoefficientChangeComposite ℓ a)
    {X Y : Scheme.{u}} [IsNoetherian X] (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X)))
    (hK : boundedConstructible (condensedRingObj A.X X) K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom a) f).app K) := by
  induction ha with
  | of a ha =>
    obtain ⟨n, hn⟩ := exists_isGE_of_boundedConstructible hK
    exact ha.isIso_derivedUpperStarExtendScalarsPushHom_app f K n
  | comp_of a b ha hb ih =>
    have := ih K hK
    obtain ⟨n, hn⟩ :=
      exists_isGE_of_boundedConstructible (ha.boundedConstructible_extendScalars K hK)
    have := hb.isIso_derivedUpperStarExtendScalarsPushHom_app f
      ((L(Mod.extendScalars (coefficientMap (ofCommMonHom a) X))).obj K) n
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp (ofCommMonHom a)
      (ofCommMonHom b) (ofCommMonHom (a ≫ b)) f rfl K

/-- **(Shriek) for a composite of elementary `ℓ`-adic coefficient changes**: for a
compactification `X ⟶[i] Z ⟶[g] Y` of `f` with `Z` noetherian, the comparison
`(Rf_! K)_{Λ'} ⟶ Rf_!(K_{Λ'})` is an isomorphism for every bounded constructible `K`. -/
theorem isIso_derivedLowerShriekHomOfCompactification_app
    (ha : ellAdicCoefficientChangeComposite ℓ a) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (c : Compactification f) [IsNoetherian c.Z]
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X)))
    (hK : boundedConstructible (condensedRingObj A.X X) K) :
    IsIso ((derivedLowerShriekHomOfCompactification (ofCommMonHom a) c).app K) := by
  have := c.isProper
  have := c.isOpenImmersion
  have h := ha.isIso_derivedUpperStarExtendScalarsPushHom_app c.g _
    (boundedConstructible_openImmersionLowerShriek_obj_of_noetherianSpace A.X c.i hK)
  simp only [derivedLowerShriekHomOfCompactification, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id]
  exact IsIso.comp_isIso' h inferInstance

section Over

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] (f : X ⟶ Y)

omit [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] in
/-- **(Push) for `ℓ`-adic coefficient changes over a field**: for a morphism `f` of separated
schemes of finite type over a field and a composite `Λ ⟶ Λ'` of elementary `ℓ`-adic coefficient
changes, the comparison `(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an isomorphism for every
`K ∈ Dᵇc(X_proét, Λ)`. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app_of_over
    (ha : ellAdicCoefficientChangeComposite ℓ a)
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj A.X X.left)))
    (hK : boundedConstructible (condensedRingObj A.X X.left) K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom a) f.left).app K) :=
  have := isNoetherian_left X
  ha.isIso_derivedUpperStarExtendScalarsPushHom_app f.left K hK

omit [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [IsSeparated Y.hom] in
/-- **(Shriek) for `ℓ`-adic coefficient changes over a field**: for a morphism `f` of separated
schemes of finite type over a field, a compactification `c` of `f` and a composite `Λ ⟶ Λ'` of
elementary `ℓ`-adic coefficient changes, the comparison `(Rf_! K)_{Λ'} ⟶ Rf_!(K_{Λ'})` is an
isomorphism for every `K ∈ Dᵇc(X_proét, Λ)`. -/
theorem isIso_derivedLowerShriekHomOfCompactification_app_of_over
    (ha : ellAdicCoefficientChangeComposite ℓ a) (c : Compactification f.left)
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj A.X X.left)))
    (hK : boundedConstructible (condensedRingObj A.X X.left) K) :
    IsIso ((derivedLowerShriekHomOfCompactification (ofCommMonHom a) c).app K) :=
  have : IsNoetherian c.Z := isNoetherian_left c.overObj
  ha.isIso_derivedLowerShriekHomOfCompactification_app c K hK

end Over

end ellAdicCoefficientChangeComposite

end AlgebraicGeometry.ProEtale.CondensedRing
