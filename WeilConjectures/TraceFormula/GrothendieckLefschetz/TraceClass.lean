/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SectionIntegral
public import WeilConjectures.Compactification.OfComp
public import WeilConjectures.SixFunctors.Etale.Derived.DualBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ExternalDuality
public import WeilConjectures.SixFunctors.Etale.Derived.LocalOperatorUnit
public import WeilConjectures.SixFunctors.Etale.Derived.TensorHom
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekLocality
public import WeilConjectures.SixFunctors.Etale.Derived.VerdierExchange
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.GlobalOperator

/-!
# Borel–Moore sections, local terms and the trace class with finite coefficients

Let `Ω` be a field, `Λ` a finite ring and `a_F : F ⟶ s = Spec Ω` a structure morphism admitting a
compactification. A *Borel–Moore section* of `F` is a morphism `α : Λ_F ⟶ ω_F` to the dualizing
complex `ω_F = Ra_F^! Λ_s` (`AlgebraicGeometry.Etale.BorelMooreSection`). For `F` proper over `s`
and `Ω` separably closed its *integral* is the endomorphism of the unit `Λ` of `D(Λ)`
```
∫_F α : Λ ≅ RΓ(s, Λ_s) ⟶ RΓ(s, Ra_{F*} La_F^* Λ_s) ≅ RΓ(s, Ra_{F*} Λ_F) ≅ RΓ(s, Ra_{F!} Λ_F)
  --α^♭--> RΓ(s, Λ_s) ≅ Λ
```
(`AlgebraicGeometry.Etale.BorelMooreSection.integral`), where `α^♭` is the adjoint of `α` for
`Ra_{F!} ⊣ Ra_F^!`. Along an open immersion `j : B ⟶ F` a Borel–Moore section restricts to
```
j^* α : Λ_B ≅ Lj^* Λ_F ≅ Rj^! Λ_F --Rj^! α--> Rj^! ω_F ≅ ω_B
```
(`AlgebraicGeometry.Etale.BorelMooreSection.restrict`), and for `j` the inclusion of an open and
closed subscheme proper over `s` the *local term* of `α` along `B` is `LT_B(α) = ∫_B j^* α`
(`AlgebraicGeometry.Etale.BorelMooreSection.localTerm`).

## The trace class

Let `X` be a separated `Ω`-scheme of finite type with structure morphism `a`,
`K ∈ Dctf(X, Λ)` with `Λ` of exponent invertible in `Ω`, and `c = (C, c₁, c₂, u)` a cohomological
correspondence on `K`, with support `c = (c₁, c₂) : C ⟶ X ×_s X`, fixed scheme
`ι : Fix(c) ⟶ C`, `d : Fix(c) ⟶ X` and diagonal `Δ : X ⟶ X ×_s X`, so that the square
`ι ≫ c = d ≫ Δ` is cartesian. The *trace class* of `u` is the Borel–Moore section
`Tr_c(u) : Λ_Fix(c) ⟶ ω_Fix(c)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass`), the `Lι^* ⊣ Rι_*` adjoint of
```
Λ_C --ũ--> RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! (K ⊠ 𝔻_X K) --Rc^! e_K--> Rc^! RΔ_* ω_X
  ≅ Rι_* Rd^! ω_X ≅ Rι_* ω_Fix(c),
```
where `ũ` is the mate of `u` under the tensor–hom adjunction, the second map is the external
duality isomorphism (`AlgebraicGeometry.Etale.derivedHomRightDerivedUpperShriekExternalProductIso`),
`e_K : K ⊠ 𝔻_X K ⟶ RΔ_* ω_X` is the adjoint of the evaluation
`LΔ^* (K ⊠ 𝔻_X K) ≅ K ⊗ 𝔻_X K ⟶ ω_X`
(`AlgebraicGeometry.Etale.evaluationKernel`), then dual base change in the fixed square and the
composition isomorphism of the dualizing complexes.

## Main definitions

- `AlgebraicGeometry.Etale.BorelMooreSection`, `BorelMooreSection.integrand`,
  `BorelMooreSection.integral`,
  `BorelMooreSection.restrict`, `BorelMooreSection.localTerm`.
- `AlgebraicGeometry.Etale.evaluationKernel`.
- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClassSource`,
  `CohomologicalCorrespondence.mate`, `CohomologicalCorrespondence.verdierDualityIso`,
  `CohomologicalCorrespondence.traceMap`, `CohomologicalCorrespondence.traceClass`.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

/-! ### Borel–Moore sections -/

variable (Λ) in
/-- The *Borel–Moore sections* of `F` over `s` along the structure morphism `a_F`: the morphisms
`Λ_F ⟶ ω_F` to the dualizing complex. -/
abbrev BorelMooreSection {F S : Scheme.{u}} (aF : F ⟶ S) [HasCompactification aF] : Type (u + 1) :=
  𝟙_ (DerivedCategory (Sheaf F.smallEtaleTopology (ModuleCat.{u + 1} Λ))) ⟶ dualizingComplex Λ aF

namespace BorelMooreSection

section Base

variable {F B S : Scheme.{u}} {aF : F ⟶ S} [HasCompactification aF]

/-- The *integrand* of a Borel–Moore section `α` of `F` proper over a base `S`, the endomorphism
```
Λ_S ⟶ Ra_{F*} La_F^* Λ_S ≅ Ra_{F*} Λ_F ≅ Ra_{F!} Λ_F --α^♭--> Λ_S
```
of the unit of `D(S_ét, Λ)`: the unit of `La_F^* ⊣ Ra_{F*}`, the unit isomorphism of `La_F^*`,
the identification `Ra_{F!} ≅ Ra_{F*}` of the proper `a_F` and the adjoint `α^♭` of `α` for
`Ra_{F!} ⊣ Ra_F^!`. -/
noncomputable def integrand [IsProper aF] (α : BorelMooreSection Λ aF) :
    𝟙_ (DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) ⟶ 𝟙_ _ :=
  Adjunction.sectionIntegral (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) aF)
    (rightDerivedUpperShriekAdjunction Λ aF)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) aF)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) aF) α

/-- The *restriction* of a Borel–Moore section along an open immersion `j : B ⟶ F`:
```
j^* α : Λ_B ≅ Lj^* Λ_F ≅ Dj^* Λ_F ≅ Rj^! Λ_F --Rj^! α--> Rj^! ω_F ≅ ω_B,
```
through the identification `Rj^! ≅ Dj^*` of the exceptional inverse image of an open immersion
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekOpenImmersionIso`) and the composition
isomorphism of the dualizing complexes. -/
noncomputable def restrict (j : B ⟶ F) [IsOpenImmersion j] [HasCompactification j]
    [QuasiCompact j] [HasCompactification (j ≫ aF)] [QuasiCompact (j ≫ aF)]
    (α : BorelMooreSection Λ aF) : BorelMooreSection Λ (j ≫ aF) :=
  Adjunction.sectionRestrict
    (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) j ≪≫
      (rightDerivedUpperShriekOpenImmersionIso Λ j).symm)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) j)
    (rightDerivedUpperShriekDualizingComplexIso Λ j aF (rightDerivedLowerShriekCompIso Λ j aF)) α

end Base

variable {F B : Scheme.{u}} {aF : F ⟶ Spec (.of Ω)} [HasCompactification aF]

/-- The *integral* `∫_F α`, an endomorphism of the unit of `D(Λ)`, of a Borel–Moore section of a
scheme `F` proper over `s = Spec Ω`, `Ω` separably closed:
```
Λ ≅ RΓ(s, Λ_s) ⟶ RΓ(s, Ra_{F*} La_F^* Λ_s) ≅ RΓ(s, Ra_{F*} Λ_F) ≅ RΓ(s, Ra_{F!} Λ_F)
  --α^♭--> RΓ(s, Λ_s) ≅ Λ,
```
the global sections of the integrand of `α` (`AlgebraicGeometry.Etale.BorelMooreSection.integrand`)
read through `RΓ(s, Λ_s) ≅ Λ`. -/
noncomputable def integral [IsSepClosed Ω] [IsProper aF] (α : BorelMooreSection Λ aF) :
    𝟙_ (DerivedCategory (ModuleCat.{u + 1} Λ)) ⟶ 𝟙_ (DerivedCategory (ModuleCat.{u + 1} Λ)) :=
  (rightDerivedGlobalSectionsUnitIsoOfIsSepClosed Λ Ω).inv ≫
    (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map α.integrand ≫
    (rightDerivedGlobalSectionsUnitIsoOfIsSepClosed Λ Ω).hom

/-- The *local term* `LT_B(α) = ∫_B j^* α` of a Borel–Moore section along an open and closed
subscheme `j : B ⟶ F` proper over `s = Spec Ω`. -/
noncomputable def localTerm [IsSepClosed Ω] (j : B ⟶ F) [IsOpenImmersion j]
    [IsClosedImmersion j] [IsProper (j ≫ aF)] (α : BorelMooreSection Λ aF) :
    𝟙_ (DerivedCategory (ModuleCat.{u + 1} Λ)) ⟶ 𝟙_ (DerivedCategory (ModuleCat.{u + 1} Λ)) :=
  (α.restrict j).integral

end BorelMooreSection

/-! ### The evaluation kernel -/

section Evaluation

variable {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω))

/-- The identification `LΔ^* (M ⊠ N) ≅ M ⊗ N` of the restriction of an external product to the
diagonal: the comparison of `LΔ^*` with the derived tensor product and
`LΔ^* Lp_i^* ≅ L(Δ ≫ p_i)^* = L(𝟙)^* ≅ 𝟭`. -/
noncomputable def diagonalUpperStarExternalProductIso
    (M N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).obj
        (externalProduct (ModuleCat.{u + 1} Λ) a a M N) ≅ M ⊗ N :=
  leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) (pullback.diagonal a) _ _ ≪≫
    ((derivedTensor (ModuleCat.{u + 1} Λ) X).mapIso
      (((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal a)
        (pullback.fst a a) (𝟙 X) (by simp)).app M).symm ≪≫
        (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).app M)).app _ ≪≫
    ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj M).mapIso
      (((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal a)
        (pullback.snd a a) (𝟙 X) (by simp)).app N).symm ≪≫
        (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).app N)

variable [HasCompactification a]

/-- The *evaluation kernel* `e_K : K ⊠ 𝔻_X K ⟶ RΔ_* ω_X`: the `LΔ^* ⊣ RΔ_*` adjoint of the
evaluation `LΔ^* (K ⊠ 𝔻_X K) ≅ K ⊗ 𝔻_X K ⟶ ω_X`. -/
noncomputable def evaluationKernel
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K)) ⟶
      (R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) :=
  (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (pullback.diagonal a)).homEquiv _ _
    ((diagonalUpperStarExternalProductIso a K _).hom ≫ verdierDualEvaluation Λ a K)

end Evaluation

/-! ### The trace class -/

/-- The exceptional inverse images along equal morphisms are isomorphic. -/
noncomputable def rightDerivedUpperShriekIsoOfEq {X Y : Scheme.{u}} {f f' : X ⟶ Y}
    [HasCompactification f] [HasCompactification f'] (e : f = f') :
    R(f)^![Λ] ≅ R(f')^![Λ] := by
  subst e
  exact Iso.refl _

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

/-- The *support* `c = (c₁, c₂) : C ⟶ X ×_s X` of a cohomological correspondence. -/
noncomputable abbrev support : c.C ⟶ pullback a a :=
  pullback.lift c.c₁ c.c₂ c.w

/-- The structure morphism `Fix(c) ⟶ X ⟶ s` of the fixed scheme. -/
noncomputable abbrev fixedSchemeHom : c.fixedScheme ⟶ Spec (.of Ω) :=
  fixedSchemeProj a c.c₁ c.c₂ c.w ≫ a

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] in
/-- The structure morphism of the fixed scheme through `C`. -/
lemma fixedSchemeHom_eq : c.fixedSchemeHom = fixedSchemeι a c.c₁ c.c₂ c.w ≫ c.c₁ ≫ a := by
  rw [fixedSchemeι_comp_fst_assoc]

/-- The structure morphism `C ⟶ X ⟶ s` of the scheme of a correspondence admits a
compactification, by Nagata's theorem. -/
instance hasCompactification_c₁_comp : HasCompactification (c.c₁ ≫ a) := by
  have := c.isSeparated
  have := c.locallyOfFiniteType
  have := c.quasiCompact
  infer_instance

instance : HasCompactification c.support := by
  have := c.isSeparated
  have := c.locallyOfFiniteType
  have := c.quasiCompact
  exact HasCompactification.of_comp_eq c.support (c.c₁ ≫ a) (pullback.fst a a ≫ a)
    (by rw [pullback.lift_fst_assoc])

instance : HasCompactification (c.support ≫ pullback.fst a a) :=
  HasCompactification.of_eq (pullback.lift_fst _ _ _).symm

instance : QuasiCompact (c.support ≫ pullback.fst a a) := by
  rw [pullback.lift_fst]
  exact HasCompactification.quasiCompact_of_locallyOfFiniteType c.c₁ a

instance : HasCompactification (fixedSchemeProj a c.c₁ c.c₂ c.w) :=
  HasCompactification.of_isPullback (isPullback_fixedScheme a c.c₁ c.c₂ c.w)

instance : QuasiCompact (fixedSchemeProj a c.c₁ c.c₂ c.w) :=
  HasCompactification.quasiCompact_of_locallyOfFiniteType _ a

instance : IsSeparated c.fixedSchemeHom := by
  have := c.isSeparated
  rw [fixedSchemeHom_eq]
  infer_instance

instance : LocallyOfFiniteType c.fixedSchemeHom := by
  have := c.locallyOfFiniteType
  rw [fixedSchemeHom_eq]
  infer_instance

instance : QuasiCompact c.fixedSchemeHom := by
  have := c.quasiCompact
  rw [fixedSchemeHom_eq]
  infer_instance

/-- The *trace-class source* `𝓗_c(K) = RHom(Lc₂^* K, Rc₁^! K)` of a cohomological
correspondence. -/
noncomputable def traceClassSource :
    DerivedCategory (Sheaf c.C.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  (RHom(c.C)[ModuleCat.{u + 1} Λ].obj (op ((L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K))).obj
    ((R(c.c₁)^![Λ]).obj K)

/-- The *mate* `ũ : Λ_C ⟶ 𝓗_c(K)` of the coefficient map `u : Lc₂^* K ⟶ Rc₁^! K`, its transpose
under the tensor–hom adjunction. -/
noncomputable def mate : 𝟙_ _ ⟶ c.traceClassSource :=
  MonoidalClosed.curry' c.coeff

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- The **external duality isomorphism** of the trace-class source,
`𝓗_c(K) = RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! (K ⊠ 𝔻_X K)`, for `K ∈ Dctf(X, Λ)`: the identifications
`c₂ = c ≫ p₂`, `c₁ = c ≫ p₁` followed by
`AlgebraicGeometry.Etale.derivedHomRightDerivedUpperShriekExternalProductIso`. -/
noncomputable def verdierDualityIso (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.traceClassSource ≅
      (R(c.support)^![Λ]).obj
        (externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :=
  ((RHom(c.C)[ModuleCat.{u + 1} Λ]).mapIso
      (eqToIso (by rw [pullback.lift_snd]) :
        (L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ≅
          (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K).op).app _ ≪≫
    ((RHom(c.C)[ModuleCat.{u + 1} Λ]).obj _).mapIso
      ((rightDerivedUpperShriekIsoOfEq (pullback.lift_fst c.c₁ c.c₂ c.w).symm).app K) ≪≫
    derivedHomRightDerivedUpperShriekExternalProductIso Λ a c.support hK

/-- The *trace morphism from external duality* `𝔱 : 𝓗_c(K) ⟶ Rι_* ω_Fix(c)`:
```
𝓗_c(K) ≅ Rc^! (K ⊠ 𝔻_X K) --Rc^! e_K--> Rc^! RΔ_* ω_X ≅ Rι_* Rd^! ω_X ≅ Rι_* ω_Fix(c),
```
the external duality isomorphism, the evaluation kernel, dual base change in the cartesian fixed
square and the composition isomorphism of the dualizing complexes. -/
noncomputable def traceMap (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.traceClassSource ⟶
      (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ c.fixedSchemeHom) :=
  (c.verdierDualityIso hK).hom ≫
    (R(c.support)^![Λ]).map (evaluationKernel a K) ≫
    ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ
      (isPullback_fixedScheme a c.c₁ c.c₂ c.w)).app (dualizingComplex Λ a)).hom ≫
    (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).map
      (rightDerivedUpperShriekDualizingComplexIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a
        (rightDerivedLowerShriekCompIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a)).hom

/-- The *trace class* `Tr_c(u) : Λ_Fix(c) ⟶ ω_Fix(c)` of a cohomological correspondence on
`K ∈ Dctf(X, Λ)`: the `Lι^* ⊣ Rι_*` adjoint of the composite
`Λ_C --ũ--> 𝓗_c(K) --𝔱--> Rι_* ω_Fix(c)`
of the mate of `u` and the trace morphism, read through `Λ_Fix(c) ≅ Lι^* Λ_C`. -/
noncomputable def traceClass (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    BorelMooreSection Λ c.fixedSchemeHom :=
  (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (fixedSchemeι a c.c₁ c.c₂ c.w)).inv ≫
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (fixedSchemeι a c.c₁ c.c₂ c.w)).homEquiv _ _).symm (c.mate ≫ c.traceMap hK)

end CohomologicalCorrespondence

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

/-- The fixed scheme of a correspondence with proper pullback leg on a proper scheme is proper. -/
instance isProper_fixedSchemeHom [IsProper c.c₂] : IsProper c.fixedSchemeHom := by
  rw [fixedSchemeHom, ← fixedSchemeι_comp_snd_assoc]
  infer_instance

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
