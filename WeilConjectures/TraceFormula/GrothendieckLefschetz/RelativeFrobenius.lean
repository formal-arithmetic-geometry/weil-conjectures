/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.OverPullbackFiniteType
public import WeilConjectures.AlgebraicGeometry.RelativeFrobenius
public import WeilConjectures.Compactification.NagataCompactification
public import WeilConjectures.Compactification.QuasiCompact
public import WeilConjectures.SixFunctors.Etale.Derived.CorrespondenceRestriction
public import WeilConjectures.SixFunctors.Etale.Derived.Exchange
public import WeilConjectures.SixFunctors.Etale.Derived.VerdierBidualityField
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.DegreeOne

/-!
# Comparison via relative Frobenius with finite coefficients

Let `f : X ⟶ Y` be a morphism of separated schemes of finite type over a field `Ω`, and let
`Φ_X`, `Φ_Y` be finite universal homeomorphisms with `Φ_X ≫ f = f ≫ Φ_Y`, for instance the model
Frobenii of a morphism of models over a finite field. For `m : ℕ` put
`X'_m = Y ×_{Φ_Y^m, Y, f} X`, with projections `f'_m : X'_m ⟶ Y`, `p_m : X'_m ⟶ X`, and let
`r_m = (f, Φ_X^m) : X ⟶ X'_m` be the relative Frobenius, a finite universal homeomorphism with
`p_m r_m = Φ_X^m` and `f'_m r_m = f`. With finite coefficients `Λ`:

1. The *Frobenius comparison*
   (`AlgebraicGeometry.Etale.lowerShriekFrobeniusComparisonIterate`)
   ```
   θ_{f,m} : L(Φ_Y^m)^* Rf_! ≅ Rf'_{m!} Lp_m^* ≅ Rf'_{m!} Rr_{m*} Lr_m^* Lp_m^* ≅ Rf_! L(Φ_X^m)^*
   ```
   built from compact-support base change and the unit of `Lr_m^* ⊣ Rr_{m*}`, is compatible
   with iteration in `m`
   (`AlgebraicGeometry.Etale.lowerShriekFrobeniusComparisonIterate_add`).
2. The *pushforward* `ψ' = Rf_! ψ ∘ θ_{f,1}` of a correspondence `ψ : LΦ_X^* K ⟶ K`
   (`AlgebraicGeometry.Etale.lowerShriekFrobeniusCorrespondence`) has iterates
   `ψ'_m = Rf_! ψ_m ∘ θ_{f,m}`
   (`AlgebraicGeometry.Etale.weilDatumIterate_lowerShriekFrobeniusCorrespondence`).
3. The composition isomorphism `RΓ_c(Y, Rf_! K) ≅ RΓ_c(X, K)`
   (`AlgebraicGeometry.Etale.compactlySupportedGlobalSectionsCompIso`) intertwines the operators
   `T_{c_m}(ψ'_m)` and `T_{c_m}(ψ_m)`
   (`AlgebraicGeometry.Etale.frobeniusCompactOperator_lowerShriekFrobeniusCorrespondence`).
4. At a rational point `y` fixed by `Φ_Y^m` with fibre `Z = X ×_Y y`, compact-support base change
   `(Rf_! K)_ȳ ≅ RΓ_c(Z, K|_Z)` carries the stalk map of `ψ'_m` to the operator of the restriction
   of `ψ_m` to the fibre
   (`AlgebraicGeometry.Etale.frobeniusStalkMap_lowerShriekFrobeniusCorrespondence`).

The geometric statements 1–4 are stated here; their degree-one specializations
(`AlgebraicGeometry.Etale.correspondenceOperator_lowerShriekFrobeniusCorrespondence`,
`AlgebraicGeometry.Etale.frobeniusStalkMap_lowerShriekFrobeniusCorrespondence_one`) are derived.

## Implementation details

The iterates `ψ'_m` are computed by induction from the iteration compatibility of `θ_{f,m}`,
comparing `θ_{f,1}` with the comparison for `Φ_X`, `Φ_Y` along `Φ^1 = Φ`. Terms
`lowerShriekFrobeniusComparison ...` that differ only in proof or instance arguments are
definitionally equal, but checking this below `Iso.hom` unfolds the whole comparison. The
transport lemmas therefore take the comparisons as variables `θ'`, `θ''` with defining equations:
they are instantiated syntactically from the goal and the equations close by `rfl` at the level
of isomorphisms, where the check is cheap.

-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme ProEtale.CondensedRing

open ProEtale (iterateHom iterateHom_one)

/-! ### Iterates of finite universal homeomorphisms -/

section Iterate

variable {X : Scheme.{u}} (g : X ⟶ X)

/-- The iterates of a finite endomorphism are finite. -/
instance isFinite_iterateHom [IsFinite g] (m : ℕ) : IsFinite (iterateHom g m) :=
  MorphismProperty.endAsHom_pow_mem @IsFinite ‹_› m

/-- The iterates of a universal homeomorphism are universal homeomorphisms. -/
instance isUniversalHomeomorphism_iterateHom [IsUniversalHomeomorphism g] (m : ℕ) :
    IsUniversalHomeomorphism (iterateHom g m) :=
  MorphismProperty.endAsHom_pow_mem @IsUniversalHomeomorphism ‹_› m

end Iterate

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-! ### The Frobenius comparison for a cartesian square -/

section Comparison

variable {X Y X' : Scheme.{u}} {ΦX : X ⟶ X} {ΦY : Y ⟶ Y} {f : X ⟶ Y} {p : X' ⟶ X}
  {f' : X' ⟶ Y}

/-- The unit of `Lr^* ⊣ Rr_*` is invertible for a universal homeomorphism `r`
(topological invariance of the étale site). -/
instance isIso_derivedUpperStarLowerStarAdjunction_unit {X X' : Scheme.{u}} (r : X ⟶ X')
    [IsUniversalHomeomorphism r] :
    IsIso (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) r).unit :=
  have := isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isUniversalHomeomorphism Λ r
  NatIso.isIso_of_isIso_app _

/-- **The Frobenius comparison** `θ : Rf_! ⋙ LΦ_Y^* ≅ LΦ_X^* ⋙ Rf_!` for a cartesian square
`sq : p ≫ f = f' ≫ Φ_Y` and a proper universal homeomorphism `r : X ⟶ X'` with `r ≫ p = Φ_X`
and `r ≫ f' = f` (the relative Frobenius), with finite coefficients: the composite
```
LΦ_Y^* Rf_! ≅ Rf'_! Lp^* ≅ Rf'_! Rr_* Lr^* Lp^* ≅ Rf'_! Rr_! Lr^* Lp^* ≅ R(r ≫ f')_! L(r ≫ p)^*
  = Rf_! LΦ_X^*
```
of compact-support base change for `sq`, the unit of `Lr^* ⊣ Rr_*` (invertible by topological
invariance), the identification `Rr_! ≅ Rr_*` of the proper morphism `r` and the composition
isomorphisms. -/
noncomputable def lowerShriekFrobeniusComparison [HasCompactification f] [QuasiCompact f]
    [HasCompactification f'] [QuasiCompact f'] (sq : IsPullback p f' f ΦY) (r : X ⟶ X')
    [IsProper r] [IsUniversalHomeomorphism r] (hrp : r ≫ p = ΦX) (hrf : r ≫ f' = f) :
    R(f)_![ModuleCat.{u + 1} Λ] ⋙ L((ΦY)^*[ModuleCat.{u + 1} Λ]) ≅
      L((ΦX)^*[ModuleCat.{u + 1} Λ]) ⋙ R(f)_![ModuleCat.{u + 1} Λ] :=
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  have : HasCompactification (r ≫ f') := .of_eq hrf.symm
  have : QuasiCompact (r ≫ f') := by
    rw [hrf]
    infer_instance
  asIso (rightDerivedLowerShriekBaseChangeMap Λ sq) ≪≫
    Functor.isoWhiskerLeft _ ((Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (asIso (derivedUpperStarLowerStarAdjunction _ r).unit) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (Functor.isoWhiskerRight (rightDerivedLowerShriekIsoRightDerivedLowerStar _ r).symm _ ≪≫
          (rightDerivedLowerShriekCompIso Λ r f').symm ≪≫ rightDerivedLowerShriekCongrIso Λ hrf)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (leftDerivedUpperStarComp _ r p ΦX hrp.symm).symm _

end Comparison

/-! ### Degree one -/

section DegreeOne

variable {X s : Scheme.{u}} {a : X ⟶ s} [QuasiCompact a] [HasCompactification a]

omit [Finite Λ] [QuasiCompact a] [HasCompactification a] in
/-- The right unit law of the composition isomorphisms of derived pullbacks, for any morphism
`g₁₂` representing the composite `g ≫ 𝟙 = g`. -/
lemma leftDerivedUpperStarComp_id_right_hom_app_of_eq {g g₁₂ : X ⟶ X} (e : g₁₂ = g)
    (hg : g₁₂ = g ≫ 𝟙 X)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp _ g (𝟙 X) g₁₂ hg).hom.app K ≫
        L((g)^*[ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app K) =
      eqToHom (congrArg (fun g ↦ L((g)^*[ModuleCat.{u + 1} Λ]).obj K) e) := by
  subst e
  rw [leftDerivedUpperStarComp_id_right_hom_app, eqToHom_refl]

omit [Finite Λ] [QuasiCompact a] [HasCompactification a] in
/-- The first iterate of a correspondence `φ : Lg^* K ⟶ K` is `φ`, up to the identification
`g^1 = g`. -/
lemma weilDatumIterate_one {g : X ⟶ X}
    {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : L((g)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    weilDatumIterate φ 1 = eqToHom (by rw [iterateHom_one]) ≫ φ := by
  rw [weilDatumIterate_succ, weilDatumIterate_zero, ← Category.assoc]
  congr 1
  exact leftDerivedUpperStarComp_id_right_hom_app_of_eq Λ (iterateHom_one g) _ K

/-- The operator of a correspondence only depends on the endomorphism, up to the
identification of the pullbacks along equal endomorphisms. -/
lemma correspondenceOperator_eqToHom_comp {h h' : X ⟶ X} [IsProper h] [IsProper h']
    (e : h = h') (ha : h ≫ a = a) (ha' : h' ≫ a = a)
    {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((h')^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    correspondenceOperator Λ h ha (eqToHom (by rw [e]) ≫ ψ) =
      correspondenceOperator Λ h' ha' ψ := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- The operator `T_{c_1}(ψ_1)` of the first iterate is the operator `T(ψ)`. -/
lemma frobeniusCompactOperator_one (Φ : X ⟶ X) [IsProper Φ] (hΦ : Φ ≫ a = a)
    {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((Φ)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    frobeniusCompactOperator Λ Φ hΦ ψ 1 = correspondenceOperator Λ Φ hΦ ψ := by
  rw [frobeniusCompactOperator, weilDatumIterate_one]
  exact correspondenceOperator_eqToHom_comp Λ (iterateHom_one Φ) _ _ ψ

omit [Finite Λ] [QuasiCompact a] [HasCompactification a] in
/-- The stalk map of a correspondence only depends on the endomorphism, up to the
identification of the pullbacks along equal endomorphisms. -/
lemma frobeniusStalkMap_eqToHom_comp {h h' : X ⟶ X} (e : h = h') {x : s ⟶ X}
    (hx : x ≫ h = x) (hx' : x ≫ h' = x)
    {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((h')^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    frobeniusStalkMap hx (eqToHom (by rw [e]) ≫ ψ) = frobeniusStalkMap hx' ψ := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

omit [Finite Λ] [QuasiCompact a] [HasCompactification a] in
/-- The stalk map `ψ_{1,x̄}` of the first iterate is the stalk map `ψ_x̄`. -/
lemma frobeniusStalkMap_weilDatumIterate_one {Φ : X ⟶ X} {x : s ⟶ X}
    (hx : x ≫ iterateHom Φ 1 = x) (hx' : x ≫ Φ = x)
    {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((Φ)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    frobeniusStalkMap hx (weilDatumIterate ψ 1) = frobeniusStalkMap hx' ψ := by
  rw [weilDatumIterate_one]
  exact frobeniusStalkMap_eqToHom_comp Λ (iterateHom_one Φ) hx hx' ψ

end DegreeOne

/-! ### Models: the comparison in degree `m` -/

section Model

variable {Ω : Type u} [Field Ω] {X Y : Over (Spec (.of Ω))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (ΦX : X ⟶ X) (ΦY : Y ⟶ Y) [IsFinite ΦX.left] [IsUniversalHomeomorphism ΦX.left]
  [IsFinite ΦY.left] [IsUniversalHomeomorphism ΦY.left] {f : X ⟶ Y} (hf : ΦX ≫ f = f ≫ ΦY)

attribute [local instance] HasCompactification.of_over

omit [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] [IsFinite ΦX.left]
  [IsUniversalHomeomorphism ΦX.left] [IsFinite ΦY.left] [IsUniversalHomeomorphism ΦY.left] in
/-- The underlying morphisms of schemes of `Φ_X ≫ f = f ≫ Φ_Y` commute with the iterates:
`Φ_X^m ≫ f = f ≫ Φ_Y^m`. -/
lemma iterateHom_left_comp_left (hf : ΦX ≫ f = f ≫ ΦY) (m : ℕ) :
    iterateHom ΦX.left m ≫ f.left = f.left ≫ iterateHom ΦY.left m :=
  (CommSq.iterateHom ⟨by rw [← Over.comp_left, hf, Over.comp_left]⟩ m).w

omit [IsFinite ΦX.left] [IsUniversalHomeomorphism ΦX.left] [IsFinite ΦY.left]
  [IsUniversalHomeomorphism ΦY.left] in
/-- The projection `f'_m : X'_m = Y ×_{Φ_Y^m, Y, f} X ⟶ Y`, a base change of `f`, admits a
compactification. -/
instance hasCompactification_pullbackFst_iterateHom (g : X ⟶ Y) (m : ℕ) :
    HasCompactification (pullback.fst (iterateHom ΦY.left m) g.left) :=
  .of_isPullback (IsPullback.of_hasPullback _ _).flip

omit [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] in
/-- **The relative Frobenius in degree `m`**: `r_m = (f, Φ_X^m) : X ⟶ X'_m` into
`X'_m = Y ×_{Φ_Y^m, Y, f} X` is a finite universal homeomorphism with `p_m r_m = Φ_X^m` and
`f'_m r_m = f`. -/
theorem relativeFrobenius_iterateHom (m : ℕ) :
    IsFinite (relativeFrobenius f.left (iterateHom ΦX.left m) (iterateHom ΦY.left m)
        (iterateHom_left_comp_left ΦX ΦY hf m)) ∧
      IsUniversalHomeomorphism (relativeFrobenius f.left (iterateHom ΦX.left m)
        (iterateHom ΦY.left m) (iterateHom_left_comp_left ΦX ΦY hf m)) ∧
      relativeFrobenius f.left (iterateHom ΦX.left m) (iterateHom ΦY.left m)
          (iterateHom_left_comp_left ΦX ΦY hf m) ≫ pullback.snd (iterateHom ΦY.left m) f.left =
        iterateHom ΦX.left m ∧
      relativeFrobenius f.left (iterateHom ΦX.left m) (iterateHom ΦY.left m)
          (iterateHom_left_comp_left ΦX ΦY hf m) ≫ pullback.fst (iterateHom ΦY.left m) f.left =
        f.left :=
  ⟨inferInstance, inferInstance, relativeFrobenius_snd .., relativeFrobenius_fst ..⟩

/-- **The Frobenius comparison in degree `m`**: the natural isomorphism
```
θ_{f,m} : L(Φ_Y^m)^* Rf_! ≅ Rf'_{m!} Lp_m^* ≅ Rf'_{m!} Rr_{m*} Lr_m^* Lp_m^* ≅ Rf_! L(Φ_X^m)^*
```
for `X'_m = Y ×_{Φ_Y^m, Y, f} X` and the relative Frobenius `r_m = (f, Φ_X^m)`
(`AlgebraicGeometry.Etale.lowerShriekFrobeniusComparison`). -/
noncomputable def lowerShriekFrobeniusComparisonIterate (m : ℕ) :
    R(f.left)_![ModuleCat.{u + 1} Λ] ⋙ L((iterateHom ΦY.left m)^*[ModuleCat.{u + 1} Λ]) ≅
      L((iterateHom ΦX.left m)^*[ModuleCat.{u + 1} Λ]) ⋙ R(f.left)_![ModuleCat.{u + 1} Λ] :=
  lowerShriekFrobeniusComparison Λ (IsPullback.of_hasPullback (iterateHom ΦY.left m) f.left).flip
    (relativeFrobenius f.left (iterateHom ΦX.left m) (iterateHom ΦY.left m)
      (iterateHom_left_comp_left ΦX ΦY hf m))
    (relativeFrobenius_snd ..) (relativeFrobenius_fst ..)

/-- **Compatibility of the Frobenius comparisons with iteration**: after the composition
isomorphisms `L(Φ^{m+n})^* ≅ L(Φ^m)^* ⋙ L(Φ^n)^*` on `Y` and on `X`,
`θ_{f,m+n} = θ_{f,n}(L(Φ_X^m)^* -) ∘ L(Φ_Y^n)^* θ_{f,m}`. -/
theorem lowerShriekFrobeniusComparisonIterate_add (m n : ℕ)
    (K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf (m + n)).hom.app K =
      (leftDerivedUpperStarComp _ (iterateHom ΦY.left n) (iterateHom ΦY.left m)
          (iterateHom ΦY.left (m + n)) (ProEtale.iterateHom_add ΦY.left m n)).hom.app
          ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K) ≫
        L((iterateHom ΦY.left n)^*[ModuleCat.{u + 1} Λ]).map
          ((lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf m).hom.app K) ≫
        (lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf n).hom.app
          (L((iterateHom ΦX.left m)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
        (R(f.left)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarComp _ (iterateHom ΦX.left n) (iterateHom ΦX.left m)
            (iterateHom ΦX.left (m + n)) (ProEtale.iterateHom_add ΦX.left m n)).inv.app K) := by
  sorry

/-- The *pushforward* `ψ' = Rf_! ψ ∘ θ_f : LΦ_Y^* Rf_! K ⟶ Rf_! K` of a correspondence
`ψ : LΦ_X^* K ⟶ K` along `f`, for the Frobenius comparison `θ_f` of the relative Frobenius
`r = (f, Φ_X) : X ⟶ Y ×_{Φ_Y, Y, f} X`. The correspondence `ψ` need not be invertible. -/
noncomputable def lowerShriekFrobeniusCorrespondence
    {K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    L((ΦY.left)^*[ModuleCat.{u + 1} Λ]).obj ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K) ⟶
      (R(f.left)_![ModuleCat.{u + 1} Λ]).obj K :=
  have : HasCompactification (pullback.fst ΦY.left f.left) :=
    .of_isPullback (IsPullback.of_hasPullback _ _).flip
  have hfl : ΦX.left ≫ f.left = f.left ≫ ΦY.left := by
    rw [← Over.comp_left, hf, Over.comp_left]
  (lowerShriekFrobeniusComparison Λ (IsPullback.of_hasPullback ΦY.left f.left).flip
      (relativeFrobenius f.left ΦX.left ΦY.left hfl) (relativeFrobenius_snd ..)
      (relativeFrobenius_fst ..)).hom.app K ≫
    (R(f.left)_![ModuleCat.{u + 1} Λ]).map ψ

omit [IsFinite ΦX.left] [IsUniversalHomeomorphism ΦX.left] [IsFinite ΦY.left]
  [IsUniversalHomeomorphism ΦY.left] [LocallyOfFiniteType Y.hom] in
/-- The Frobenius comparison `θ'` for endomorphisms `g_X = Φ_X`, `g_Y = Φ_Y`, followed by the
identification `Lg_X^* K = LΦ_X^* K`, is the identification `Lg_Y^* Rf_! K = LΦ_Y^* Rf_! K`
followed by the Frobenius comparison `θ''` for `Φ_X`, `Φ_Y`. -/
theorem lowerShriekFrobeniusComparison_hom_app_map_eqToHom_comp {gX : X.left ⟶ X.left}
    {gY : Y.left ⟶ Y.left} [iX : IsFinite gX] [jX : IsUniversalHomeomorphism gX]
    [iY : IsFinite gY] [jY : IsUniversalHomeomorphism gY] [iX' : IsFinite ΦX.left]
    [jX' : IsUniversalHomeomorphism ΦX.left] [iY' : IsFinite ΦY.left]
    [jY' : IsUniversalHomeomorphism ΦY.left] [c : HasCompactification (pullback.fst gY f.left)]
    [c' : HasCompactification (pullback.fst ΦY.left f.left)] (eX : ΦX.left = gX)
    (eY : ΦY.left = gY) (h : gX ≫ f.left = f.left ≫ gY)
    (hfl : ΦX.left ≫ f.left = f.left ≫ ΦY.left)
    (θ' : R(f.left)_![ModuleCat.{u + 1} Λ] ⋙ L((gY)^*[ModuleCat.{u + 1} Λ]) ≅
      L((gX)^*[ModuleCat.{u + 1} Λ]) ⋙ R(f.left)_![ModuleCat.{u + 1} Λ])
    (θ'' : R(f.left)_![ModuleCat.{u + 1} Λ] ⋙ L((ΦY.left)^*[ModuleCat.{u + 1} Λ]) ≅
      L((ΦX.left)^*[ModuleCat.{u + 1} Λ]) ⋙ R(f.left)_![ModuleCat.{u + 1} Λ])
    (hθ' : θ' = lowerShriekFrobeniusComparison Λ (IsPullback.of_hasPullback gY f.left).flip
      (relativeFrobenius f.left gX gY h) (relativeFrobenius_snd ..) (relativeFrobenius_fst ..))
    (hθ'' : θ'' = lowerShriekFrobeniusComparison Λ (IsPullback.of_hasPullback ΦY.left f.left).flip
      (relativeFrobenius f.left ΦX.left ΦY.left hfl) (relativeFrobenius_snd ..)
      (relativeFrobenius_fst ..))
    (K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {Z : _root_.DerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (g : (R(f.left)_![ModuleCat.{u + 1} Λ]).obj (L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K) ⟶ Z) :
    θ'.hom.app K ≫ (R(f.left)_![ModuleCat.{u + 1} Λ]).map (eqToHom (by rw [eX])) ≫ g =
      eqToHom (by rw [eY]) ≫ θ''.hom.app K ≫ g := by
  subst hθ' hθ'' eX eY
  obtain rfl : h = hfl := rfl
  obtain rfl : iX = iX' := rfl
  obtain rfl : jX = jX' := rfl
  obtain rfl : iY = iY' := rfl
  obtain rfl : jY = jY' := rfl
  obtain rfl : c = c' := rfl
  rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  exact congrArg (_ ≫ ·) (Category.id_comp g)

omit [IsFinite ΦX.left] [IsUniversalHomeomorphism ΦX.left] [IsFinite ΦY.left]
  [IsUniversalHomeomorphism ΦY.left] [LocallyOfFiniteType Y.hom] in
/-- For endomorphisms `g_X = Φ_X`, `g_Y = Φ_Y`, the composite
```
L(Φ_Y^{m+1})^* Rf_! ≅ Lg_Y^* L(Φ_Y^m)^* Rf_! --θ_{f,m}--> Lg_Y^* Rf_! L(Φ_X^m)^*
  --θ'--> Rf_! Lg_X^* L(Φ_X^m)^* ≅ Rf_! L(Φ_X^{m+1})^*
```
built from the Frobenius comparison `θ'` for `g_X`, `g_Y` agrees with the one built from the
Frobenius comparison `θ''` for `Φ_X`, `Φ_Y`. -/
theorem leftDerivedUpperStarComp_hom_app_map_lowerShriekFrobeniusComparison_hom_app_comp
    {gX : X.left ⟶ X.left} {gY : Y.left ⟶ Y.left} [iX : IsFinite gX]
    [jX : IsUniversalHomeomorphism gX] [iY : IsFinite gY] [jY : IsUniversalHomeomorphism gY]
    [iX' : IsFinite ΦX.left] [jX' : IsUniversalHomeomorphism ΦX.left] [iY' : IsFinite ΦY.left]
    [jY' : IsUniversalHomeomorphism ΦY.left] [c : HasCompactification (pullback.fst gY f.left)]
    [c' : HasCompactification (pullback.fst ΦY.left f.left)] (eX : ΦX.left = gX)
    (eY : ΦY.left = gY) (h : gX ≫ f.left = f.left ≫ gY)
    (hfl : ΦX.left ≫ f.left = f.left ≫ ΦY.left)
    (θ' : R(f.left)_![ModuleCat.{u + 1} Λ] ⋙ L((gY)^*[ModuleCat.{u + 1} Λ]) ≅
      L((gX)^*[ModuleCat.{u + 1} Λ]) ⋙ R(f.left)_![ModuleCat.{u + 1} Λ])
    (θ'' : R(f.left)_![ModuleCat.{u + 1} Λ] ⋙ L((ΦY.left)^*[ModuleCat.{u + 1} Λ]) ≅
      L((ΦX.left)^*[ModuleCat.{u + 1} Λ]) ⋙ R(f.left)_![ModuleCat.{u + 1} Λ])
    (hθ' : θ' = lowerShriekFrobeniusComparison Λ (IsPullback.of_hasPullback gY f.left).flip
      (relativeFrobenius f.left gX gY h) (relativeFrobenius_snd ..) (relativeFrobenius_fst ..))
    (hθ'' : θ'' = lowerShriekFrobeniusComparison Λ (IsPullback.of_hasPullback ΦY.left f.left).flip
      (relativeFrobenius f.left ΦX.left ΦY.left hfl) (relativeFrobenius_snd ..)
      (relativeFrobenius_fst ..)) (m : ℕ)
    (hX : iterateHom ΦX.left (m + 1) = gX ≫ iterateHom ΦX.left m)
    (hY : iterateHom ΦY.left (m + 1) = gY ≫ iterateHom ΦY.left m)
    (K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {Z : _root_.DerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (g : (R(f.left)_![ModuleCat.{u + 1} Λ]).obj
      (L((iterateHom ΦX.left (m + 1))^*[ModuleCat.{u + 1} Λ]).obj K) ⟶ Z) :
    (leftDerivedUpperStarComp _ gY (iterateHom ΦY.left m) _ hY).hom.app
        ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      L((gY)^*[ModuleCat.{u + 1} Λ]).map
        ((lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf m).hom.app K) ≫
      θ'.hom.app (L((iterateHom ΦX.left m)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
      (R(f.left)_![ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarComp _ gX (iterateHom ΦX.left m) _ hX).inv.app K) ≫ g =
    (leftDerivedUpperStarComp _ ΦY.left (iterateHom ΦY.left m) _
        (ProEtale.iterateHom_succ ΦY.left m)).hom.app ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      L((ΦY.left)^*[ModuleCat.{u + 1} Λ]).map
        ((lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf m).hom.app K) ≫
      θ''.hom.app (L((iterateHom ΦX.left m)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
      (R(f.left)_![ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarComp _ ΦX.left (iterateHom ΦX.left m) _
          (ProEtale.iterateHom_succ ΦX.left m)).inv.app K) ≫ g := by
  subst hθ' hθ'' eX eY
  obtain rfl : h = hfl := rfl
  obtain rfl : iX = iX' := rfl
  obtain rfl : jX = jX' := rfl
  obtain rfl : iY = iY' := rfl
  obtain rfl : jY = jY' := rfl
  obtain rfl : c = c' := rfl
  rw [show hX = ProEtale.iterateHom_succ ΦX.left m from rfl,
    show hY = ProEtale.iterateHom_succ ΦY.left m from rfl]

/-- **The iterates of the pushforward**:
for a correspondence `ψ : LΦ_X^* K ⟶ K` and `m ≥ 1`, the iterates of its pushforward
`ψ' = Rf_! ψ ∘ θ_{f,1}` are `ψ'_m = Rf_! ψ_m ∘ θ_{f,m}`. -/
theorem weilDatumIterate_lowerShriekFrobeniusCorrespondence
    {K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) {m : ℕ} (hm : 1 ≤ m) :
    weilDatumIterate (lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ) m =
      (lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf m).hom.app K ≫
        (R(f.left)_![ModuleCat.{u + 1} Λ]).map (weilDatumIterate ψ m) := by
  have : HasCompactification (pullback.fst ΦY.left f.left) :=
    .of_isPullback (IsPullback.of_hasPullback _ _).flip
  have hfl : ΦX.left ≫ f.left = f.left ≫ ΦY.left := by
    rw [← Over.comp_left, hf, Over.comp_left]
  induction m, hm using Nat.le_induction with
  | base =>
    rw [weilDatumIterate_one, weilDatumIterate_one, Functor.map_comp,
      lowerShriekFrobeniusComparisonIterate.eq_1 Λ ΦX ΦY hf 1]
    unfold lowerShriekFrobeniusCorrespondence
    refine (lowerShriekFrobeniusComparison_hom_app_map_eqToHom_comp Λ ΦX ΦY
      (iterateHom_one ΦX.left).symm (iterateHom_one ΦY.left).symm
      (iterateHom_left_comp_left ΦX ΦY hf 1) hfl _ _ ?_ ?_ K _).symm <;> rfl
  | succ m hm ih =>
    rw [weilDatumIterate_succ, weilDatumIterate_succ, ih,
      lowerShriekFrobeniusComparisonIterate_add Λ ΦX ΦY hf m 1,
      lowerShriekFrobeniusComparisonIterate.eq_1 Λ ΦX ΦY hf 1,
      Functor.map_comp L((ΦY.left)^*[ModuleCat.{u + 1} Λ]),
      ← Functor.comp_map (R(f.left)_![ModuleCat.{u + 1} Λ]) L((ΦY.left)^*[ModuleCat.{u + 1} Λ])]
    unfold lowerShriekFrobeniusCorrespondence
    dsimp only
    simp only [Category.assoc]
    rw [NatTrans.naturality_assoc]
    conv_lhs =>
      rw [Functor.comp_map, ← Functor.map_comp (R(f.left)_![ModuleCat.{u + 1} Λ]),
        ← Iso.inv_hom_id_app_assoc (leftDerivedUpperStarComp _ ΦX.left (iterateHom ΦX.left m) _
          (ProEtale.iterateHom_succ ΦX.left m)) K
          (L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).map (weilDatumIterate ψ m) ≫ ψ),
        Functor.map_comp (R(f.left)_![ModuleCat.{u + 1} Λ])
          ((leftDerivedUpperStarComp _ ΦX.left (iterateHom ΦX.left m) _
          (ProEtale.iterateHom_succ ΦX.left m)).inv.app K)]
    refine (leftDerivedUpperStarComp_hom_app_map_lowerShriekFrobeniusComparison_hom_app_comp Λ
      ΦX ΦY hf (iterateHom_one ΦX.left).symm (iterateHom_one ΦY.left).symm
      (iterateHom_left_comp_left ΦX ΦY hf 1) hfl _ _ ?_ ?_ m _ _ K _).symm <;> rfl

omit [IsFinite ΦX.left] [IsUniversalHomeomorphism ΦX.left] [IsFinite ΦY.left]
  [IsUniversalHomeomorphism ΦY.left] in
variable {ΦX ΦY} in
/-- The composition isomorphism `RΓ_c(Y, Rf_! -) ≅ RΓ_c(X, -)`, from
`R(f ≫ a_Y)_! ≅ Rf_! ⋙ Ra_{Y!}` and `f ≫ a_Y = a_X`. -/
noncomputable def compactlySupportedGlobalSectionsCompIso (f : X ⟶ Y) :
    R(f.left)_![ModuleCat.{u + 1} Λ] ⋙ compactlySupportedGlobalSections _ Y.hom ≅
      compactlySupportedGlobalSections _ X.hom :=
  have : HasCompactification (f.left ≫ Y.hom) := .of_eq (Over.w f).symm
  have : QuasiCompact (f.left ≫ Y.hom) := by
    rw [Over.w f]
    infer_instance
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((rightDerivedLowerShriekCompIso Λ f.left Y.hom).symm ≪≫
      rightDerivedLowerShriekCongrIso Λ (Over.w f)) _

/-- **The operators of the pushforward**:
the composition isomorphism `c_f : RΓ_c(Y, Rf_! K) ≅ RΓ_c(X, K)` intertwines the operators
`T_{c_m}(ψ'_m)` of the iterates of the pushforward `ψ' = Rf_! ψ ∘ θ_{f,1}` and `T_{c_m}(ψ_m)` of
the iterates of `ψ`, for every `m`. -/
theorem frobeniusCompactOperator_lowerShriekFrobeniusCorrespondence
    {K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) (m : ℕ) :
    frobeniusCompactOperator Λ ΦY.left (Over.w ΦY)
        (lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ) m ≫
        (compactlySupportedGlobalSectionsCompIso Λ f).hom.app K =
      (compactlySupportedGlobalSectionsCompIso Λ f).hom.app K ≫
        frobeniusCompactOperator Λ ΦX.left (Over.w ΦX) ψ m := by
  sorry

/-- The operators of the pushforward in degree one: the composition isomorphism
`c_f : RΓ_c(Y, Rf_! K) ≅ RΓ_c(X, K)` intertwines `T(ψ')` and `T(ψ)`. -/
theorem correspondenceOperator_lowerShriekFrobeniusCorrespondence
    {K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    correspondenceOperator Λ ΦY.left (Over.w ΦY)
        (lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ) ≫
        (compactlySupportedGlobalSectionsCompIso Λ f).hom.app K =
      (compactlySupportedGlobalSectionsCompIso Λ f).hom.app K ≫
        correspondenceOperator Λ ΦX.left (Over.w ΦX) ψ := by
  rw [← frobeniusCompactOperator_one, ← frobeniusCompactOperator_one]
  exact frobeniusCompactOperator_lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ 1

/-- **The stalks of the pushforward at fixed points**: let `m ≥ 1`, let `y` be a rational point of
`Y` fixed by `Φ_Y^m`, and let `Z = X ×_Y y` be its fibre, with `i : Z ⟶ X`, carrying the
restriction `Φ_Z` of `Φ_X^m` (for model Frobenii, `Z` is the base change of a scheme over
`𝔽_{q^m}` with `Φ_Z` its `q^m`-power Frobenius,
`ProEtale.CondensedRing.IsModelFrobenius.exists_isModelFrobenius_fibreFrobenius`). Then
compact-support base change `(Rf_! K)_ȳ ≅ RΓ_c(Z, K|_Z)` carries the stalk map `ψ'_{m,ȳ}` of the
iterate of the pushforward `ψ' = Rf_! ψ ∘ θ_{f,1}` to the operator `T_{c_1}(ψ_m|_Z)` of the
restriction of `ψ_m` to the fibre. -/
theorem frobeniusStalkMap_lowerShriekFrobeniusCorrespondence
    {K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) {m : ℕ} (hm : 1 ≤ m)
    {Z : Over (Spec (.of Ω))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [IsSeparated Z.hom] {ΦZ : Z ⟶ Z} [IsProper ΦZ.left] {i : Z ⟶ X}
    (hi : i.left ≫ iterateHom ΦX.left m = ΦZ.left ≫ i.left) {y : RationalPoint Y}
    (hy : y.left ≫ iterateHom ΦY.left m = y.left) (hZ : IsPullback i.left Z.hom f.left y.left) :
    frobeniusStalkMap hy (weilDatumIterate (lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ) m) ≫
        (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map
          ((rightDerivedLowerShriekBaseChangeMap Λ hZ).app K) =
      (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map
          ((rightDerivedLowerShriekBaseChangeMap Λ hZ).app K) ≫
        correspondenceOperator Λ ΦZ.left (Over.w ΦZ)
          (upperStarRestrict i.left hi (weilDatumIterate ψ m)) := by
  sorry

/-- The stalks of the pushforward at fixed points in degree one: for a rational point `y` fixed
by `Φ_Y` with fibre `Z = X ×_Y y` carrying the restriction `Φ_Z` of `Φ_X`, compact-support base
change `(Rf_! K)_ȳ ≅ RΓ_c(Z, K|_Z)` carries the stalk map `ψ'_ȳ` to `T(ψ_1|_Z)`. -/
theorem frobeniusStalkMap_lowerShriekFrobeniusCorrespondence_one
    {K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    {Z : Over (Spec (.of Ω))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [IsSeparated Z.hom] {ΦZ : Z ⟶ Z} [IsProper ΦZ.left] {i : Z ⟶ X}
    (hi : i.left ≫ iterateHom ΦX.left 1 = ΦZ.left ≫ i.left) {y : RationalPoint Y}
    (hy : y.left ≫ ΦY.left = y.left) (hZ : IsPullback i.left Z.hom f.left y.left) :
    frobeniusStalkMap hy (lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ) ≫
        (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map
          ((rightDerivedLowerShriekBaseChangeMap Λ hZ).app K) =
      (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map
          ((rightDerivedLowerShriekBaseChangeMap Λ hZ).app K) ≫
        correspondenceOperator Λ ΦZ.left (Over.w ΦZ)
          (upperStarRestrict i.left hi (weilDatumIterate ψ 1)) := by
  have hy₁ : y.left ≫ iterateHom ΦY.left 1 = y.left := by
    rwa [iterateHom_one]
  rw [← frobeniusStalkMap_weilDatumIterate_one Λ hy₁]
  exact frobeniusStalkMap_lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ le_rfl hi hy₁ hZ

end Model

end AlgebraicGeometry.Etale
