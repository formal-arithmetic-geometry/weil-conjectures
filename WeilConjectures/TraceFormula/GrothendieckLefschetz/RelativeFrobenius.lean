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
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.RelativePullbackBaseChange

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

The degree-one specializations
(`AlgebraicGeometry.Etale.correspondenceOperator_lowerShriekFrobeniusCorrespondence`,
`AlgebraicGeometry.Etale.frobeniusStalkMap_lowerShriekFrobeniusCorrespondence_one`) are derived.

## Implementation details

Statements 1–4 are first proved for an arbitrary cartesian square and relative Frobenius:
the comparison is compact-support base change followed by the pullback `r^♯` along the relative
Frobenius (`AlgebraicGeometry.Etale.lowerShriekFrobeniusComparison_hom_app`); the comparisons of
two pairs of endomorphisms and of their composites satisfy a composition law
(`AlgebraicGeometry.Etale.lowerShriekFrobeniusComparison_comp`), obtained by pasting the
cartesian squares and base changing the pullbacks; and the comparison is compatible with the
pullbacks on compactly supported cohomology
(`AlgebraicGeometry.Etale.lowerShriekPullback_comp_lowerShriekFrobeniusComparison`) and at the
fibres (`AlgebraicGeometry.Etale.lowerShriekFrobeniusComparison_stalk`). The pushforward `ψ'` is
defined through `θ_{f,1}` and the identifications `Φ^1 = Φ`, so that its iterates are computed
from the composition law without unfolding the comparisons.

Terms `lowerShriekFrobeniusComparison ...` that differ only in proof or instance arguments are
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

/-- The Frobenius comparison `θ` is the compact-support base change of the cartesian square
followed by the pullback `r^♯` along the relative Frobenius and the composition isomorphism
`Lr^* Lp^* ≅ L(r ≫ p)^* = LΦ_X^*`. -/
lemma lowerShriekFrobeniusComparison_hom_app [HasCompactification f] [QuasiCompact f]
    [HasCompactification f'] [QuasiCompact f'] (sq : IsPullback p f' f ΦY) (r : X ⟶ X')
    [IsProper r] [IsUniversalHomeomorphism r] (hrp : r ≫ p = ΦX) (hrf : r ≫ f' = f)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (lowerShriekFrobeniusComparison Λ sq r hrp hrf).hom.app K =
      (rightDerivedLowerShriekBaseChangeMap Λ sq).app K ≫
        (lowerShriekPullbackOfComp Λ r hrf).app ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarComp _ r p ΦX hrp.symm).inv.app K) := by
  have : HasCompactification (r ≫ f') := .of_eq hrf.symm
  have : QuasiCompact (r ≫ f') := by
    rw [hrf]
    infer_instance
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  let M : R(f')_![ModuleCat.{u + 1} Λ] ≅
      L((r)^*[ModuleCat.{u + 1} Λ]) ⋙ R(f)_![ModuleCat.{u + 1} Λ] :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (asIso (derivedUpperStarLowerStarAdjunction _ r).unit) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (Functor.isoWhiskerRight (rightDerivedLowerShriekIsoRightDerivedLowerStar _ r).symm _ ≪≫
          (rightDerivedLowerShriekCompIso Λ r f').symm ≪≫ rightDerivedLowerShriekCongrIso Λ hrf)
  have hM : M.hom = lowerShriekPullbackOfComp Λ r hrf := by
    simp only [M, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, asIso_hom,
      Functor.isoWhiskerLeft_hom, lowerShriekPullbackOfComp]
  have hθ : lowerShriekFrobeniusComparison Λ sq r hrp hrf =
      asIso (rightDerivedLowerShriekBaseChangeMap Λ sq) ≪≫
        Functor.isoWhiskerLeft _ M ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (leftDerivedUpperStarComp _ r p ΦX hrp.symm).symm _ := rfl
  rw [hθ, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Functor.isoWhiskerLeft_hom, hM,
    NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, asIso_hom, Functor.whiskerLeft_app,
    Iso.symm_hom, Functor.associator_inv_app, Category.id_comp, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom]

end Comparison

section Composition

variable {X Y X'a X'b X'ab : Scheme.{u}}

/-- **The composition law of the Frobenius comparisons**: for two pairs `a_X, a_Y` and
`b_X, b_Y` of endomorphisms compatible with `f`, with relative Frobenii `r_a`, `r_b`, `r_{ab}`
for `a`, `b` and the composites `a_X ≫ b_X`, `a_Y ≫ b_Y`,
`θ_{ab} = Rf_!(L(a_X ≫ b_X)^* ≅ La_X^* Lb_X^*) ∘ θ_a(Lb_X^* -) ∘ La_Y^*(θ_b)
∘ (L(a_Y ≫ b_Y)^* ≅ La_Y^* Lb_Y^*)`. -/
theorem lowerShriekFrobeniusComparison_comp (aX bX abX : X ⟶ X) (aY bY abY : Y ⟶ Y)
    (f : X ⟶ Y) [HasCompactification f] [QuasiCompact f]
    {pa : X'a ⟶ X} {f'a : X'a ⟶ Y} [HasCompactification f'a] [QuasiCompact f'a]
    (sqa : IsPullback pa f'a f aY) (ra : X ⟶ X'a) [IsProper ra] [IsUniversalHomeomorphism ra]
    (hrpa : ra ≫ pa = aX) (hrfa : ra ≫ f'a = f)
    {pb : X'b ⟶ X} {f'b : X'b ⟶ Y} [HasCompactification f'b] [QuasiCompact f'b]
    (sqb : IsPullback pb f'b f bY) (rb : X ⟶ X'b) [IsProper rb] [IsUniversalHomeomorphism rb]
    (hrpb : rb ≫ pb = bX) (hrfb : rb ≫ f'b = f)
    {pab : X'ab ⟶ X} {f'ab : X'ab ⟶ Y} [HasCompactification f'ab] [QuasiCompact f'ab]
    (sqab : IsPullback pab f'ab f abY) (rab : X ⟶ X'ab) [IsProper rab]
    [IsUniversalHomeomorphism rab] (hrpab : rab ≫ pab = abX) (hrfab : rab ≫ f'ab = f)
    (hX : abX = aX ≫ bX) (hY : abY = aY ≫ bY)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (lowerShriekFrobeniusComparison Λ sqab rab hrpab hrfab).hom.app K =
      (leftDerivedUpperStarComp _ aY bY abY hY).hom.app
          ((R(f)_![ModuleCat.{u + 1} Λ]).obj K) ≫
        L((aY)^*[ModuleCat.{u + 1} Λ]).map
          ((lowerShriekFrobeniusComparison Λ sqb rb hrpb hrfb).hom.app K) ≫
        (lowerShriekFrobeniusComparison Λ sqa ra hrpa hrfa).hom.app
          (L((bX)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarComp _ aX bX abX hX).inv.app K) := by
  subst hX hY
  obtain ⟨q, hq₁, hq₂⟩ : ∃ q : X'ab ⟶ X'b, q ≫ pb = pab ∧ q ≫ f'b = f'ab ≫ aY :=
    ⟨sqb.lift pab (f'ab ≫ aY) (by rw [sqab.w, Category.assoc]), sqb.lift_fst _ _ _,
      sqb.lift_snd _ _ _⟩
  subst hq₁ hrpb hrpa hrfb
  have hQ : IsPullback q f'ab f'b aY := IsPullback.of_right sqab hq₂ sqb
  obtain ⟨t, ht₁, ht₂⟩ : ∃ t : X'a ⟶ X'ab, t ≫ q = pa ≫ rb ∧ t ≫ f'ab = f'a :=
    ⟨hQ.lift (pa ≫ rb) f'a (by rw [Category.assoc, sqa.w]), hQ.lift_fst _ _ _,
      hQ.lift_snd _ _ _⟩
  subst ht₂
  have hT : IsPullback pa t rb q := IsPullback.of_bot sqa ht₁.symm hQ
  obtain rfl : rab = ra ≫ t := sqab.hom_ext
    (by rw [hrpab]; simp only [Category.assoc, reassoc_of% ht₁])
    (by rw [hrfab, Category.assoc, hrfa])
  have : IsProper t := MorphismProperty.of_isPullback (P := @IsProper) hT ‹_›
  rw [lowerShriekFrobeniusComparison_hom_app, lowerShriekFrobeniusComparison_hom_app,
    lowerShriekFrobeniusComparison_hom_app]
  have hH := rightDerivedLowerShriekBaseChangeMap_paste_horiz (Λ := Λ) sqb hQ sqab rfl rfl K
  have hN₁ := (lowerShriekPullbackOfComp Λ (ra ≫ t) hrfab).naturality
    (X := L((q)^*[ModuleCat.{u + 1} Λ]).obj (L((pb)^*[ModuleCat.{u + 1} Λ]).obj K))
    (Y := L((q ≫ pb)^*[ModuleCat.{u + 1} Λ]).obj K)
    ((leftDerivedUpperStarComp _ q pb (q ≫ pb) rfl).inv.app K)
  rw [Functor.comp_map] at hN₁
  have hC := lowerShriekPullbackOfComp_comp_app Λ ra t (ra ≫ t) rfl hrfa rfl hrfab
    (L((q)^*[ModuleCat.{u + 1} Λ]).obj (L((pb)^*[ModuleCat.{u + 1} Λ]).obj K))
  rw [← hH]
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% hN₁, hC]
  have hEx := (rightDerivedLowerShriekBaseChangeMap Λ sqa).naturality
    (X := L((rb)^*[ModuleCat.{u + 1} Λ]).obj (L((pb)^*[ModuleCat.{u + 1} Λ]).obj K))
    (Y := L((rb ≫ pb)^*[ModuleCat.{u + 1} Λ]).obj K)
    ((leftDerivedUpperStarComp _ rb pb (rb ≫ pb) rfl).inv.app K)
  rw [Functor.comp_map, Functor.comp_map] at hEx
  have hB := map_lowerShriekPullbackOfComp_app_comp_rightDerivedLowerShriekBaseChangeMap_app Λ
    hT hQ sqa rfl rfl (L((pb)^*[ModuleCat.{u + 1} Λ]).obj K)
  have hN₂ := (lowerShriekPullbackOfComp Λ ra hrfa).naturality
    (X := L((t)^*[ModuleCat.{u + 1} Λ]).obj
      (L((q)^*[ModuleCat.{u + 1} Λ]).obj (L((pb)^*[ModuleCat.{u + 1} Λ]).obj K)))
    (Y := L((pa)^*[ModuleCat.{u + 1} Λ]).obj (L((rb ≫ pb)^*[ModuleCat.{u + 1} Λ]).obj K))
    ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) hT.toCommSq).hom.app
        (L((pb)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
      L((pa)^*[ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarComp _ rb pb (rb ≫ pb) rfl).inv.app K))
  rw [Functor.comp_map, Functor.map_comp, Category.assoc] at hN₂
  have hCoh := congrArg (R(rb ≫ f'b)_![ModuleCat.{u + 1} Λ]).map
    (leftDerivedUpperStarComp_inv_app_relativeFrobenius Λ (ra := ra) (pb := pb) hT.toCommSq rfl
      rfl rfl
      (by simp only [Category.assoc, reassoc_of% ht₁]) K)
  simp only [Category.assoc]
  simp only [reassoc_of% hEx, reassoc_of% hB, reassoc_of% hN₂]
  simp only [Functor.map_comp, Category.assoc] at hCoh ⊢
  simp only [hCoh]

end Composition

/-! ### The comparison at a fibre -/

section Fibre

variable {X Y X' Z s : Scheme.{u}}

/-- **The Frobenius comparison at a fibre**: for the fibre `Z = X ×_Y y` of `f` over a point
`y : s ⟶ Y` fixed by `Φ_Y`, carrying an endomorphism `Φ_Z` over `s` compatible with `Φ_X`,
compact-support base change `Ex_! : Ly^* Rf_! ⟶ Ra_! Li^*` carries `Ly^*(θ)` to the pullback
`Φ_Z^♯` on `Ra_!` followed by the identification `LΦ_Z^* Li^* ≅ Li^* LΦ_X^*`. -/
theorem lowerShriekFrobeniusComparison_stalk {ΦX : X ⟶ X} {ΦY : Y ⟶ Y} {f : X ⟶ Y}
    {p : X' ⟶ X} {f' : X' ⟶ Y} [HasCompactification f] [QuasiCompact f]
    [HasCompactification f'] [QuasiCompact f'] (sq : IsPullback p f' f ΦY) (r : X ⟶ X')
    [IsProper r] [IsUniversalHomeomorphism r] (hrp : r ≫ p = ΦX) (hrf : r ≫ f' = f)
    {a : Z ⟶ s} [QuasiCompact a] [HasCompactification a] {ΦZ : Z ⟶ Z} [IsProper ΦZ]
    (hΦZ : ΦZ ≫ a = a) {i : Z ⟶ X} {y : s ⟶ Y} (hi : i ≫ ΦX = ΦZ ≫ i) (hy : y ≫ ΦY = y)
    (hZ : IsPullback i a f y)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp _ y ΦY y hy.symm).hom.app ((R(f)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      L((y)^*[ModuleCat.{u + 1} Λ]).map
        ((lowerShriekFrobeniusComparison Λ sq r hrp hrf).hom.app K) ≫
      (rightDerivedLowerShriekBaseChangeMap Λ hZ).app (L((ΦX)^*[ModuleCat.{u + 1} Λ]).obj K) =
    (rightDerivedLowerShriekBaseChangeMap Λ hZ).app K ≫
      (lowerShriekPullback Λ ΦZ hΦZ).app (L((i)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarComp _ ΦZ i (i ≫ ΦX) hi).inv.app K ≫
          (leftDerivedUpperStarComp _ i ΦX).hom.app K) := by
  subst hrp hrf
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j : Z ⟶ X', j ≫ p = i ∧ j ≫ f' = a ≫ y :=
    ⟨sq.lift i (a ≫ y) (by rw [hZ.w, Category.assoc, hy]), sq.lift_fst _ _ _,
      sq.lift_snd _ _ _⟩
  subst hj₁
  have hL : IsPullback j a f' y := IsPullback.of_right (by rw [hy]; exact hZ) hj₂ sq
  have hTw : (j ≫ p) ≫ r = ΦZ ≫ j := sq.hom_ext
    (by simp only [Category.assoc] at hi ⊢; exact hi)
    (by rw [Category.assoc, hZ.w, Category.assoc, hj₂, ← Category.assoc, hΦZ])
  have hT : IsPullback (j ≫ p) ΦZ r j := IsPullback.of_bot (by rw [hΦZ]; exact hZ) hTw hL
  have hH := rightDerivedLowerShriekBaseChangeMap_paste_horiz (Λ := Λ) sq hL hZ hy.symm rfl K
  have hN₁ := (rightDerivedLowerShriekBaseChangeMap Λ hZ).naturality
    (X := L((r)^*[ModuleCat.{u + 1} Λ]).obj (L((p)^*[ModuleCat.{u + 1} Λ]).obj K))
    (Y := L((r ≫ p)^*[ModuleCat.{u + 1} Λ]).obj K)
    ((leftDerivedUpperStarComp _ r p (r ≫ p) rfl).inv.app K)
  rw [Functor.comp_map, Functor.comp_map] at hN₁
  have hB := map_lowerShriekPullbackOfComp_app_comp_rightDerivedLowerShriekBaseChangeMap_app Λ
    hT hL hZ rfl hΦZ (L((p)^*[ModuleCat.{u + 1} Λ]).obj K)
  rw [lowerShriekPullbackOfComp_eq_lowerShriekPullback] at hB
  have hN₂ := (lowerShriekPullback Λ ΦZ hΦZ).naturality
    (X := L((j)^*[ModuleCat.{u + 1} Λ]).obj (L((p)^*[ModuleCat.{u + 1} Λ]).obj K))
    (Y := L((j ≫ p)^*[ModuleCat.{u + 1} Λ]).obj K)
    ((leftDerivedUpperStarComp _ j p (j ≫ p) rfl).inv.app K)
  rw [Functor.comp_map] at hN₂
  have hc := leftDerivedUpperStarComp_relativeFrobenius_fibre Λ hT.toCommSq hi K
  have hc' : (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) hT.toCommSq).hom.app
        ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      (L((j ≫ p)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarComp _ r p (r ≫ p) rfl).inv.app K) =
      (L((ΦZ)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarComp _ j p (j ≫ p) rfl).inv.app K) ≫
      (leftDerivedUpperStarComp _ ΦZ (j ≫ p) ((j ≫ p) ≫ r ≫ p) hi).inv.app K ≫
      (leftDerivedUpperStarComp _ (j ≫ p) (r ≫ p) ((j ≫ p) ≫ r ≫ p) rfl).hom.app K := by
    rw [← hc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hc'' := congrArg (R(a)_![ModuleCat.{u + 1} Λ]).map hc'
  simp only [Functor.map_comp] at hc''
  rw [lowerShriekFrobeniusComparison_hom_app, ← hH]
  simp only [Functor.map_comp, Category.assoc]
  simp only [hN₁, reassoc_of% hB, reassoc_of% hN₂, hc'']

end Fibre

/-! ### The comparison on compactly supported cohomology -/

section Pullback

variable {X Y X' s : Scheme.{u}}

/-- **The Frobenius comparison on compactly supported cohomology**: under the composition
isomorphism `Ra_{Y!} Rf_! ≅ Ra_{X!}`, the pullback `Φ_Y^♯` followed by `Ra_{Y!}(θ)` is the
pullback `Φ_X^♯`. -/
theorem lowerShriekPullback_comp_lowerShriekFrobeniusComparison {ΦX : X ⟶ X} {ΦY : Y ⟶ Y}
    {f : X ⟶ Y} {p : X' ⟶ X} {f' : X' ⟶ Y} [HasCompactification f] [QuasiCompact f]
    [HasCompactification f'] [QuasiCompact f'] (sq : IsPullback p f' f ΦY) (r : X ⟶ X')
    [IsProper r] [IsUniversalHomeomorphism r] (hrp : r ≫ p = ΦX) (hrf : r ≫ f' = f)
    {aX : X ⟶ s} {aY : Y ⟶ s} [QuasiCompact aX] [HasCompactification aX] [QuasiCompact aY]
    [HasCompactification aY] [HasCompactification (f ≫ aY)] [QuasiCompact (f ≫ aY)]
    [HasCompactification (f' ≫ aY)] [QuasiCompact (f' ≫ aY)] [HasCompactification (f' ≫ ΦY)]
    [QuasiCompact (f' ≫ ΦY)] [IsProper ΦX] [IsProper ΦY] (hX : ΦX ≫ aX = aX)
    (hY : ΦY ≫ aY = aY) (hf : f ≫ aY = aX)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (lowerShriekPullback Λ ΦY hY).app ((R(f)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      (R(aY)_![ModuleCat.{u + 1} Λ]).map
        ((lowerShriekFrobeniusComparison Λ sq r hrp hrf).hom.app K) ≫
      (rightDerivedLowerShriekCompIso Λ f aY).inv.app (L((ΦX)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
      (rightDerivedLowerShriekCongrIso Λ hf).hom.app (L((ΦX)^*[ModuleCat.{u + 1} Λ]).obj K) =
    (rightDerivedLowerShriekCompIso Λ f aY).inv.app K ≫
      (rightDerivedLowerShriekCongrIso Λ hf).hom.app K ≫
      (lowerShriekPullback Λ ΦX hX).app K := by
  subst hrp hrf hf
  have : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) sq.flip ‹_›
  have hf' : f' ≫ aY = p ≫ (r ≫ f') ≫ aY := by
    rw [← Category.assoc, sq.w, Category.assoc, hY]
  have : HasCompactification (p ≫ (r ≫ f') ≫ aY) := .of_eq hf'
  have : QuasiCompact (p ≫ (r ≫ f') ≫ aY) := by rw [← hf']; infer_instance
  have : HasCompactification (p ≫ r ≫ f') := .of_eq sq.w.symm
  have : QuasiCompact (p ≫ r ≫ f') := by rw [sq.w]; infer_instance
  have : HasCompactification ((p ≫ r ≫ f') ≫ aY) := .of_eq (hf'.trans (by simp))
  have : QuasiCompact ((p ≫ r ≫ f') ≫ aY) := by rw [Category.assoc, ← hf']; infer_instance
  have : HasCompactification ((f' ≫ ΦY) ≫ aY) := .of_eq (by rw [Category.assoc, hY])
  have : QuasiCompact ((f' ≫ ΦY) ≫ aY) := by rw [Category.assoc, hY]; infer_instance
  have : HasCompactification (f' ≫ ΦY ≫ aY) := .of_eq (by rw [hY])
  have : QuasiCompact (f' ≫ ΦY ≫ aY) := by rw [hY]; infer_instance
  have : HasCompactification (ΦY ≫ aY) := .of_eq hY.symm
  have : QuasiCompact (ΦY ≫ aY) := by rw [hY]; infer_instance
  have : HasCompactification (r ≫ f' ≫ aY) := .of_eq (Category.assoc _ _ _)
  have : QuasiCompact (r ≫ f' ≫ aY) := by rw [← Category.assoc]; infer_instance
  have hM := lowerShriekPullback_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app Λ sq hY hf' K
  have h' : r ≫ p ≫ (r ≫ f') ≫ aY = (r ≫ f') ≫ aY := by rw [← Category.assoc, hX]
  have hPf := map_lowerShriekPullbackOfComp_app_comp_compIso Λ r f' aY
    ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K)
  have hcP := congrIso_hom_app_comp_lowerShriekPullbackOfComp_app Λ r hf'
    (rfl : r ≫ f' ≫ aY = r ≫ f' ≫ aY) h' (Category.assoc r f' aY).symm
    ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K)
  have hX₁ : (R(aY)_![ModuleCat.{u + 1} Λ]).map
        ((lowerShriekPullbackOfComp Λ r (rfl : r ≫ f' = r ≫ f')).app
          ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
      (rightDerivedLowerShriekCompIso Λ (r ≫ f') aY).inv.app
        ((L((r)^*[ModuleCat.{u + 1} Λ])).obj ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K)) =
      (rightDerivedLowerShriekCompIso Λ f' aY).inv.app ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (rightDerivedLowerShriekCongrIso Λ hf').hom.app ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (lowerShriekPullbackOfComp Λ r h').app ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K) := by
    rw [hcP, ← reassoc_of% hPf, rightDerivedLowerShriekCongrIso_hom_app_trans,
      rightDerivedLowerShriekCongrIso_hom_app_self, Category.comp_id]
  have hn₁ := (rightDerivedLowerShriekCompIso Λ (r ≫ f') aY).inv.naturality
    (X := L((r)^*[ModuleCat.{u + 1} Λ]).obj ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K))
    (Y := L((r ≫ p)^*[ModuleCat.{u + 1} Λ]).obj K)
    ((leftDerivedUpperStarComp _ r p (r ≫ p) rfl).inv.app K)
  rw [Functor.comp_map] at hn₁
  have hcomp := lowerShriekPullbackOfComp_comp_app Λ r p (r ≫ p) rfl h' rfl hX K
  rw [lowerShriekFrobeniusComparison_hom_app,
    ← lowerShriekPullbackOfComp_eq_lowerShriekPullback Λ (r ≫ p) hX, hcomp]
  simp only [rightDerivedLowerShriekCongrIso_hom_app_self, Functor.map_comp, Category.assoc]
  dsimp only [Functor.comp_obj]
  simp only [Category.id_comp, Category.comp_id]
  rw [hn₁, reassoc_of% hX₁, reassoc_of% hM]

end Pullback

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

omit [Finite Λ] [QuasiCompact a] [HasCompactification a] in
/-- The composition isomorphisms of derived pullbacks along equal first factors agree up to the
cast. -/
lemma leftDerivedUpperStarComp_hom_app_eq_comp_eqToHom {g g' b ab : X ⟶ X} (e : g = g')
    (h : ab = g ≫ b) (h' : ab = g' ≫ b)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp _ g' b ab h').hom.app K =
      (leftDerivedUpperStarComp _ g b ab h).hom.app K ≫
        eqToHom (congrArg (fun k ↦ L((k)^*[ModuleCat.{u + 1} Λ]).obj
          (L((b)^*[ModuleCat.{u + 1} Λ]).obj K)) e) := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

omit [Finite Λ] [QuasiCompact a] [HasCompactification a] in
/-- The inverses of the composition isomorphisms of derived pullbacks along equal first factors
agree up to the cast. -/
lemma leftDerivedUpperStarComp_inv_app_eq_eqToHom_comp {g g' b ab : X ⟶ X} (e : g = g')
    (h : ab = g ≫ b) (h' : ab = g' ≫ b)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp _ g' b ab h').inv.app K =
      eqToHom (congrArg (fun k ↦ L((k)^*[ModuleCat.{u + 1} Λ]).obj
          (L((b)^*[ModuleCat.{u + 1} Λ]).obj K)) e.symm) ≫
        (leftDerivedUpperStarComp _ g b ab h).inv.app K := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

omit [Finite Λ] [QuasiCompact a] [HasCompactification a] in
/-- The derived pullbacks along equal morphisms agree up to the casts. -/
lemma leftDerivedUpperStar_map_comp_eqToHom_of_eq {g g' : X ⟶ X} (e : g = g')
    {K K' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : K ⟶ K') :
    L((g)^*[ModuleCat.{u + 1} Λ]).map φ ≫
        eqToHom (congrArg (fun k ↦ L((k)^*[ModuleCat.{u + 1} Λ]).obj K') e) =
      eqToHom (congrArg (fun k ↦ L((k)^*[ModuleCat.{u + 1} Λ]).obj K) e) ≫
        L((g')^*[ModuleCat.{u + 1} Λ]).map φ := by
  subst e
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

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

omit [LocallyOfFiniteType Y.hom] in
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
  have h := lowerShriekFrobeniusComparison_comp Λ (iterateHom ΦX.left n) (iterateHom ΦX.left m)
    (iterateHom ΦX.left (m + n)) (iterateHom ΦY.left n) (iterateHom ΦY.left m)
    (iterateHom ΦY.left (m + n)) f.left
    (IsPullback.of_hasPullback (iterateHom ΦY.left n) f.left).flip
    (relativeFrobenius f.left _ _ (iterateHom_left_comp_left ΦX ΦY hf n))
    (relativeFrobenius_snd ..) (relativeFrobenius_fst ..)
    (IsPullback.of_hasPullback (iterateHom ΦY.left m) f.left).flip
    (relativeFrobenius f.left _ _ (iterateHom_left_comp_left ΦX ΦY hf m))
    (relativeFrobenius_snd ..) (relativeFrobenius_fst ..)
    (IsPullback.of_hasPullback (iterateHom ΦY.left (m + n)) f.left).flip
    (relativeFrobenius f.left _ _ (iterateHom_left_comp_left ΦX ΦY hf (m + n)))
    (relativeFrobenius_snd ..) (relativeFrobenius_fst ..)
    (ProEtale.iterateHom_add ΦX.left m n) (ProEtale.iterateHom_add ΦY.left m n) K
  have e (k : ℕ) : lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf k =
      lowerShriekFrobeniusComparison Λ
        (IsPullback.of_hasPullback (iterateHom ΦY.left k) f.left).flip
        (relativeFrobenius f.left _ _ (iterateHom_left_comp_left ΦX ΦY hf k))
        (relativeFrobenius_snd ..) (relativeFrobenius_fst ..) := rfl
  rw [e, e, e]
  exact h

example (k : ℕ) : lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf k =
    lowerShriekFrobeniusComparison Λ (IsPullback.of_hasPullback (iterateHom ΦY.left k) f.left).flip
      (relativeFrobenius f.left (iterateHom ΦX.left k) (iterateHom ΦY.left k)
        (iterateHom_left_comp_left ΦX ΦY hf k))
      (relativeFrobenius_snd ..) (relativeFrobenius_fst ..) := rfl

/-- The *pushforward* `ψ' = Rf_! ψ ∘ θ_{f,1} : LΦ_Y^* Rf_! K ⟶ Rf_! K` of a correspondence
`ψ : LΦ_X^* K ⟶ K` along `f`, for the Frobenius comparison `θ_{f,1}` of the relative Frobenius
`r_1 = (f, Φ_X) : X ⟶ Y ×_{Φ_Y, Y, f} X`, read through `Φ^1 = Φ`. The correspondence `ψ` need
not be invertible. -/
noncomputable def lowerShriekFrobeniusCorrespondence
    {K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    L((ΦY.left)^*[ModuleCat.{u + 1} Λ]).obj ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K) ⟶
      (R(f.left)_![ModuleCat.{u + 1} Λ]).obj K :=
  eqToHom (congrArg (fun g ↦ L((g)^*[ModuleCat.{u + 1} Λ]).obj
      ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K)) (iterateHom_one ΦY.left).symm) ≫
    (lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf 1).hom.app K ≫
    (R(f.left)_![ModuleCat.{u + 1} Λ]).map
      (eqToHom (congrArg (fun g ↦ L((g)^*[ModuleCat.{u + 1} Λ]).obj K) (iterateHom_one ΦX.left)) ≫
        ψ)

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

omit [LocallyOfFiniteType Y.hom] in
/-- **The iterates of the pushforward**:
for a correspondence `ψ : LΦ_X^* K ⟶ K` and `m ≥ 1`, the iterates of its pushforward
`ψ' = Rf_! ψ ∘ θ_{f,1}` are `ψ'_m = Rf_! ψ_m ∘ θ_{f,m}`. -/
theorem weilDatumIterate_lowerShriekFrobeniusCorrespondence
    {K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) {m : ℕ} (hm : 1 ≤ m) :
    weilDatumIterate (lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ) m =
      (lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf m).hom.app K ≫
        (R(f.left)_![ModuleCat.{u + 1} Λ]).map (weilDatumIterate ψ m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [weilDatumIterate_one, weilDatumIterate_one, lowerShriekFrobeniusCorrespondence,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  | succ m hm ih =>
    have hn := (lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf 1).hom.naturality
      (X := L((iterateHom ΦX.left m)^*[ModuleCat.{u + 1} Λ]).obj K) (Y := K)
      (weilDatumIterate ψ m)
    rw [Functor.comp_map, Functor.comp_map] at hn
    rw [weilDatumIterate_succ, weilDatumIterate_succ, ih, lowerShriekFrobeniusCorrespondence,
      lowerShriekFrobeniusComparisonIterate_add Λ ΦX ΦY hf m 1,
      leftDerivedUpperStarComp_hom_app_eq_comp_eqToHom _ (iterateHom_one ΦY.left).symm
        (ProEtale.iterateHom_succ ΦY.left m) (ProEtale.iterateHom_add ΦY.left m 1),
      leftDerivedUpperStarComp_inv_app_eq_eqToHom_comp _ (iterateHom_one ΦX.left).symm
        (ProEtale.iterateHom_succ ΦX.left m) (ProEtale.iterateHom_add ΦX.left m 1)]
    have hX := congrArg (R(f.left)_![ModuleCat.{u + 1} Λ]).map
      (leftDerivedUpperStar_map_comp_eqToHom_of_eq Λ (iterateHom_one ΦX.left)
        (weilDatumIterate ψ m))
    rw [Functor.map_comp, Functor.map_comp] at hX
    have hc : (R(f.left)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarComp _ ΦX.left (iterateHom ΦX.left m) (iterateHom ΦX.left (m + 1))
            (ProEtale.iterateHom_succ ΦX.left m)).inv.app K) ≫
        (R(f.left)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarComp _ ΦX.left (iterateHom ΦX.left m) (iterateHom ΦX.left (m + 1))
            (ProEtale.iterateHom_succ ΦX.left m)).hom.app K) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    simp only [Functor.map_comp, Category.assoc, reassoc_of% hc]
    simp only [reassoc_of%
      (leftDerivedUpperStar_map_comp_eqToHom_of_eq Λ (iterateHom_one ΦY.left).symm
        ((R(f.left)_![ModuleCat.{u + 1} Λ]).map (weilDatumIterate ψ m))),
      reassoc_of% hn, reassoc_of% hX,
      reassoc_of% (leftDerivedUpperStar_map_comp_eqToHom_of_eq Λ (iterateHom_one ΦY.left).symm
        ((lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf m).hom.app K))]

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
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : QuasiSeparatedSpace Y.left := IsLocallyNoetherian.quasiSeparatedSpace
  let : HasCompactification (f.left ≫ Y.hom) := .of_eq (Over.w f).symm
  let : QuasiCompact (f.left ≫ Y.hom) := by
    rw [Over.w f]
    infer_instance
  have hc : (compactlySupportedGlobalSectionsCompIso Λ f).hom.app K =
      (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map
        ((rightDerivedLowerShriekCompIso Λ f.left Y.hom).inv.app K ≫
          (rightDerivedLowerShriekCongrIso Λ (Over.w f)).hom.app K) := by
    have h₀ : compactlySupportedGlobalSectionsCompIso Λ f =
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight ((rightDerivedLowerShriekCompIso Λ f.left Y.hom).symm ≪≫
            rightDerivedLowerShriekCongrIso Λ (Over.w f)) _ := rfl
    rw [h₀, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.associator_inv_app]
    refine (Category.id_comp _).trans ?_
    rw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.trans_hom, NatTrans.comp_app,
      Iso.symm_hom]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzY := lowerShriekPullback_app_comp_map_of_eq_id Λ
      (ProEtale.iterateHom_comp_of_comp_eq (Over.w ΦY) 0) (ProEtale.iterateHom_zero ΦY.left)
      (weilDatumIterate (lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ) 0)
      (heq_of_eq (weilDatumIterate_zero _))
    have hzX := lowerShriekPullback_app_comp_map_of_eq_id Λ
      (ProEtale.iterateHom_comp_of_comp_eq (Over.w ΦX) 0) (ProEtale.iterateHom_zero ΦX.left)
      (weilDatumIterate ψ 0) (heq_of_eq (weilDatumIterate_zero _))
    rw [frobeniusCompactOperator, frobeniusCompactOperator, correspondenceOperator,
      correspondenceOperator, hzY, hzX, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · have e : lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf m =
        lowerShriekFrobeniusComparison Λ
          (IsPullback.of_hasPullback (iterateHom ΦY.left m) f.left).flip
          (relativeFrobenius f.left _ _ (iterateHom_left_comp_left ΦX ΦY hf m))
          (relativeFrobenius_snd ..) (relativeFrobenius_fst ..) := rfl
    have hE := lowerShriekPullback_comp_lowerShriekFrobeniusComparison Λ
      (IsPullback.of_hasPullback (iterateHom ΦY.left m) f.left).flip
      (relativeFrobenius f.left _ _ (iterateHom_left_comp_left ΦX ΦY hf m))
      (relativeFrobenius_snd ..) (relativeFrobenius_fst ..)
      (ProEtale.iterateHom_comp_of_comp_eq (Over.w ΦX) m)
      (ProEtale.iterateHom_comp_of_comp_eq (Over.w ΦY) m) (Over.w f) K
    have n₁ := (rightDerivedLowerShriekCompIso Λ f.left Y.hom).inv.naturality
      (X := L((iterateHom ΦX.left m)^*[ModuleCat.{u + 1} Λ]).obj K) (Y := K)
      (weilDatumIterate ψ m)
    have n₂ := (rightDerivedLowerShriekCongrIso Λ (Over.w f)).hom.naturality
      (X := L((iterateHom ΦX.left m)^*[ModuleCat.{u + 1} Λ]).obj K) (Y := K)
      (weilDatumIterate ψ m)
    rw [Functor.comp_map] at n₁
    rw [frobeniusCompactOperator, frobeniusCompactOperator, correspondenceOperator,
      correspondenceOperator, weilDatumIterate_lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ hm,
      e, hc, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% n₁, n₂, reassoc_of% hE]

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

omit [LocallyOfFiniteType Y.hom] in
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
  have e : lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf m =
      lowerShriekFrobeniusComparison Λ
        (IsPullback.of_hasPullback (iterateHom ΦY.left m) f.left).flip
        (relativeFrobenius f.left _ _ (iterateHom_left_comp_left ΦX ΦY hf m))
        (relativeFrobenius_snd ..) (relativeFrobenius_fst ..) := rfl
  have hS := lowerShriekFrobeniusComparison_stalk Λ
    (IsPullback.of_hasPullback (iterateHom ΦY.left m) f.left).flip
    (relativeFrobenius f.left _ _ (iterateHom_left_comp_left ΦX ΦY hf m))
    (relativeFrobenius_snd ..) (relativeFrobenius_fst ..) (Over.w ΦZ) hi hy hZ K
  have hn := (rightDerivedLowerShriekBaseChangeMap Λ hZ).naturality
    (X := L((iterateHom ΦX.left m)^*[ModuleCat.{u + 1} Λ]).obj K) (Y := K)
    (weilDatumIterate ψ m)
  rw [Functor.comp_map, Functor.comp_map] at hn
  have key := congrArg (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map
    (show (leftDerivedUpperStarComp _ y.left (iterateHom ΦY.left m) y.left hy.symm).hom.app
          ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K) ≫
        (L((y.left)^*[ModuleCat.{u + 1} Λ])).map
        ((lowerShriekFrobeniusComparisonIterate Λ ΦX ΦY hf m).hom.app K ≫
          (R(f.left)_![ModuleCat.{u + 1} Λ]).map (weilDatumIterate ψ m)) ≫
        (rightDerivedLowerShriekBaseChangeMap Λ hZ).app K =
      (rightDerivedLowerShriekBaseChangeMap Λ hZ).app K ≫
        (lowerShriekPullback Λ ΦZ.left (Over.w ΦZ)).app (L((i.left)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
        (R(Z.hom)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarComp _ ΦZ.left i.left _ hi).inv.app K ≫
            (leftDerivedUpperStarComp _ i.left (iterateHom ΦX.left m)).hom.app K ≫
            L((i.left)^*[ModuleCat.{u + 1} Λ]).map (weilDatumIterate ψ m)) from by
      rw [e]
      simp only [Functor.map_comp, Category.assoc, hn, reassoc_of% hS])
  rw [weilDatumIterate_lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ hm, frobeniusStalkMap,
    correspondenceOperator, upperStarRestrict]
  simp only [Functor.map_comp, Category.assoc] at key ⊢
  exact key

omit [LocallyOfFiniteType Y.hom] in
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
