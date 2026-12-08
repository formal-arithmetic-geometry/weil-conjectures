/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalizationTriangle
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.RelativeFrobenius
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalTerm
public import WeilConjectures.SixFunctors.Etale.Derived.ClopenTransfer
public import WeilConjectures.EtaleCohomology.Purity.Smooth.IdentitySquareBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionExchange
import all WeilConjectures.AlgebraicGeometry.Affine.Trace.AffineTraceLineOpenCounitBaseChange
import WeilConjectures.Tactic.HEqCongr
import WeilConjectures.Tactic.TransportExact

/-!
# The open counit and pushforwards of Frobenius correspondences

Let `j : U ⟶ X` be a quasi-compact open immersion of separated schemes of finite type over a
field, compatible with finite universal homeomorphisms `Φ_U`, `Φ_X`. For a correspondence
`ψ : LΦ_X^* K ⟶ K` with finite coefficients, the counit `Rj_! Lj^* K ⟶ K`
(`AlgebraicGeometry.Etale.lowerShriekOpenCounit`) intertwines the pushforward
`ψ'_U = Rj_! ψ_{|U} ∘ θ_{j,1}` (`AlgebraicGeometry.Etale.lowerShriekFrobeniusCorrespondence`)
of the restriction of `ψ` to `U` with `ψ`.

## Main statements

- `AlgebraicGeometry.Etale.lowerShriekOpenCounit_comp_eq`
-/

@[expose] public section

-- The proofs in this file were developed with the default transparency settings.
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 1

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

open ProEtale (iterateHom iterateHom_one)



variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

section OpenImmersion

variable {U U' X X' : Scheme.{u}}

/-- Cancelling an isomorphism `i` against a commutative square `m ≫ k = i.hom ≫ b`, after a
composite of images under a functor. -/
private lemma map_comp_map_comp_inv_comp_eq {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {P Q R : C} {S T V : D} (x : P ⟶ Q) (y : Q ⟶ R) (i : S ≅ G.obj R) (m : S ⟶ T) (k : T ⟶ V)
    (b : G.obj R ⟶ V) (h : m ≫ k = i.hom ≫ b) :
    G.map x ≫ (G.map y ≫ i.inv ≫ m) ≫ k = G.map (x ≫ y) ≫ b := by
  rw [Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc, Functor.map_comp, Category.assoc]

/-- The component of `Rj_! ≅ D(j_!)` for a quasi-compact open immersion `j`: the comparison of
`Rj_!` with the lower shriek of the compactification `U ⟶[j] X ⟶[𝟙] X`, followed by the
identification `R(𝟙)_* ≅ 𝟭`. -/
lemma rightDerivedLowerShriekIsoOfIsOpenImmersion_hom_app (j : U ⟶ X) [IsOpenImmersion j]
    [QuasiCompact j] [HasCompactification j]
    (M : _root_.DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).hom.app M =
      (rightDerivedLowerShriekIso Λ (Compactification.ofIsOpenImmersion j)).inv.app M ≫
        (rightDerivedLowerStarIdNatIso Λ X).hom.app
          (D((j)_!open[ModuleCat.{u + 1} Λ]).obj M) := by
  rw [rightDerivedLowerStarIdNatIso_eq]
  simp only [rightDerivedLowerShriekIsoOfIsOpenImmersion, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app]
  congr 1
  erw [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Category.comp_id, Iso.trans_hom, NatTrans.comp_app, Iso.trans_hom, NatTrans.comp_app]
  rfl

/-- **Compact-support base change along open immersions is the base change of the extension by
zero**: for a cartesian square `g' ≫ j = j' ≫ g` of quasi-compact open immersions `j`, `j'`, the
identifications `Rj_! ≅ D(j_!)` and `Rj'_! ≅ D(j'_!)` carry `Ex_! : Lg^* Rj_! ⟶ Rj'_! Lg'^*` to
the inverse of the base change isomorphism `Lg'^* ⋙ D(j'_!) ≅ D(j_!) ⋙ Lg^*`. -/
theorem rightDerivedLowerShriekBaseChangeMap_app_comp_isoOfIsOpenImmersion {g' : U' ⟶ U}
    {j' : U' ⟶ X'} {j : U ⟶ X} {g : X' ⟶ X} [IsOpenImmersion j] [QuasiCompact j]
    [HasCompactification j] [IsOpenImmersion j'] [QuasiCompact j'] [HasCompactification j']
    (sq : IsPullback g' j' j g)
    (M : _root_.DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekBaseChangeMap Λ sq).app M ≫
        (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j').hom.app
          (L((g')^*[ModuleCat.{u + 1} Λ]).obj M) =
      L((g)^*[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).hom.app M) ≫
        (derivedOpenImmersionLowerShriekBaseChangeIso (ModuleCat.{u + 1} Λ) sq).inv.app M := by
  let := line_has_properExchange Λ
  let c := Compactification.ofIsOpenImmersion j
  let c' := Compactification.ofIsOpenImmersion j'
  let ch := HasCompactification.compactification j
  have hp : IsPullback g c'.g c.g g :=
    (IsPullback.of_vert_isIso ⟨by simp⟩ : IsPullback g (𝟙 X') (𝟙 X) g)
  -- the canonical exchange map of the formalism is `Ex_!`
  have hE : (lineFormalism Λ).lowerShriekBaseChange sq =
      rightDerivedLowerShriekBaseChangeMap Λ sq := by
    have hx := line_shriek_exchange Λ ch (ch.ofIsPullback sq) (pullback.fst ch.g g)
      (ch.isPullback_i_ofIsPullback sq) (ch.isPullback_g_ofIsPullback sq).flip
    simp only [CompactSupportFormalism.lowerShriekBaseChange, TwoSquare.whiskerBottom,
      CompactSupportFormalism.shriekBaseChangeOfIsPullback, line_comparison,
      rightDerivedLowerShriekBaseChangeMap,
      rightDerivedLowerShriekOfCompactificationBaseChangeMap_eq, rightDerivedLowerShriekIso]
    erw [hx]
    rfl
  -- independence of the compactifications
  have hI : (lineFormalism Λ).lowerShriekBaseChange sq =
      (((lineFormalism Λ).shriekBaseChange c c' g sq hp).whiskerTop
        ((lineFormalism Λ).shriekIso c ch).inv).whiskerBottom
        ((lineFormalism Λ).shriekIso c' (HasCompactification.compactification j')).hom := by
    rw [(lineFormalism Λ).lowerShriekBaseChange_eq sq c, ← Iso.symm_hom,
      (lineFormalism Λ).shriekIso_symm]
    simp only [TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
      shriekBaseChange_arbitrary (lineFormalism Λ) sq c c' g sq hp]
    rw [← (lineFormalism Λ).shriekIso_trans (c.ofIsPullback sq) c'
      (HasCompactification.compactification j')]
    ext K
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Category.assoc]
    rfl
  have hx := line_shriek_exchange Λ c c' g sq hp
  have h := congr_app (hE.symm.trans hI) M
  simp only [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, line_comparison] at h
  rw [hx] at h
  have h' : (rightDerivedLowerShriekBaseChangeMap Λ sq).app M =
      L((g)^*[ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekIso Λ c).inv.app M) ≫
        (rightDerivedLowerShriekOfCompactificationBaseChangeMap' (ModuleCat.{u + 1} Λ) c c' g sq
          hp.toCommSq).app M ≫
        (rightDerivedLowerShriekIso Λ c').hom.app (L((g')^*[ModuleCat.{u + 1} Λ]).obj M) :=
    h.trans (Category.assoc _ _ _)
  rw [rightDerivedLowerShriekOfCompactificationBaseChangeMap'_app (ModuleCat.{u + 1} Λ) c c' g sq
    hp.toCommSq M] at h'
  have hb : (derivedBaseChangeMap (ModuleCat.{u + 1} Λ) hp.toCommSq).app
      (D((j)_!open[ModuleCat.{u + 1} Λ]).obj M) = _ :=
    derivedBaseChangeMap_id_app Λ g hp.toCommSq _
  dsimp only [c, c', Compactification.ofIsOpenImmersion] at h'
  erw [hb] at h'
  rw [rightDerivedLowerShriekIsoOfIsOpenImmersion_hom_app,
    rightDerivedLowerShriekIsoOfIsOpenImmersion_hom_app, h']
  have key : L((g)^*[ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekIso Λ c).inv.app M) ≫
      (((L((g)^*[ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerStarIdNatIso Λ X).hom.app
          (D((j)_!open[ModuleCat.{u + 1} Λ]).obj M)) ≫
        (rightDerivedLowerStarIdNatIso Λ X').inv.app
          (L((g)^*[ModuleCat.{u + 1} Λ]).obj (D((j)_!open[ModuleCat.{u + 1} Λ]).obj M))) ≫
        R((𝟙 X')_*[ModuleCat.{u + 1} Λ]).map
          ((derivedOpenImmersionLowerShriekBaseChangeIso (ModuleCat.{u + 1} Λ) sq).inv.app M)) ≫
        (rightDerivedLowerShriekIso Λ c').hom.app (L((g')^*[ModuleCat.{u + 1} Λ]).obj M)) ≫
      (rightDerivedLowerShriekIso Λ c').inv.app (L((g')^*[ModuleCat.{u + 1} Λ]).obj M) ≫
        (rightDerivedLowerStarIdNatIso Λ X').hom.app
          (D((j')_!open[ModuleCat.{u + 1} Λ]).obj (L((g')^*[ModuleCat.{u + 1} Λ]).obj M)) =
      L((g)^*[ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekIso Λ c).inv.app M ≫
          (rightDerivedLowerStarIdNatIso Λ X).hom.app (D((j)_!open[ModuleCat.{u + 1} Λ]).obj M)) ≫
        (derivedOpenImmersionLowerShriekBaseChangeIso (ModuleCat.{u + 1} Λ) sq).inv.app M := by
    have hn := (rightDerivedLowerStarIdNatIso Λ X').hom.naturality
      ((derivedOpenImmersionLowerShriekBaseChangeIso (ModuleCat.{u + 1} Λ) sq).inv.app M)
    simp only [Functor.id_map] at hn
    simp only [Category.assoc]
    erw [Category.assoc, Iso.hom_inv_id_app_assoc]
    have := map_comp_map_comp_inv_comp_eq L((g)^*[ModuleCat.{u + 1} Λ])
      ((rightDerivedLowerShriekIso Λ c).inv.app M)
      ((rightDerivedLowerStarIdNatIso Λ X).hom.app (D((j)_!open[ModuleCat.{u + 1} Λ]).obj M))
      ((rightDerivedLowerStarIdNatIso Λ X').app
        (L((g)^*[ModuleCat.{u + 1} Λ]).obj (D((j)_!open[ModuleCat.{u + 1} Λ]).obj M)))
      (R((𝟙 X')_*[ModuleCat.{u + 1} Λ]).map
        ((derivedOpenImmersionLowerShriekBaseChangeIso (ModuleCat.{u + 1} Λ) sq).inv.app M))
      ((rightDerivedLowerStarIdNatIso Λ X').hom.app
        (D((j')_!open[ModuleCat.{u + 1} Λ]).obj (L((g')^*[ModuleCat.{u + 1} Λ]).obj M)))
      ((derivedOpenImmersionLowerShriekBaseChangeIso (ModuleCat.{u + 1} Λ) sq).inv.app M) hn
    rwa [Iso.app_inv] at this
  erw [Category.assoc]
  exact key

/-- Naturality of the open counit `Rj_! Lj^* K ⟶ K` in `K`. -/
@[reassoc]
lemma lowerShriekOpenCounit_naturality (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    [HasCompactification j]
    {K₁ K₂ : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : K₁ ⟶ K₂) :
    (R(j)_![ModuleCat.{u + 1} Λ]).map (L((j)^*[ModuleCat.{u + 1} Λ]).map φ) ≫
        lowerShriekOpenCounit Λ j K₂ =
      lowerShriekOpenCounit Λ j K₁ ≫ φ := by
  simp only [lowerShriekOpenCounit, Category.assoc]
  rw [NatTrans.naturality_assoc]
  exact congrArg (_ ≫ ·)
    ((openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ)
      j).counit_naturality φ)

/-- **The open counit commutes with base change**: for a cartesian square `g' ≫ j = j' ≫ g` of
quasi-compact open immersions `j`, `j'`, the pullback `Lg^*` of the counit
`Rj_! Lj^* T ⟶ T` is compact-support base change, followed by the square isomorphism
`Lg'^* Lj^* ≅ Lj'^* Lg^*` and the counit `Rj'_! Lj'^* Lg^* T ⟶ Lg^* T`. -/
theorem leftDerivedUpperStar_map_lowerShriekOpenCounit {g' : U' ⟶ U}
    {j' : U' ⟶ X'} {j : U ⟶ X} {g : X' ⟶ X} [IsOpenImmersion j] [QuasiCompact j]
    [HasCompactification j] [IsOpenImmersion j'] [QuasiCompact j'] [HasCompactification j']
    (sq : IsPullback g' j' j g)
    (T : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    L((g)^*[ModuleCat.{u + 1} Λ]).map (lowerShriekOpenCounit Λ j T) =
      CategoryStruct.comp
        (Y := (R(j')_![ModuleCat.{u + 1} Λ]).obj (L((g')^*[ModuleCat.{u + 1} Λ]).obj
          (L((j)^*[ModuleCat.{u + 1} Λ]).obj T)))
        ((rightDerivedLowerShriekBaseChangeMap Λ sq).app (L((j)^*[ModuleCat.{u + 1} Λ]).obj T)) (
        (R(j')_![ModuleCat.{u + 1} Λ]).map
          ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.toCommSq).inv.app T :
            L((g')^*[ModuleCat.{u + 1} Λ]).obj (L((j)^*[ModuleCat.{u + 1} Λ]).obj T) ⟶
              L((j')^*[ModuleCat.{u + 1} Λ]).obj (L((g)^*[ModuleCat.{u + 1} Λ]).obj T)) ≫
        lowerShriekOpenCounit Λ j' (L((g)^*[ModuleCat.{u + 1} Λ]).obj T)) := by
  have hc : L((g)^*[ModuleCat.{u + 1} Λ]).map
      ((openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
        T) =
      (derivedOpenImmersionLowerShriekBaseChangeIso _ sq).inv.app
          (L((j)^*[ModuleCat.{u + 1} Λ]).obj T) ≫
        D((j')_!open[ModuleCat.{u + 1} Λ]).map
          ((derivedSquareUpperStarIso _ sq.toCommSq).inv.app T) ≫
        (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j').counit.app
          (L((g)^*[ModuleCat.{u + 1} Λ]).obj T) :=
    leftDerivedUpperStar_map_counit_derivedOpenImmersionLowerShriek Λ sq T
  have hi := rightDerivedLowerShriekBaseChangeMap_app_comp_isoOfIsOpenImmersion Λ sq
    (L((j)^*[ModuleCat.{u + 1} Λ]).obj T)
  have hn := (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j').hom.naturality
    ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.toCommSq).inv.app T)
  simp only [lowerShriekOpenCounit, Functor.map_comp, hc]
  rw [reassoc_of% hn, reassoc_of% hi]

end OpenImmersion

section FrobeniusComparison


variable {X X' Y : Scheme.{u}}

/-- **Compact-support base change along an isomorphism is the pullback**: for a cartesian
square `r ≫ f' = f ≫ 𝟙` with `r` an isomorphism, `Ex_! : L(𝟙)^* Rf'_! ⟶ Rf_! Lr^*` is, through
`L(𝟙)^* ≅ 𝟭`, the pullback `r^♯ : Rf'_! ⟶ Rf_! Lr^*` along `r`. -/
lemma rightDerivedLowerShriekBaseChangeMap_app_eq_lowerShriekPullbackOfComp {r : X ⟶ X'}
    {f : X ⟶ Y} {f' : X' ⟶ Y} [IsIso r] [HasCompactification f] [QuasiCompact f]
    [HasCompactification f'] [QuasiCompact f'] (rsq : IsPullback r f f' (𝟙 Y))
    (hrf : r ≫ f' = f)
    (M : _root_.DerivedCategory (Sheaf X'.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekBaseChangeMap Λ rsq).app M =
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) Y).hom.app
          ((R(f')_![ModuleCat.{u + 1} Λ]).obj M) ≫
        (lowerShriekPullbackOfComp Λ r hrf).app M := by
  have : HasCompactification (f ≫ 𝟙 Y) := .of_eq (Category.comp_id f).symm
  have : QuasiCompact (f ≫ 𝟙 Y) := by
    rw [Category.comp_id]
    infer_instance
  have : HasCompactification (f' ≫ 𝟙 Y) := .of_eq (Category.comp_id f').symm
  have : QuasiCompact (f' ≫ 𝟙 Y) := by
    rw [Category.comp_id]
    infer_instance
  have : HasCompactification (r ≫ f') := .of_eq hrf.symm
  have : QuasiCompact (r ≫ f') := by
    rw [hrf]
    infer_instance
  have sq' : IsPullback r (f ≫ 𝟙 Y) (f' ≫ 𝟙 Y) (𝟙 Y) := by
    simpa only [Category.comp_id] using rsq
  have h₁ := rightDerivedLowerShriekBaseChangeMap_app_eq_of_isIso_top Λ rsq sq' M
  have h₂ := rightDerivedLowerShriekBaseChangeMap_app_congr Λ (Category.comp_id f')
    (Category.comp_id f) sq' rsq M
  rw [lowerShriekPullbackOfComp_app,
    ← cancel_epi (L((𝟙 Y)^*[ModuleCat.{u + 1} Λ]).map
      ((rightDerivedLowerShriekCongrIso Λ (Category.comp_id f')).hom.app M)), ← h₂,
    ← cancel_epi (L((𝟙 Y)^*[ModuleCat.{u + 1} Λ]).map
      ((rightDerivedLowerShriekCongrIso Λ (Category.comp_id f')).inv.app M)),
    reassoc_of% h₁, ← Functor.map_comp_assoc L((𝟙 Y)^*[ModuleCat.{u + 1} Λ]), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id,
    Category.id_comp]
  simp only [rightDerivedLowerShriekCongrIso_hom_app_trans]

omit [Finite Λ] in
/-- The composite `Lb^* ⋙ La^* ≅ L(c)^* ≅ Lb'^* ⋙ La'^*` of two composition isomorphisms does not
depend on the common composite `c`. -/
@[reassoc]
lemma leftDerivedUpperStarComp_inv_app_hom_app_congr {S T T' Z : Scheme.{u}} {a : S ⟶ T}
    {b : T ⟶ Z} {a' : S ⟶ T'} {b' : T' ⟶ Z} {c₁ c₂ : S ⟶ Z} (e : c₁ = c₂) (h₁ : c₁ = a ≫ b)
    (h₁' : c₁ = a' ≫ b') (h₂ : c₂ = a ≫ b) (h₂' : c₂ = a' ≫ b')
    (K : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp _ a b c₁ h₁).inv.app K ≫
        (leftDerivedUpperStarComp _ a' b' c₁ h₁').hom.app K =
      (leftDerivedUpperStarComp _ a b c₂ h₂).inv.app K ≫
        (leftDerivedUpperStarComp _ a' b' c₂ h₂').hom.app K := by
  subst e
  rfl

end FrobeniusComparison

section OpenCounit

variable {U U' X : Scheme.{u}}

/-- **The open counit along an isomorphism**: for quasi-compact open immersions `j = r ≫ f'`
with `r` an isomorphism, the counit `Rf'_! Lf'^* N ⟶ N` is the pullback
`r^♯ : Rf'_! ⟶ Rj_! Lr^*` followed by `Lr^* Lf'^* ≅ Lj^*` and the counit
`Rj_! Lj^* N ⟶ N`. -/
lemma lowerShriekOpenCounit_eq_lowerShriekPullbackOfComp {r : U ⟶ U'} {j : U ⟶ X}
    {f' : U' ⟶ X} [IsIso r] [IsOpenImmersion j] [QuasiCompact j] [HasCompactification j]
    [IsOpenImmersion f'] [QuasiCompact f'] [HasCompactification f'] (hrf : r ≫ f' = j)
    (N : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    lowerShriekOpenCounit Λ f' N =
      (lowerShriekPullbackOfComp Λ r hrf).app (L((f')^*[ModuleCat.{u + 1} Λ]).obj N) ≫
        (R(j)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarComp _ r f' j hrf.symm).inv.app N) ≫
        lowerShriekOpenCounit Λ j N := by
  have rsq : IsPullback r j f' (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by rw [hrf, Category.comp_id]⟩
  have h₁ := leftDerivedUpperStar_map_lowerShriekOpenCounit Λ rsq N
  rw [rightDerivedLowerShriekBaseChangeMap_app_eq_lowerShriekPullbackOfComp Λ rsq hrf] at h₁
  have hn := (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.naturality
    (lowerShriekOpenCounit Λ f' N)
  simp only [Functor.id_map] at hn
  have hs : (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) rsq.toCommSq).inv.app N ≫
      L((j)^*[ModuleCat.{u + 1} Λ]).map ((leftDerivedUpperStarId _ X).hom.app N) =
      (leftDerivedUpperStarComp _ r f' j hrf.symm).inv.app N := by
    simp only [derivedSquareUpperStarIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
      Category.assoc]
    rw [leftDerivedUpperStarComp_inv_app_hom_app_congr_assoc Λ hrf rfl rsq.w hrf.symm
      (Category.comp_id j).symm, leftDerivedUpperStarComp_id_right_hom_app, Category.comp_id]
  rw [← cancel_epi ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app
    ((R(f')_![ModuleCat.{u + 1} Λ]).obj (L((f')^*[ModuleCat.{u + 1} Λ]).obj N))), ← hn, h₁]
  simp only [Category.assoc]
  rw [← lowerShriekOpenCounit_naturality Λ j ((leftDerivedUpperStarId _ X).hom.app N),
    ← Functor.map_comp_assoc, hs]
  rfl

/-- `AlgebraicGeometry.Etale.lowerShriekOpenCounit_eq_lowerShriekPullbackOfComp`, transposed:
for `φ : M ⟶ Lf'^* N`, the adjoint `Rf'_! M ⟶ N` of `φ` is `r^♯` followed by `Rj_!` of
`Lr^* φ` and `Lr^* Lf'^* ≅ Lj^*`, and by the counit of `j`. -/
@[reassoc]
lemma map_comp_lowerShriekOpenCounit_eq {r : U ⟶ U'} {j : U ⟶ X} {f' : U' ⟶ X} [IsIso r]
    [IsOpenImmersion j] [QuasiCompact j] [HasCompactification j] [IsOpenImmersion f']
    [QuasiCompact f'] [HasCompactification f'] (hrf : r ≫ f' = j)
    {N : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {M : _root_.DerivedCategory (Sheaf U'.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : M ⟶ L((f')^*[ModuleCat.{u + 1} Λ]).obj N) :
    (R(f')_![ModuleCat.{u + 1} Λ]).map φ ≫ lowerShriekOpenCounit Λ f' N =
      (lowerShriekPullbackOfComp Λ r hrf).app M ≫
        (R(j)_![ModuleCat.{u + 1} Λ]).map (L((r)^*[ModuleCat.{u + 1} Λ]).map φ ≫
          (leftDerivedUpperStarComp _ r f' j hrf.symm).inv.app N) ≫
        lowerShriekOpenCounit Λ j N := by
  rw [lowerShriekOpenCounit_eq_lowerShriekPullbackOfComp Λ hrf N,
    reassoc_of% ((lowerShriekPullbackOfComp Λ r hrf).naturality φ),
    Functor.map_comp_assoc]

omit [Finite Λ] in
/-- The coherence of the composition isomorphisms of the derived pullbacks relating the square
isomorphism of `p ≫ j = f' ≫ g_X`, pulled back along `r`, to the restriction of a
correspondence along `j`, for `r ≫ p = g_U` and `r ≫ f' = j`. -/
lemma leftDerivedUpperStarComp_coherence_upperStarRestrict {U U' X : Scheme.{u}} {gU : U ⟶ U}
    {gX : X ⟶ X} {j : U ⟶ X} {p : U' ⟶ U} {f' : U' ⟶ X} (w : CommSq p f' j gX) (r : U ⟶ U')
    (hrp : r ≫ p = gU) (hrf : r ≫ f' = j) (hG : j ≫ gX = gU ≫ j)
    {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((gX)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (L((r)^*[ModuleCat.{u + 1} Λ]).map
        ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) w).inv.app K :
          L((p)^*[ModuleCat.{u + 1} Λ]).obj (L((j)^*[ModuleCat.{u + 1} Λ]).obj K) ⟶
            L((f')^*[ModuleCat.{u + 1} Λ]).obj (L((gX)^*[ModuleCat.{u + 1} Λ]).obj K)) ≫
      (leftDerivedUpperStarComp _ r f' j hrf.symm).inv.app
        (L((gX)^*[ModuleCat.{u + 1} Λ]).obj K)) ≫ L((j)^*[ModuleCat.{u + 1} Λ]).map ψ =
      (leftDerivedUpperStarComp _ r p gU hrp.symm).inv.app (L((j)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
        upperStarRestrict j hG ψ := by
  rw [upperStarRestrict_eq j hG ψ (gU ≫ j) hG.symm rfl]
  simp only [derivedSquareUpperStarIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app]
  rw [Functor.map_comp (L((r)^*[ModuleCat.{u + 1} Λ]))]
  simp only [Category.assoc]
  rw [map_leftDerivedUpperStarComp_hom_app_leftDerivedUpperStarComp_inv_app_assoc
      (ModuleCat.{u + 1} Λ) r f' gX j (p ≫ j) (gU ≫ j) hrf.symm w.w hG.symm,
    map_leftDerivedUpperStarComp_inv_app_leftDerivedUpperStarComp_inv_app_assoc
      (ModuleCat.{u + 1} Λ) r p j gU (p ≫ j) (gU ≫ j) hrp.symm rfl rfl]

/-- `AlgebraicGeometry.Etale.lowerShriekFrobeniusComparison_hom_app`, restated. -/
lemma lowerShriekFrobeniusComparison_hom_app' {X X' Y : Scheme.{u}} {ΦX : X ⟶ X} {ΦY : Y ⟶ Y}
    {f : X ⟶ Y} {p : X' ⟶ X} {f' : X' ⟶ Y} [HasCompactification f] [QuasiCompact f]
    [HasCompactification f'] [QuasiCompact f'] (sq : IsPullback p f' f ΦY) (r : X ⟶ X')
    [IsProper r] [IsUniversalHomeomorphism r] (hrp : r ≫ p = ΦX) (hrf : r ≫ f' = f)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (lowerShriekFrobeniusComparison Λ sq r hrp hrf).hom.app K =
      CategoryStruct.comp
        (Y := (R(f')_![ModuleCat.{u + 1} Λ]).obj ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K))
        ((rightDerivedLowerShriekBaseChangeMap Λ sq).app K)
        (CategoryStruct.comp
          (X := (R(f')_![ModuleCat.{u + 1} Λ]).obj ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K))
          (Y := (R(f)_![ModuleCat.{u + 1} Λ]).obj ((L((r)^*[ModuleCat.{u + 1} Λ])).obj
              ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K)))
          ((lowerShriekPullbackOfComp Λ r hrf).app ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K))
          ((R(f)_![ModuleCat.{u + 1} Λ]).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r p ΦX hrp.symm).inv.app K))) :=
  lowerShriekFrobeniusComparison_hom_app Λ sq r hrp hrf K

/-- **The open counit intertwines a correspondence with the pushforward of its restriction**,
for an arbitrary cartesian square `p ≫ j = f' ≫ g_X` and an invertible relative Frobenius
`r : U ⟶ U'` with `r ≫ p = g_U` and `r ≫ f' = j`. -/
theorem leftDerivedUpperStar_map_lowerShriekOpenCounit_comp {gU : U ⟶ U} {gX : X ⟶ X}
    {j : U ⟶ X} {p : U' ⟶ U} {f' : U' ⟶ X} [IsOpenImmersion j] [QuasiCompact j]
    [HasCompactification j] [IsOpenImmersion f'] [QuasiCompact f'] [HasCompactification f']
    (sq : IsPullback p f' j gX) (r : U ⟶ U') [IsProper r] [IsUniversalHomeomorphism r] [IsIso r]
    (hrp : r ≫ p = gU) (hrf : r ≫ f' = j) (hG : j ≫ gX = gU ≫ j)
    {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((gX)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    L((gX)^*[ModuleCat.{u + 1} Λ]).map (lowerShriekOpenCounit Λ j K) ≫ ψ =
      CategoryStruct.comp (X := L((gX)^*[ModuleCat.{u + 1} Λ]).obj
          ((R(j)_![ModuleCat.{u + 1} Λ]).obj (L((j)^*[ModuleCat.{u + 1} Λ]).obj K)))
        ((lowerShriekFrobeniusComparison Λ sq r hrp hrf).hom.app
          (L((j)^*[ModuleCat.{u + 1} Λ]).obj K))
        ((R(j)_![ModuleCat.{u + 1} Λ]).map (upperStarRestrict j hG ψ) ≫
          lowerShriekOpenCounit Λ j K) := by
  rw [lowerShriekFrobeniusComparison_hom_app',
    leftDerivedUpperStar_map_lowerShriekOpenCounit Λ sq K]
  simp only [Category.assoc]
  rw [map_comp_lowerShriekOpenCounit_eq_assoc Λ hrf
      (M := L((p)^*[ModuleCat.{u + 1} Λ]).obj (L((j)^*[ModuleCat.{u + 1} Λ]).obj K)),
    ← lowerShriekOpenCounit_naturality Λ j ψ,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  rewrite [leftDerivedUpperStarComp_coherence_upperStarRestrict Λ sq.toCommSq r hrp hrf hG ψ]
  heq_congr

/-- `AlgebraicGeometry.Etale.leftDerivedUpperStar_map_lowerShriekOpenCounit_comp` for
endomorphisms `g_U'`, `g_X'` equal to `g_U`, `g_X`, through the identifications
`Lg_U'^* = Lg_U^*` and `Lg_X'^* = Lg_X^*`. -/
theorem leftDerivedUpperStar_map_lowerShriekOpenCounit_comp_of_eq {gU gX : _} {gU' : U ⟶ U}
    {gX' : X ⟶ X} {j : U ⟶ X} {p : U' ⟶ U} {f' : U' ⟶ X} [IsOpenImmersion j] [QuasiCompact j]
    [HasCompactification j] [IsOpenImmersion f'] [QuasiCompact f'] [HasCompactification f']
    (eU : gU' = gU) (eX : gX' = gX) (sq : IsPullback p f' j gX') (r : U ⟶ U') [IsProper r]
    [IsUniversalHomeomorphism r] [IsIso r] (hrp : r ≫ p = gU') (hrf : r ≫ f' = j)
    (hG : j ≫ gX = gU ≫ j)
    {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((gX)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    L((gX)^*[ModuleCat.{u + 1} Λ]).map (lowerShriekOpenCounit Λ j K) ≫ ψ =
      (eqToHom (congrArg (fun g ↦ L((g)^*[ModuleCat.{u + 1} Λ]).obj
          ((R(j)_![ModuleCat.{u + 1} Λ]).obj (L((j)^*[ModuleCat.{u + 1} Λ]).obj K))) eX.symm) ≫
        (lowerShriekFrobeniusComparison Λ sq r hrp hrf).hom.app
          (L((j)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
        (R(j)_![ModuleCat.{u + 1} Λ]).map
          (eqToHom (congrArg (fun g ↦ L((g)^*[ModuleCat.{u + 1} Λ]).obj
            (L((j)^*[ModuleCat.{u + 1} Λ]).obj K)) eU) ≫ upperStarRestrict j hG ψ)) ≫
        lowerShriekOpenCounit Λ j K := by
  subst eU eX
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  exact leftDerivedUpperStar_map_lowerShriekOpenCounit_comp Λ sq r hrp hrf hG ψ

end OpenCounit

variable {Ω : Type u} [Field Ω] {U X : Over (Spec (.of Ω))}
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (ΦU : U ⟶ U) (ΦX : X ⟶ X) [IsFinite ΦU.left] [IsUniversalHomeomorphism ΦU.left]
  [IsFinite ΦX.left] [IsUniversalHomeomorphism ΦX.left]

attribute [local instance] HasCompactification.of_over

omit [LocallyOfFiniteType X.hom] in
/-- **The open counit intertwines a correspondence with the pushforward of its restriction**: for
a quasi-compact open immersion `j : U ⟶ X` with `Φ_U ≫ j = j ≫ Φ_X` and a correspondence
`ψ : LΦ_X^* K ⟶ K`, the counit `Rj_! Lj^* K ⟶ K` is compatible with the pushforward
`ψ'_U = Rj_! ψ_{|U} ∘ θ_{j,1}` of the restriction `ψ_{|U}` of `ψ` and with `ψ`. -/
theorem lowerShriekOpenCounit_comp_eq {j : U ⟶ X} (hj : ΦU ≫ j = j ≫ ΦX)
    [IsOpenImmersion j.left] [QuasiCompact j.left]
    {K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).map (lowerShriekOpenCounit Λ j.left K) ≫ ψ =
      lowerShriekFrobeniusCorrespondence Λ ΦU ΦX hj
          (upperStarRestrict _ (congrArg CommaMorphism.left hj).symm ψ) ≫
        lowerShriekOpenCounit Λ j.left K := by
  -- the relative Frobenius `U ⟶ X ×_{Φ_X, X, j} U` is an open immersion onto the base change
  -- of `j`, and a homeomorphism, hence an isomorphism
  have hrf := relativeFrobenius_fst j.left (iterateHom ΦU.left 1) (iterateHom ΦX.left 1)
    (iterateHom_left_comp_left ΦU ΦX hj 1)
  have : IsOpenImmersion (relativeFrobenius j.left (iterateHom ΦU.left 1) (iterateHom ΦX.left 1)
      (iterateHom_left_comp_left ΦU ΦX hj 1) ≫ pullback.fst (iterateHom ΦX.left 1) j.left) := by
    rw [hrf]
    infer_instance
  have := IsOpenImmersion.of_comp (relativeFrobenius j.left (iterateHom ΦU.left 1)
    (iterateHom ΦX.left 1) (iterateHom_left_comp_left ΦU ΦX hj 1))
    (pullback.fst (iterateHom ΦX.left 1) j.left)
  have : Epi (relativeFrobenius j.left (iterateHom ΦU.left 1) (iterateHom ΦX.left 1)
      (iterateHom_left_comp_left ΦU ΦX hj 1)).base :=
    (TopCat.epi_iff_surjective _).2 (IsUniversalHomeomorphism.homeomorph _).surjective
  have := IsOpenImmersion.isIso (relativeFrobenius j.left (iterateHom ΦU.left 1)
    (iterateHom ΦX.left 1) (iterateHom_left_comp_left ΦU ΦX hj 1))
  rw [lowerShriekFrobeniusCorrespondence, lowerShriekFrobeniusComparisonIterate]
  transport_exact leftDerivedUpperStar_map_lowerShriekOpenCounit_comp_of_eq Λ
    (iterateHom_one ΦU.left) (iterateHom_one ΦX.left)
    (IsPullback.of_hasPullback (iterateHom ΦX.left 1) j.left).flip
    (relativeFrobenius j.left (iterateHom ΦU.left 1) (iterateHom ΦX.left 1)
      (iterateHom_left_comp_left ΦU ΦX hj 1))
    (relativeFrobenius_snd ..) (relativeFrobenius_fst ..) (congrArg CommaMorphism.left hj).symm ψ

end AlgebraicGeometry.Etale
