/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.OpenFactorCoherence.OpenFactorCoherenceData
public import WeilConjectures.SixFunctors.OpenExchangeRoos.OpenExchangeRoosRestriction
public import WeilConjectures.SixFunctors.OpenFactorCoherence.OpenFactorProjectionRealization
public import WeilConjectures.SixFunctors.OpenRoos.OpenRoosUnitAdjunction
import all WeilConjectures.SixFunctors.IntegralSystemRealization.Ringed.IntegralRingedOpenBaseChange
public import WeilConjectures.SixFunctors.IntegralSystemRealization.Ringed.IntegralRingedPullCompletion

/-! # Open-factor data in the fixed coefficient presentation

The strict completed exchange of an open-immersion square and its restricted unit square,
transported to the fixed coefficient presentation (`openFactorExchangeRealization`).

## Main statements

* `OpenFactorCoherence.beta_unit`: the completed exchange `beta` restricts, along the
  ordinary-to-completed pullback units, to the ordinary exchange.
* `OpenFactorCoherence.OrdinaryExchange.restriction_comm`: the ordinary exchange is compatible
  with the open restriction isomorphisms.
* `OpenFactorCoherence.openFactorExchangeRealization`.

## Implementation details

The ordinary exchange is the inverse of the reverse open base-change mate `exchangeMate`,
which is invertible by the private lemmas behind
`IntegralSystemRealization.integralRingedOpenMate_isIso`. The mate is rebuilt here rather than
reused, because comparing the two presentations of the same objects (the two files see
different instance paths) times out in the kernel. The restriction `r` of the completed
exchange is assembled from the completion comparisons of the two pullbacks, the commutation
`completion_star_iso` of quotient completion with open restriction, and the ordinary square
`theta`. The compatibility of `r` with `beta` and the injectivity clause both come from the
reflector property of the quotient completion unit (`OpenRoos.ReflectorAssertions`): maps
out of a completion into an intrinsically complete object are determined by their
restriction along the unit. The Roos presentation `OpenExchangeRoos.Assertion` is not needed.

## References

* Bhatt--Scholze, *The pro-étale topology for schemes*, 3.4.10, 6.5.5, 6.5.8
* Stacks Project, Tags 099N, 09BN, 0GL1, 0D6D
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [-instance] WeilConjectures.IntegralOnSlice.abSheafify
attribute [-instance] WeilConjectures.IntegralOnSlice.abLocallyBijective
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures.PurCompactSupport
namespace WeilConjectures.OpenFactorCoherence
variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- Along the ordinary-to-completed pullback units, the completed exchange `beta` restricts to
the ordinary exchange. -/
theorem beta_unit {U' U X' X : Scheme.{u}} {a : U' ⟶ U}
    {j' : U' ⟶ X'} {j : U ⟶ X} {h : X' ⟶ X}
    [IsOpenImmersion j] [IsOpenImmersion j']
    {sq : OpenImmersionSquare a j' j h} (b : OrdinaryExchange l E sq)
    (oh : Pull l E h) (oa : Pull l E a) (oj' : Open l E j') (K : D l E U) :
    (oh.unit l E).app ((J l E j).obj K) ≫ beta l E b oh oa oj' K =
      b.comparison.hom.app K ≫ (J l E j').map ((oa.unit l E).app K) := by
  simp only [Pull.unit, beta, NatTrans.comp_app, Functor.whiskerLeft_app,
    Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← (eta l E X').naturality_assoc]
  simpa only [Functor.id_map, Functor.comp_obj, Functor.map_comp, Category.assoc] using
    congrArg (fun f ↦ b.comparison.hom.app K ≫ f ≫
      (J l E j').map (oa.comparison.hom.app K))
      (oj'.unit_commutes ((star l E a).obj K))

/-- The ordinary exchange is compatible with the open restriction isomorphisms. -/
theorem OrdinaryExchange.restriction_comm {U' U X' X : Scheme.{u}} {a : U' ⟶ U}
    {j' : U' ⟶ X'} {j : U ⟶ X} {h : X' ⟶ X}
    [IsOpenImmersion j] [IsOpenImmersion j']
    {sq : OpenImmersionSquare a j' j h} (b : OrdinaryExchange l E sq)
    (od : Open l E j) (od' : Open l E j') (K : D l E U) :
    (star l E j').map (b.comparison.hom.app K) ≫
        od'.restrictionIso.hom.app ((star l E a).obj K) =
      (theta l E sq).hom.app ((J l E j).obj K) ≫
        (star l E a).map (od.restrictionIso.hom.app K) := by
  have hu := b.inverse K
  rw [Adjunction.homEquiv_unit] at hu
  have h1 : (openDerivedAdjunction (completed l E) j).unit.app K =
      od.restrictionIso.inv.app K :=
    (Iso.comp_hom_eq_id (od.restrictionIso.app K)).mp (od.section_unit K)
  have h2 : (openDerivedAdjunction (completed l E) j').unit.app ((star l E a).obj K) =
      od'.restrictionIso.inv.app ((star l E a).obj K) :=
    (Iso.comp_hom_eq_id (od'.restrictionIso.app _)).mp (od'.section_unit _)
  rw [h1, h2] at hu
  exact (Iso.inv_eq_inv ((star l E j').mapIso (b.comparison.app K) ≪≫
    od'.restrictionIso.app ((star l E a).obj K))
    ((theta l E sq).app ((J l E j).obj K) ≪≫
      (star l E a).mapIso (od.restrictionIso.app K))).mp hu


private theorem exchange_of_ordinaryExchange {U' U X' X : Scheme.{u}} {a : U' ⟶ U}
    {j' : U' ⟶ X'} {j : U ⟶ X} {h : X' ⟶ X}
    [IsOpenImmersion j] [IsOpenImmersion j']
    {sq : OpenImmersionSquare a j' j h} (b : OrdinaryExchange l E sq)
    (oh : Pull l E h) (oa : Pull l E a) (od : Open l E j) (od' : Open l E j')
    (ρ : C l E X' ⋙ star l E j' ≅ star l E j' ⋙ C l E U')
    (hρ : ∀ M : D l E X', (star l E j').map ((eta l E X').app M) ≫ ρ.hom.app M =
        (eta l E U').app ((star l E j').obj M))
    (rX' : OpenRoos.ReflectorAssertions l E X') (rU' : OpenRoos.ReflectorAssertions l E U') :
    ∃ (r : integralDerivedPullback.{u, u} l E h ⋙ star l E j' ≅
        star l E j ⋙ integralDerivedPullback.{u, u} l E a),
      (∀ K : D l E X,
        (star l E j').map ((oh.unit l E).app K) ≫ r.hom.app K =
          (theta l E sq).hom.app K ≫ (oa.unit l E).app ((star l E j).obj K)) ∧
      (∀ K : D l E U,
        (star l E j').map (beta l E b oh oa od' K) ≫
            od'.restrictionIso.hom.app ((integralDerivedPullback.{u, u} l E a).obj K) =
          r.hom.app ((J l E j).obj K) ≫
            (integralDerivedPullback.{u, u} l E a).map (od.restrictionIso.hom.app K)) ∧
      (∀ K : D l E U,
        Function.Injective
          (fun v : (integralDerivedPullback.{u, u} l E h).obj
              ((J l E j).obj K) ⟶
              (J l E j').obj ((integralDerivedPullback.{u, u} l E a).obj K) ↦
            (oh.unit l E).app ((J l E j).obj K) ≫ v)) := by
  let r : integralDerivedPullback.{u, u} l E h ⋙ star l E j' ≅
      star l E j ⋙ integralDerivedPullback.{u, u} l E a :=
    Functor.isoWhiskerRight oh.comparison.symm (star l E j') ≪≫
      Functor.isoWhiskerLeft (star l E h) ρ ≪≫
      Functor.isoWhiskerRight (theta l E sq) (C l E U') ≪≫
      Functor.isoWhiskerLeft (star l E j) oa.comparison
  have hint (K : D l E U) :
      OpenRoos.Intrinsic l E U' ((integralDerivedPullback.{u, u} l E a).obj K) := by
    have h0 := (rU'.2.2.2 _).mpr (rU'.1 ((star l E a).obj K))
    exact (rU'.2.2.2 _).mp
      ((NatTrans.isIso_app_iff_of_iso (eta l E U') (oa.comparison.app K)).mp h0)
  have hint' (K : D l E U) : OpenRoos.Intrinsic l E X'
      ((J l E j').obj ((integralDerivedPullback.{u, u} l E a).obj K)) := by
    have h0 : IsIso ((eta l E U').app ((integralDerivedPullback.{u, u} l E a).obj K)) :=
      (rU'.2.2.2 _).mpr (hint K)
    have h1 : IsIso ((J l E j').map
        ((eta l E U').app ((integralDerivedPullback.{u, u} l E a).obj K))) :=
      Functor.map_isIso _ _
    rw [← od'.unit_commutes] at h1
    exact (rX'.2.2.2 _).mp (IsIso.of_isIso_comp_right _ (od'.commutes.hom.app _))
  have hr1 (K : D l E X) :
      (star l E j').map ((oh.unit l E).app K) ≫ r.hom.app K =
        (theta l E sq).hom.app K ≫ (oa.unit l E).app ((star l E j).obj K) := by
    simp only [r, Pull.unit, Iso.trans_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc (star l E j') (oh.comparison.hom.app K), Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp,
      reassoc_of% (hρ ((star l E h).obj K))]
    exact ((eta l E U').naturality_assoc ((theta l E sq).hom.app K) _).symm
  refine ⟨r, hr1, fun K ↦ ?_, fun K v w hvw ↦ ?_⟩
  · have hinj : ∀ {M : D l E X} {T : D l E U'}, OpenRoos.Intrinsic l E U' T →
        ∀ f g : (star l E j').obj ((integralDerivedPullback.{u, u} l E h).obj M) ⟶ T,
        (star l E j').map ((oh.unit l E).app M) ≫ f =
          (star l E j').map ((oh.unit l E).app M) ≫ g → f = g := by
      intro M T hT f g hfg
      have hu : (star l E j').map ((oh.unit l E).app M) =
          (eta l E U').app ((star l E j').obj ((star l E h).obj M)) ≫
            ρ.inv.app ((star l E h).obj M) ≫
              (star l E j').map (oh.comparison.hom.app M) := by
        rw [← hρ, Category.assoc, Iso.hom_inv_id_app_assoc, Pull.unit, NatTrans.comp_app,
          Functor.whiskerLeft_app, Functor.map_comp]
      rw [hu] at hfg
      simp only [Category.assoc] at hfg
      have h1 := (rU'.2.1 ((star l E j').obj ((star l E h).obj M)) T hT).injective hfg
      exact (cancel_epi _).mp ((cancel_epi _).mp h1)
    apply hinj (hint K)
    rw [← Functor.map_comp_assoc, beta_unit, Functor.map_comp, Category.assoc,
      reassoc_of% hr1]
    have e1 := od'.restrictionIso.hom.naturality ((oa.unit l E).app K)
    have e2 := (oa.unit l E).naturality (od.restrictionIso.hom.app K)
    simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at e1 e2
    rw [← e2, e1, reassoc_of% (OrdinaryExchange.restriction_comm l E b od od' K)]
  · have h1 := (rX'.2.1 ((star l E h).obj ((J l E j).obj K)) _ (hint' K)).injective
      (a₁ := oh.comparison.hom.app _ ≫ v) (a₂ := oh.comparison.hom.app _ ≫ w)
      (by simpa only [Pull.unit, NatTrans.comp_app, Functor.whiskerLeft_app,
        Category.assoc] using hvw)
    exact (cancel_epi _).mp h1


/-- The reverse open base-change mate, transposed from the open unit and `theta`. -/
def exchangeMate {U' U X' X : Scheme.{u}} {a : U' ⟶ U} {j' : U' ⟶ X'}
    {j : U ⟶ X} {h : X' ⟶ X} [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare a j' j h) : star l E a ⋙ J l E j' ⟶ J l E j ⋙ star l E h where
  app K := ((openDerivedAdjunction (completed l E) j').homEquiv ((star l E a).obj K)
      ((J l E j ⋙ star l E h).obj K)).symm
    ((star l E a).map ((openDerivedAdjunction (completed l E) j).unit.app K) ≫
      (theta l E sq).inv.app ((J l E j).obj K))
  naturality {K L} f := by
    apply ((openDerivedAdjunction (completed l E) j').homEquiv _ _).injective
    simp only [Functor.comp_map]
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    simp only [Equiv.apply_symm_apply]
    have hn : f ≫ (openDerivedAdjunction (completed l E) j).unit.app L =
        (openDerivedAdjunction (completed l E) j).unit.app K ≫
          (star l E j).map ((J l E j).map f) := by
      simpa only [Functor.id_map, Functor.comp_map] using
        (openDerivedAdjunction (completed l E) j).unit.naturality f
    rw [← Category.assoc, ← (star l E a).map_comp, hn, (star l E a).map_comp]
    simp only [Category.assoc]
    congr 1
    simpa only [Functor.comp_map] using
      (theta l E sq).inv.naturality ((J l E j).map f)

/-- The components of `exchangeMate`. -/
theorem exchangeMate_app {U' U X' X : Scheme.{u}} {a : U' ⟶ U} {j' : U' ⟶ X'}
    {j : U ⟶ X} {h : X' ⟶ X} [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare a j' j h) (K : D l E U) :
    (exchangeMate l E sq).app K = ((openDerivedAdjunction (completed l E) j').homEquiv
      ((star l E a).obj K) ((J l E j ⋙ star l E h).obj K)).symm
      ((star l E a).map ((openDerivedAdjunction (completed l E) j).unit.app K) ≫
        (theta l E sq).inv.app ((J l E j).obj K)) := rfl

/-- For an open-immersion square the reverse open base-change mate is invertible. -/
instance isIso_exchangeMate {U' U X' X : Scheme.{u}} {a : U' ⟶ U} {j' : U' ⟶ X'}
    {j : U ⟶ X} {h : X' ⟶ X} [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare a j' j h) : IsIso (exchangeMate l E sq) := by
  have hpb : IsPullback a j' j h :=
    IsPullback.of_iso_pullback sq.toCommSq sq.isoPullback sq.hom_fst sq.hom_snd
  have : IsIso (openDerivedAdjunction (completed l E) j).unit :=
    IntegralSystemRealization.derivedOpen_unit_isIso l E j
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  have : IsIso ((openDerivedAdjunction (completed l E) j').counit.app
      ((star l E h).obj ((J l E j).obj K))) :=
    IntegralSystemRealization.derivedOpen_pull_counit_isIso l E a j' j h hpb K
  change IsIso (((openDerivedAdjunction (completed l E) j').homEquiv _ _).symm
    ((star l E a).map ((openDerivedAdjunction (completed l E) j).unit.app K) ≫
      (theta l E sq).inv.app ((J l E j).obj K)))
  rw [Adjunction.homEquiv_counit]
  infer_instance

/-- The ordinary exchange of an open-immersion square: the inverse of the open base-change
mate. -/
def ordinaryExchange {U' U X' X : Scheme.{u}} {a : U' ⟶ U} {j' : U' ⟶ X'}
    {j : U ⟶ X} {h : X' ⟶ X} [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare a j' j h) : OrdinaryExchange l E sq where
  comparison := (asIso (exchangeMate l E sq)).symm
  inverse K := by
    rw [Iso.symm_inv, asIso_hom, exchangeMate_app, Equiv.apply_symm_apply]

/-- For an open-immersion square of finite-type schemes over the fixed field, the strict completed
exchange exists together with its restricted unit square: there are normalized pullback
comparisons, an ordinary exchange and a restriction isomorphism `r` compatible with the pullback
units and with `beta`, and precomposition with the horizontal quotient unit is injective on
extensions of constructible objects. -/
theorem openFactorExchange_exists
    (F : FiniteFieldDatum.{u}) (hl : l ≠ F.p)
    (U' U X' X : Over (Spec (.of F.k)))
    [LocallyOfFiniteType U'.hom] [QuasiCompact U'.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (a : U' ⟶ U) (j' : U' ⟶ X') (j : U ⟶ X) (h : X' ⟶ X)
    [IsOpenImmersion j.left] [IsOpenImmersion j'.left]
    (sq : OpenImmersionSquare a.left j'.left j.left h.left)
    (od : Open l E j.left) (od' : Open l E j'.left) :
    ∃ (oh : Pull l E h.left) (oa : Pull l E a.left) (b : OrdinaryExchange l E sq)
      (r : integralDerivedPullback.{u, u} l E h.left ⋙ star l E j'.left ≅
        star l E j.left ⋙ integralDerivedPullback.{u, u} l E a.left),
      (∀ K : D l E X.left,
        (star l E j'.left).map ((oh.unit l E).app K) ≫ r.hom.app K =
          (theta l E sq).hom.app K ≫ (oa.unit l E).app ((star l E j.left).obj K)) ∧
      (∀ K : D l E U.left, sfIntegralConstructible l E U.left K →
        (star l E j'.left).map (beta l E b oh oa od' K) ≫
            od'.restrictionIso.hom.app ((integralDerivedPullback.{u, u} l E a.left).obj K) =
          r.hom.app ((J l E j.left).obj K) ≫
            (integralDerivedPullback.{u, u} l E a.left).map (od.restrictionIso.hom.app K)) ∧
      (∀ K : D l E U.left, sfIntegralConstructible l E U.left K →
        Function.Injective
          (fun v : (integralDerivedPullback.{u, u} l E h.left).obj
              ((J l E j.left).obj K) ⟶
              (J l E j'.left).obj ((integralDerivedPullback.{u, u} l E a.left).obj K) ↦
            (oh.unit l E).app ((J l E j.left).obj K) ≫ v)) := by
  let : U'.left.Over (Spec (.of F.k)) := ⟨U'.hom⟩
  let : X'.left.Over (Spec (.of F.k)) := ⟨X'.hom⟩
  let : j'.left.IsOver (Spec (.of F.k)) := ⟨j'.w⟩
  have : LocallyOfFiniteType (U'.left ↘ Spec (.of F.k)) := by
    change LocallyOfFiniteType U'.hom
    infer_instance
  have : QuasiCompact (U'.left ↘ Spec (.of F.k)) := by
    change QuasiCompact U'.hom
    infer_instance
  have : LocallyOfFiniteType (X'.left ↘ Spec (.of F.k)) := by
    change LocallyOfFiniteType X'.hom
    infer_instance
  have : QuasiCompact (X'.left ↘ Spec (.of F.k)) := by
    change QuasiCompact X'.hom
    infer_instance
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rX', rU', o', _⟩ :=
    OpenRoos.openRoosUnitAdjunction l E j'.left F hl
  obtain ⟨ρ, hρ⟩ := completion_star_iso l E j'.left o'
  obtain ⟨oh⟩ := IntegralSystemRealization.integralRingedPullCompletion l E h.left
  obtain ⟨oa⟩ := IntegralSystemRealization.integralRingedPullCompletion l E a.left
  obtain ⟨r, h₁, h₂, h₃⟩ := exchange_of_ordinaryExchange l E (ordinaryExchange l E sq)
    oh oa od od' ρ hρ rX' rU'
  exact ⟨oh, oa, ordinaryExchange l E sq, r, h₁, fun K _ ↦ h₂ K, fun K _ ↦ h₃ K⟩


/-- The strict completed exchange of an open-immersion square, together with its restricted
unit square: there are normalized pullback comparisons, an ordinary exchange and a restriction
isomorphism `r` compatible with the pullback units and with `beta`, and precomposition with the
horizontal quotient unit is injective on extensions of constructible objects. -/
theorem openFactorExchangeRealization
    (F : FiniteFieldDatum.{u}) (hl : l ≠ F.p)
    (U' U X' X : Over (Spec (.of F.k)))
    [LocallyOfFiniteType U'.hom] [QuasiCompact U'.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (a : U' ⟶ U) (j' : U' ⟶ X') (j : U ⟶ X) (h : X' ⟶ X)
    [IsOpenImmersion j.left] [IsOpenImmersion j'.left]
    (sq : OpenImmersionSquare a.left j'.left j.left h.left)
    (od : Open l E j.left) (od' : Open l E j'.left)
    (_hb : OpenExchangeRoos.Assertion l E a.left j'.left j.left h.left
      (qc := OpenExchangeRoos.finiteOpenQC F U X j) sq) :
    ∃ (oh : Pull l E h.left) (oa : Pull l E a.left) (b : OrdinaryExchange l E sq)
      (r : integralDerivedPullback.{u, u} l E h.left ⋙ star l E j'.left ≅
        star l E j.left ⋙ integralDerivedPullback.{u, u} l E a.left),
      (∀ K : D l E X.left,
        (star l E j'.left).map ((oh.unit l E).app K) ≫ r.hom.app K =
          (theta l E sq).hom.app K ≫ (oa.unit l E).app ((star l E j.left).obj K)) ∧
      (∀ K : D l E U.left, sfIntegralConstructible l E U.left K →
        (star l E j'.left).map (beta l E b oh oa od' K) ≫
            od'.restrictionIso.hom.app ((integralDerivedPullback.{u, u} l E a.left).obj K) =
          r.hom.app ((J l E j.left).obj K) ≫
            (integralDerivedPullback.{u, u} l E a.left).map (od.restrictionIso.hom.app K)) ∧
      (∀ K : D l E U.left, sfIntegralConstructible l E U.left K →
        Function.Injective
          (fun v : (integralDerivedPullback.{u, u} l E h.left).obj
              ((J l E j.left).obj K) ⟶
              (J l E j'.left).obj ((integralDerivedPullback.{u, u} l E a.left).obj K) ↦
            (oh.unit l E).app ((J l E j.left).obj K) ≫ v)) :=
  openFactorExchange_exists l E F hl U' U X' X a j' j h sq od od'

end WeilConjectures.OpenFactorCoherence
