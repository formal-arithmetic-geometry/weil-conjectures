/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Diagonal.DiagonalTowerTraceModels
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Every finite trace of the projective line factors through the model trace

Let `p` be a projective-line model over `S` whose map `b_q : O ⊕ O(-1)[-2] ⟶ Rq_* O` is
invertible, and `Tr = p.trace : Rq_*(O(1)[2]) ⟶ O` its trace. Twisting and shifting `b_q` splits
`Rq_*(O(1)[2])` as `O(1)[2] ⊕ O`, and `Tr` is the projection onto the second summand. We record
this splitting (`Model.id_eq_add`): the identity of `Rq_*(O(1)[2])` is the sum of the projection to
`O(1)[2]` followed by its inclusion `Model.twistedUnitInclusion`, and of `Tr` followed by a
section `Model.traceSection`.

Since `O(1)[2]` sits in degree `-2` and `O` in degree `0`, at every finite level `n` there are no
nonzero maps from the first summand to `O`. Hence every map `t : (Rq_*(O(1)[2]))_n ⟶ O_n` is
`Tr_n` followed by the endomorphism `(Model.traceSection)_n ≫ t` of `O_n`
(`Model.eq_ev_map_trace_comp`).

## Main definitions

* `AlgebraicGeometry.ProEtale.DiagonalTrace.Model.twistedUnitInclusion`
* `AlgebraicGeometry.ProEtale.DiagonalTrace.Model.traceSection`

## Main statements

* `AlgebraicGeometry.ProEtale.DiagonalTrace.Model.traceSection_trace`
* `AlgebraicGeometry.ProEtale.DiagonalTrace.Model.id_eq_add`
* `AlgebraicGeometry.ProEtale.DiagonalTrace.Model.eq_ev_map_trace_comp`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.DiagonalTrace

open SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {b : SpTowerShriek.Base l E} {S X : Scheme.{u}} {f : X ⟶ S}
  {cS : Chern l E S} {cP : Chern l E X} {tS : Twisting l E cS} {tP : Twisting l E cP}

/-- The contraction `(O(-1)[-2])(1)[2] ≅ O` of the shifted twisted inverse line, used by the
trace of a model. -/
def shiftedContraction (tS : Twisting l E cS) :
    ((tS.T l E).obj ((inverseLine l E cS)⟦(-2 : ℤ)⟧))⟦(2 : ℤ)⟧ ≅ unit S (Arings l E S) :=
  (shiftFunctor _ (2 : ℤ)).mapIso (((tS.T l E).commShiftIso (-2 : ℤ)).app (inverseLine l E cS)) ≪≫
    (shiftFunctorCompIsoId (D S (Arings l E S)) (-2 : ℤ) 2 (by decide)).app
      ((tS.T l E).obj (inverseLine l E cS)) ≪≫ tS.contract l E

/-- The inclusion `O(1)[2] ⟶ Rq_*(O(1)[2])` of the twisted unit summand of a model. -/
def Model.twistedUnitInclusion (p : Model l E b S X f cS cP tS tP) :
    ((tS.T l E).obj (unit S (Arings l E S)))⟦(2 : ℤ)⟧ ⟶
      (SpTowerShriek.push l E b p.geometry).obj ((line l E cP)⟦(2 : ℤ)⟧) :=
  ((tS.T l E).map (biprod.inl ≫ p.bq l E))⟦(2 : ℤ)⟧' ≫ (p.twistedPush l E).hom

/-- The projection `Rq_*(O(1)[2]) ⟶ O(1)[2]` onto the twisted unit summand of a model. -/
def Model.twistedUnitProjection (p : Model l E b S X f cS cP tS tP) [IsIso (p.bq l E)] :
    (SpTowerShriek.push l E b p.geometry).obj ((line l E cP)⟦(2 : ℤ)⟧) ⟶
      ((tS.T l E).obj (unit S (Arings l E S)))⟦(2 : ℤ)⟧ :=
  (p.twistedPush l E).inv ≫
    (shiftFunctor (D S (Arings l E S)) (2 : ℤ)).map ((tS.T l E).map (inv (p.bq l E) ≫ biprod.fst))

/-- The section `O ⟶ Rq_*(O(1)[2])` of the trace of a model: the inclusion of the twisted
second summand. -/
def Model.traceSection (p : Model l E b S X f cS cP tS tP) :
    unit S (Arings l E S) ⟶
      (SpTowerShriek.push l E b p.geometry).obj ((line l E cP)⟦(2 : ℤ)⟧) :=
  (shiftedContraction l E tS).inv ≫ ((tS.T l E).map (biprod.inr ≫ p.bq l E))⟦(2 : ℤ)⟧' ≫
    (p.twistedPush l E).hom

/-- The trace of a model is the projection to the twisted second summand followed by the
contraction. -/
theorem Model.trace_eq (p : Model l E b S X f cS cP tS tP) [IsIso (p.bq l E)] :
    p.trace l E = (p.twistedPush l E).inv ≫ ((tS.T l E).map (inv (p.bq l E)))⟦(2 : ℤ)⟧' ≫
      ((tS.T l E).map (biprod.snd :
        (unit S (Arings l E S)) ⊞ (inverseLine l E cS)⟦(-2 : ℤ)⟧ ⟶
          (inverseLine l E cS)⟦(-2 : ℤ)⟧))⟦(2 : ℤ)⟧' ≫ (shiftedContraction l E tS).hom :=
  rfl


section Splitting

variable {C D' : Type*} [Category C] [Category D'] [Preadditive C]
  (Φ : C ⥤ D') {A B Y : C} [HasBinaryBiproduct A B] (bq : A ⊞ B ⟶ Y) [IsIso bq]
  {Z W : D'} (tp : Φ.obj Y ≅ Z) (κ : Φ.obj B ≅ W)

private lemma splitting_section_trace :
    (κ.inv ≫ Φ.map (biprod.inr ≫ bq) ≫ tp.hom) ≫
      (tp.inv ≫ Φ.map (inv bq) ≫ Φ.map biprod.snd ≫ κ.hom) = 𝟙 W := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Φ.map_comp_assoc, IsIso.hom_inv_id_assoc,
    biprod.inr_snd, Φ.map_id, Category.id_comp, Iso.inv_hom_id]

private lemma splitting_inclusion_trace [Preadditive D'] [Φ.Additive] :
    (Φ.map (biprod.inl ≫ bq) ≫ tp.hom) ≫
      (tp.inv ≫ Φ.map (inv bq) ≫ Φ.map biprod.snd ≫ κ.hom) = 0 := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Φ.map_comp_assoc, IsIso.hom_inv_id_assoc,
    biprod.inl_snd, Φ.map_zero, zero_comp]

private lemma splitting_id_eq_add [Preadditive D'] [Φ.Additive] :
    𝟙 Z = (tp.inv ≫ Φ.map (inv bq ≫ biprod.fst)) ≫ (Φ.map (biprod.inl ≫ bq) ≫ tp.hom) +
      (tp.inv ≫ Φ.map (inv bq) ≫ Φ.map biprod.snd ≫ κ.hom) ≫
        (κ.inv ≫ Φ.map (biprod.inr ≫ bq) ≫ tp.hom) := by
  have h : inv bq ≫ biprod.fst ≫ biprod.inl ≫ bq + inv bq ≫ biprod.snd ≫ biprod.inr ≫ bq =
      𝟙 Y := by
    rw [← Preadditive.comp_add, ← Category.assoc biprod.fst, ← Category.assoc biprod.snd,
      ← Preadditive.add_comp, biprod.total, Category.id_comp, IsIso.inv_hom_id]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Φ.map_comp_assoc, ← Preadditive.comp_add,
    ← Preadditive.add_comp, ← Φ.map_add, h, Φ.map_id, Category.id_comp, Iso.inv_hom_id]

/-- If `𝟙 Y = π ≫ ι + t ≫ s` and `H.map ι ≫ g = 0` for an additive functor `H`, then `g` factors
as `H.map t ≫ H.map s ≫ g`. -/
private lemma eq_map_comp_of_id_eq_add {C' : Type*} [Category C'] [Preadditive C']
    (H : C ⥤ C') [H.Additive] {Y₁ Y₂ : C} {π : Y ⟶ Y₁} {ι : Y₁ ⟶ Y} {t : Y ⟶ Y₂} {s : Y₂ ⟶ Y}
    (h : 𝟙 Y = π ≫ ι + t ≫ s) {W' : C'} (g : H.obj Y ⟶ W') (hg : H.map ι ≫ g = 0) :
    g = H.map t ≫ H.map s ≫ g := by
  conv_lhs => rw [← Category.id_comp g, ← H.map_id, h]
  simp [hg]

end Splitting

/-- The section of the trace of a model is a section. -/
@[reassoc (attr := simp)]
theorem Model.traceSection_trace (p : Model l E b S X f cS cP tS tP) [IsIso (p.bq l E)] :
    p.traceSection l E ≫ p.trace l E = 𝟙 _ :=
  splitting_section_trace (tS.T l E ⋙ shiftFunctor _ (2 : ℤ)) (p.bq l E) (p.twistedPush l E)
    (shiftedContraction l E tS)

/-- The trace of a model vanishes on the twisted unit summand. -/
@[reassoc (attr := simp)]
theorem Model.twistedUnitInclusion_trace (p : Model l E b S X f cS cP tS tP)
    [IsIso (p.bq l E)] :
    p.twistedUnitInclusion l E ≫ p.trace l E = 0 :=
  splitting_inclusion_trace (tS.T l E ⋙ shiftFunctor _ (2 : ℤ)) (p.bq l E) (p.twistedPush l E)
    (shiftedContraction l E tS)

/-- **The splitting of `Rq_*(O(1)[2])`.** The identity of `Rq_*(O(1)[2])` is the sum of the
projection onto the twisted unit summand followed by its inclusion, and of the trace followed by
its section. -/
theorem Model.id_eq_add (p : Model l E b S X f cS cP tS tP) [IsIso (p.bq l E)] :
    𝟙 ((SpTowerShriek.push l E b p.geometry).obj ((line l E cP)⟦(2 : ℤ)⟧)) =
      p.twistedUnitProjection l E ≫ p.twistedUnitInclusion l E +
        p.trace l E ≫ p.traceSection l E :=
  splitting_id_eq_add (tS.T l E ⋙ shiftFunctor _ (2 : ℤ)) (p.bq l E) (p.twistedPush l E)
    (shiftedContraction l E tS)

/-- A map out of `Rq_*(O(1)[2])`, after an additive functor, vanishing on the twisted unit
summand is the trace followed by its section and the map. -/
theorem Model.eq_map_trace_comp (p : Model l E b S X f cS cP tS tP) [IsIso (p.bq l E)]
    {C : Type*} [Category C] [Preadditive C] (H : D S (Arings l E S) ⥤ C) [H.Additive] {W : C}
    (g : H.obj ((SpTowerShriek.push l E b p.geometry).obj ((line l E cP)⟦(2 : ℤ)⟧)) ⟶ W)
    (hg : H.map (p.twistedUnitInclusion l E) ≫ g = 0) :
    g = H.map (p.trace l E) ≫ H.map (p.traceSection l E) ≫ g :=
  eq_map_comp_of_id_eq_add H (p.id_eq_add l E) g hg

/-- At every finite level there are no nonzero maps from the twisted unit summand `O(1)[2]`,
which sits in degree `-2`, to the unit `O`, which sits in degree `0`. -/
theorem Model.ev_map_twistedUnitInclusion_comp (p : Model l E b S X f cS cP tS tP) (n : ℕ)
    (g : (SpTowerShriek.Ev l E S n).obj
        ((SpTowerShriek.push l E b p.geometry).obj ((line l E cP)⟦(2 : ℤ)⟧)) ⟶
      (SpTowerShriek.Ev l E S n).obj (unit S (Arings l E S))) :
    (SpTowerShriek.Ev l E S n).map (p.twistedUnitInclusion l E) ≫ g = 0 := by
  have hu : (unit S (Arings l E S)).IsLE 0 := by
    change ((DerivedCategory.singleFunctor _ 0).obj _).IsLE 0
    infer_instance
  have hu' : (unit S (Arings l E S)).IsGE 0 := by
    change ((DerivedCategory.singleFunctor _ 0).obj _).IsGE 0
    infer_instance
  have hT : ((tS.T l E).obj (unit S (Arings l E S))).IsLE 0 :=
    tS.equivalence.functor.isLE_mapDerivedCategory_obj _ 0
  have hT2 : (((tS.T l E).obj (unit S (Arings l E S)))⟦(2 : ℤ)⟧).IsLE (-2) :=
    (DerivedCategory.TStructure.t.isLE_shift_iff _ 0 2 (-2)).2 hT
  have hle : ((SpTowerShriek.Ev l E S n).obj
      (((tS.T l E).obj (unit S (Arings l E S)))⟦(2 : ℤ)⟧)).IsLE (-2) :=
    (DerivedCategory.isLE_iff _ (-2)).2 fun i hi ↦
      (SpTowerShriek.ev l E S n).isZero_homologyFunctor_mapDerivedCategory_obj
        ((DerivedCategory.isLE_iff _ (-2)).1 hT2 i hi)
  have hge : ((SpTowerShriek.Ev l E S n).obj (unit S (Arings l E S))).IsGE 0 :=
    @Functor.isGE_mapDerivedCategory_obj _ _ _ _ _ _ _ _ (SpTowerShriek.ev l E S n) _ _ _ _ _ hu'
  exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ (-2) 0 (by decide) hle hge

/-- **Every finite trace factors through the model trace.** At every finite level `n`, every map
`t : (Rq_*(O(1)[2]))_n ⟶ O_n` is the trace `Tr_n` of the model followed by the endomorphism
`(Model.traceSection)_n ≫ t` of `O_n`. -/
theorem Model.eq_ev_map_trace_comp (p : Model l E b S X f cS cP tS tP) [IsIso (p.bq l E)]
    (n : ℕ)
    (g : (SpTowerShriek.Ev l E S n).obj
        ((SpTowerShriek.push l E b p.geometry).obj ((line l E cP)⟦(2 : ℤ)⟧)) ⟶
      (SpTowerShriek.Ev l E S n).obj (unit S (Arings l E S))) :
    g = (SpTowerShriek.Ev l E S n).map (p.trace l E) ≫
      (SpTowerShriek.Ev l E S n).map (p.traceSection l E) ≫ g :=
  letI : @Functor.Additive (D S (Arings l E S)) _ inferInstance _ inferInstance _
      (SpTowerShriek.Ev l E S n) :=
    ⟨(SpTowerShriek.Ev l E S n).map_add⟩
  p.eq_map_trace_comp l E _ g (p.ev_map_twistedUnitInclusion_comp l E n g)

/-- `Model.eq_ev_map_trace_comp` for the trace read on an object equal to `Rq_*(O(1)[2])`, as for
the trace of a model on a geometry equal to the given one. -/
theorem Model.eq_ev_map_eqToHom_trace_comp (p : Model l E b S X f cS cP tS tP)
    [IsIso (p.bq l E)] (n : ℕ) {A : D S (Arings l E S)}
    (h : A = (SpTowerShriek.push l E b p.geometry).obj ((line l E cP)⟦(2 : ℤ)⟧))
    (g : (SpTowerShriek.Ev l E S n).obj A ⟶
      (SpTowerShriek.Ev l E S n).obj (unit S (Arings l E S))) :
    g = (SpTowerShriek.Ev l E S n).map (eqToHom h ≫ p.trace l E) ≫
      (SpTowerShriek.Ev l E S n).map (p.traceSection l E ≫ eqToHom h.symm) ≫ g := by
  subst h
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact p.eq_ev_map_trace_comp l E n g

end AlgebraicGeometry.ProEtale.DiagonalTrace
