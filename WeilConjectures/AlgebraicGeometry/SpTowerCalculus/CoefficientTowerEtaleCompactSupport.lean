/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerClopen
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerCompactSupportComposition

/-!
# The comparison of étale extension with compact support on towers

Let `e : X ⟶ Y` be a separated quasi-compact étale morphism with a compactification
`c = (i, g)`. For the recorded operations `o` on strict varying-coefficient towers, satisfying
the compact-support laws, we construct a natural map `η : M ⟶ e^* Re_{!,•} M` on constructible
towers `M` on `X`, and its transpose `ψ : e_{!,•} M ⟶ Re_{!,•} M` for every left adjoint
`e_{!,•}` of restriction along `e`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.etaleGraph`: the graph `X ⟶ c.Z ×_Y X` of `i`,
  which is an open and closed immersion.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.etaleCompactSupportUnit`: the map
  `M ⟶ e^* Re_{!,•} M` on good towers in strict-system coordinates.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.etaleCompactSupportComparison`: the comparison
  `e_{!,•} M ⟶ Re_{!,•} M` on constructible towers.

## Implementation details

Let `c'` be the base change of `c` along `e`, a compactification of the second projection
`X ×_Y X ⟶ X`, with proper part `g' : c.Z ×_Y X ⟶ X`. The diagonal `Δ : X ⟶ X ×_Y X` is an open
immersion since `e` is étale, and the graph `s = Δ ≫ c'.i` is a section of `g'`, hence also a
closed immersion. The map `η` is the composite
```
M ⟶ g'_* g'^* M ⟶ g'_* s_! s^* g'^* M ≅ g'_* s_! M ≅ g'_* c'.i_! Δ_! Δ^* h^* M
  ⟶ g'_* c'.i_! h^* M ≅ e^* g_* i_! M
```
of the unit of `g'^* ⊣ g'_*`, the projection onto the clopen part `s` (`clopenProjection`), the
open counit of `Δ` and the inverse of the compact-support exchange along `e`, where
`h : X ×_Y X ⟶ X` is the first projection.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
-- Reuse the inherited coefficient-universe sheafification instead of small-site transport.
section
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

section Graph

variable {X Y : Scheme.{u}} (e : X ⟶ Y) (c : Compactification e)

/-- The base change of a compactification of `e` along `e`: a compactification of the second
projection `X ×_Y X ⟶ X`. -/
abbrev etaleBaseChange : Compactification (pullback.snd e e) :=
  c.ofIsPullback (IsPullback.of_hasPullback e e)

/-- The graph `X ⟶ c.Z ×_Y X` of the open immersion `c.i`: the diagonal of `e` followed by the
open immersion of the base-changed compactification. -/
def etaleGraph : X ⟶ (etaleBaseChange e c).Z :=
  pullback.diagonal e ≫ (etaleBaseChange e c).i

/-- The graph of `c.i` is a section of the proper part of the base-changed compactification. -/
@[reassoc (attr := simp)]
theorem etaleGraph_g : etaleGraph e c ≫ (etaleBaseChange e c).g = 𝟙 X := by
  simp [etaleGraph]

/-- The graph of `c.i` is an open immersion, since the diagonal of `e` is. -/
instance [Etale e] : IsOpenImmersion (etaleGraph e c) := by
  dsimp only [etaleGraph]
  infer_instance

/-- The graph of `c.i` is a closed immersion, being a section of a separated morphism. -/
instance : IsClosedImmersion (etaleGraph e c) := by
  have : IsClosedImmersion (etaleGraph e c ≫ (etaleBaseChange e c).g) := by
    rw [etaleGraph_g]
    infer_instance
  exact .of_comp _ (etaleBaseChange e c).g

end Graph

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)

section Unit

variable {X Y : Scheme.{u}} (e : X ⟶ Y) [Etale e] [IsSeparated e] [QuasiCompact e]
  (c : Compactification e) {x : SpTowerShriek.OpenExchange l E b o}
  (hL : SpTowerShriek.Laws l E b o x)

/-- The compact-support exchange `e^* g_* i_! ≅ g'_* c'.i_! h^*` along `e`, on good towers. -/
def etaleExchangeIso :
    (IsGood l E b X).ι ⋙ SpTowerShriek.F l E b o c ⋙ SpTowerShriek.pull l E b (o.geometry e) ≅
      (IsGood l E b X).ι ⋙ SpTowerShriek.pull l E b (o.geometry (pullback.fst e e)) ⋙
        SpTowerShriek.F l E b o (etaleBaseChange e c) :=
  NatIso.ofComponents
    (fun M ↦ @asIso _ _ _ _
      ((SpTowerShriek.exchange l E b o x (IsPullback.of_hasPullback e e) c).app M.obj)
      (hL.exchange_iso (IsPullback.of_hasPullback e e) c ⟨M.obj, M.property.1⟩
        (fun n ↦ (M.property.2 n).some)))
    (fun f ↦ (SpTowerShriek.exchange l E b o x (IsPullback.of_hasPullback e e) c).naturality
      f.hom)

/-- Restriction along the proper part `g'` of the base-changed compactification, as a functor
from good towers to bounded below towers. -/
def etaleBaseChangePullPlus :
    (IsGood l E b X).FullSubcategory ⥤
      (DerivedCategory.TStructure.t
        (C := SpTowerShriek.S l E (etaleBaseChange e c).Z)).plus.FullSubcategory :=
  ObjectProperty.lift _ ((IsGood l E b X).ι ⋙
      SpTowerShriek.pull l E b (o.geometry (etaleBaseChange e c).g))
    fun M ↦ by
      obtain ⟨m, hm⟩ := M.property.1
      have : ((IsGood l E b X).ι.obj M).IsGE m := hm
      exact ⟨m, (o.geometry (etaleBaseChange e c).g).pull.isGE_mapDerivedCategory_obj _ m⟩

/-- The open counit `Δ_! N ≅ Δ_! Δ^* h^* N ⟶ h^* N` of the diagonal `Δ` of `e`. -/
def etaleDiagonalCounit :
    SpTowerShriek.openD l E b (o.openOp (pullback.diagonal e)) ⟶
      SpTowerShriek.pull l E b (o.geometry (pullback.fst e e)) :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (pullCompOfEq l E b o (pullback.diagonal e) (pullback.fst e e)
      (pullback.diagonal_fst e) ≪≫ pullIdIso l E b o X).inv _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (o.openOp (pullback.diagonal e)).derivedAdjunction.counit ≫
    (Functor.rightUnitor _).hom

/-- **The étale unit of compact support.** The natural map `M ⟶ e^* Re_{!,•} M` on good towers:
the unit of `g'^* ⊣ g'_*`, the projection onto the clopen graph of `c.i`, the open counit of
the diagonal of `e`, and the inverse of the compact-support exchange along `e`. -/
def etaleCompactSupportUnit :
    (IsGood l E b X).ι ⟶
      (IsGood l E b X).ι ⋙ SpTowerShriek.F l E b o c ⋙ SpTowerShriek.pull l E b (o.geometry e) :=
  haveI := (preservesFiniteLimits_and_preservesFiniteColimits_push l E b o
    (etaleGraph e c) hL).1
  haveI := (preservesFiniteLimits_and_preservesFiniteColimits_push l E b o
    (etaleGraph e c) hL).2
  (Functor.rightUnitor _).inv ≫
    Functor.whiskerLeft (IsGood l E b X).ι
      (SpTowerShriek.adjunction l E b (o.geometry (etaleBaseChange e c).g)).unit ≫
    Functor.whiskerRight (Functor.whiskerLeft (etaleBaseChangePullPlus l E b o e c)
      (clopenProjection l E b o (etaleGraph e c) hL))
      (SpTowerShriek.push l E b (o.geometry (etaleBaseChange e c).g)) ≫
    Functor.whiskerLeft (IsGood l E b X).ι
      (Functor.whiskerRight (pullCompOfEq l E b o (etaleGraph e c) (etaleBaseChange e c).g
        (etaleGraph_g e c) ≪≫ pullIdIso l E b o X).hom
        (SpTowerShriek.openD l E b (o.openOp (etaleGraph e c)) ⋙
          SpTowerShriek.push l E b (o.geometry (etaleBaseChange e c).g))) ≫
    Functor.whiskerLeft (IsGood l E b X).ι
      (Functor.whiskerRight (sequenceOpenComposition l E b o (pullback.diagonal e)
        (etaleBaseChange e c).i).inv
        (SpTowerShriek.push l E b (o.geometry (etaleBaseChange e c).g))) ≫
    Functor.whiskerLeft (IsGood l E b X).ι
      (Functor.whiskerRight (etaleDiagonalCounit l E b o e)
        (SpTowerShriek.openD l E b (o.openOp (etaleBaseChange e c).i) ⋙
          SpTowerShriek.push l E b (o.geometry (etaleBaseChange e c).g))) ≫
    (etaleExchangeIso l E b o e c hL).inv

end Unit

section Comparison

variable (q : Coordinates l E b) {X Y : Scheme.{u}} (e : X ⟶ Y) [Etale e] [IsSeparated e]
  [QuasiCompact e] (c : Compactification e) {x : SpTowerShriek.OpenExchange l E b o}
  (hL : SpTowerShriek.Laws l E b o x)

/-- Realization of constructible towers, as good towers in strict-system coordinates. -/
def constructibleRealization (T : Scheme.{u}) :
    C l E b q T ⥤ (IsGood l E b T).FullSubcategory :=
  ObjectProperty.lift _ (inclusion l E b q T ⋙ (realization l E b T (q.abelian T)).functor)
    fun M ↦ isGood_realization l E b q M.property

/-- The étale unit `M ⟶ e^* Re_{!,•} M` of compact support on constructible towers. -/
def etaleCompactSupportTowerUnit :
    inclusion l E b q X ⟶ inclusion l E b q X ⋙ F l E b o q c ⋙ etalePullback l E b o q e :=
  (Functor.rightUnitor _).inv ≫
    Functor.whiskerLeft (inclusion l E b q X) (realization l E b X (q.abelian X)).unitIso.hom ≫
    Functor.whiskerRight (Functor.whiskerLeft (constructibleRealization l E b q X)
      (etaleCompactSupportUnit l E b o e c hL)) (realization l E b X (q.abelian X)).inverse ≫
    Functor.whiskerLeft (inclusion l E b q X)
      (composeTransport l E b q (SpTowerShriek.F l E b o c)
        (SpTowerShriek.pull l E b (o.geometry e))).inv

/-- **The comparison of étale extension with compact support.** For a left adjoint `L` of
restriction of towers along `e`, the natural map `L M ⟶ Re_{!,•} M` on constructible towers
`M` on `X`: the transpose of the étale unit `M ⟶ e^* Re_{!,•} M`. -/
def etaleCompactSupportComparison
    {L : spDerivedCoefficientTowers l E X (q.abelian X) ⥤
      spDerivedCoefficientTowers l E Y (q.abelian Y)}
    (adj : L ⊣ etalePullback l E b o q e) :
    inclusion l E b q X ⋙ L ⟶ inclusion l E b q X ⋙ F l E b o q c :=
  Functor.whiskerRight (etaleCompactSupportTowerUnit l E b o q e c hL) L ≫
    Functor.whiskerLeft (inclusion l E b q X ⋙ F l E b o q c) adj.counit ≫
    (Functor.rightUnitor _).hom

end Comparison

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
