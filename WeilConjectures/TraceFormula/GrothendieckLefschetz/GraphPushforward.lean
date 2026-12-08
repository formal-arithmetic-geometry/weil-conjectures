/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalTermPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.OpenClosedPieces

/-!
# Proper pushforward of graph correspondences with finite coefficients

Let `Ω` be a field, `Λ` a finite ring, `X` and `T` separated `Ω`-schemes of finite type with
structure morphisms `a` and `a_T`, and `f : T ⟶ X` a proper morphism over `Ω`. Let `h : X ⟶ X`
and `h' : T ⟶ T` be endomorphisms over `Ω` with `h' ≫ f = f ≫ h`, and `ψ' : Lh'^* M ⟶ M` a
coefficient of the graph correspondence `(𝟙, h')` on `M ∈ D(T_ét, Λ)`. Its pushforward
`f_* ψ' : Lh^* Rf_* M ⟶ Rf_* M` (`AlgebraicGeometry.Etale.graphPushforwardCoeff`) is a
coefficient of the graph correspondence `(𝟙, h)` on `Rf_* M`.

The morphism `f` restricts to a morphism of fixed schemes `Fix(h') ⟶ Fix(h)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.graphFixedSchemeMap`), which is proper.
This file states the compatibility of trace classes with this pushforward,
`Tr(f_* ψ') = (f|_Fix)_* Tr(ψ')`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_graph_graphPushforwardCoeff`),
the specialisation to graph correspondences of the compatibility of trace classes with proper
pushforward, and deduces that the local term of `Tr(f_* ψ')` along an open and closed
subscheme `B` of `Fix(h)` proper over `Ω` and containing the image of `Fix(h')` is the integral
of `Tr(ψ')` (`CohomologicalCorrespondence.localTerm_traceClass_graph_graphPushforwardCoeff`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} {f : T ⟶ X}
  {h : X ⟶ X} {h' : T ⟶ T}

variable (a aT) in
/-- The morphism of fixed schemes `Fix(h') ⟶ Fix(h)` induced by `f : T ⟶ X` with
`h' ≫ f = f ≫ h`. -/
noncomputable def graphFixedSchemeMap (hh : h ≫ a = a) (hh' : h' ≫ aT = aT)
    (w : h' ≫ f = f ≫ h) :
    Scheme.fixedScheme aT (𝟙 T) h' (by rw [hh', Category.id_comp]) ⟶
      Scheme.fixedScheme a (𝟙 X) h (by rw [hh, Category.id_comp]) :=
  fixedSchemeLift a (𝟙 X) h _ (fixedSchemeι aT (𝟙 T) h' _ ≫ f) (by
    rw [Category.assoc, Category.assoc, ← w, ← fixedSchemeι_condition_assoc, Category.comp_id,
      Category.id_comp])

@[reassoc (attr := simp)]
lemma graphFixedSchemeMap_ι (hh : h ≫ a = a) (hh' : h' ≫ aT = aT) (w : h' ≫ f = f ≫ h) :
    graphFixedSchemeMap a aT hh hh' w ≫ fixedSchemeι a (𝟙 X) h _ =
      fixedSchemeι aT (𝟙 T) h' _ ≫ f :=
  fixedSchemeLift_ι _ _ _ _ _ _

/-- The morphism of fixed schemes is a morphism over `Ω`. -/
lemma graphFixedSchemeMap_comp (hf : f ≫ a = aT) (hh : h ≫ a = a) (hh' : h' ≫ aT = aT)
    (w : h' ≫ f = f ≫ h) :
    graphFixedSchemeMap a aT hh hh' w ≫ fixedSchemeProj a (𝟙 X) h _ ≫ a =
      fixedSchemeProj aT (𝟙 T) h' _ ≫ aT := by
  rw [← fixedSchemeι_comp_fst_assoc, graphFixedSchemeMap_ι_assoc, ← fixedSchemeι_comp_fst_assoc,
    Category.id_comp, Category.id_comp, hf]

/-- The morphism of fixed schemes induced by a proper morphism is proper. -/
instance isProper_graphFixedSchemeMap [IsSeparated a] [IsSeparated aT] [IsProper f]
    (hh : h ≫ a = a) (hh' : h' ≫ aT = aT) (w : h' ≫ f = f ≫ h) :
    IsProper (graphFixedSchemeMap a aT hh hh' w) := by
  have : IsProper (graphFixedSchemeMap a aT hh hh' w ≫ fixedSchemeι a (𝟙 X) h _) := by
    rw [graphFixedSchemeMap_ι]
    infer_instance
  exact IsProper.of_comp _ (fixedSchemeι a (𝟙 X) h _)

variable [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a]
  {M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- **Compatibility of trace classes with proper pushforward, for graph correspondences**: let
`f : T ⟶ X` be a proper morphism over `Ω`, `h : X ⟶ X` and `h' : T ⟶ T` endomorphisms over `Ω`
with `h' ≫ f = f ≫ h`, and `ψ' : Lh'^* M ⟶ M` for `M ∈ Dctf(T, Λ)` with `Rf_* M ∈ Dctf(X, Λ)`.
The trace class of the graph correspondence `(𝟙, h)` with the pushforward coefficient
`f_* ψ' : Lh^* Rf_* M ⟶ Rf_* M` is the pushforward along the proper morphism of fixed schemes
`Fix(h') ⟶ Fix(h)` of the trace class of the graph correspondence `(𝟙, h')` with coefficient
`ψ'`:
```
Tr(f_* ψ') = (f|_Fix)_* Tr(ψ').
```
-/
theorem traceClass_graph_graphPushforwardCoeff [HasInvertibleExponent Λ (Spec (.of Ω))]
    [IsSeparated aT] [LocallyOfFiniteType aT] [QuasiCompact aT]
    [IsProper f] (hf : f ≫ a = aT) (hh : h ≫ a = a) (hh' : h' ≫ aT = aT) (w : h' ≫ f = f ≫ h)
    (ψ' : (L((h')^*[ModuleCat.{u + 1} Λ])).obj M ⟶ M)
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) T M)
    (hfM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X
      ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) :
    (graphOfLeftDerived h hh (graphPushforwardCoeff w ψ')).traceClass hfM =
      BorelMooreSection.pushforward
        (aF := (graphOfLeftDerived h hh (graphPushforwardCoeff w ψ')).fixedSchemeHom)
        (graphFixedSchemeMap a aT hh hh' w)
        (BorelMooreSection.ofEq (aF := (graphOfLeftDerived h' hh' ψ').fixedSchemeHom)
          (graphFixedSchemeMap_comp hf hh hh' w).symm
          ((graphOfLeftDerived h' hh' ψ').traceClass hM)) := by
  sorry

/-- **The local term of a pushforward graph coefficient**: in the situation of
`traceClass_graph_graphPushforwardCoeff`, with `Ω` separably closed and `T` proper over `Ω`, let
`j : B ⟶ Fix(h)` be an open and closed subscheme, proper over `Ω`, containing the image of
`Fix(h')`. The local term along `B` of the trace class of `f_* ψ'` is the integral over
`Fix(h')` of the trace class of `ψ'`:
```
LT_B(Tr(f_* ψ')) = ∫_Fix(h') Tr(ψ').
```
-/
theorem localTerm_traceClass_graph_graphPushforwardCoeff [IsSepClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))] [IsProper f] [IsProper aT] [IsProper h']
    (hf : f ≫ a = aT) (hh : h ≫ a = a) (hh' : h' ≫ aT = aT) (w : h' ≫ f = f ≫ h)
    (ψ' : (L((h')^*[ModuleCat.{u + 1} Λ])).obj M ⟶ M)
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) T M)
    (hfM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X
      ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    {B : Scheme.{u}} (j : B ⟶ (graphOfLeftDerived h hh (graphPushforwardCoeff w ψ')).fixedScheme)
    [IsOpenImmersion j] [IsClosedImmersion j]
    [IsProper (j ≫ (graphOfLeftDerived h hh (graphPushforwardCoeff w ψ')).fixedSchemeHom)]
    (hj : Set.range (graphFixedSchemeMap a aT hh hh' w).base ⊆ Set.range j.base) :
    ((graphOfLeftDerived h hh (graphPushforwardCoeff w ψ')).traceClass hfM).localTerm j =
      ((graphOfLeftDerived h' hh' ψ').traceClass hM).integral := by
  have e : graphFixedSchemeMap a aT hh hh' w ≫
      (graphOfLeftDerived h hh (graphPushforwardCoeff w ψ')).fixedSchemeHom =
        (graphOfLeftDerived h' hh' ψ').fixedSchemeHom :=
    graphFixedSchemeMap_comp hf hh hh' w
  have : IsProper (graphFixedSchemeMap a aT hh hh' w ≫
      (graphOfLeftDerived h hh (graphPushforwardCoeff w ψ')).fixedSchemeHom) := by
    rw [e]
    infer_instance
  rw [traceClass_graph_graphPushforwardCoeff hf hh hh' w ψ' hM hfM,
    BorelMooreSection.localTerm_pushforward j _ hj, BorelMooreSection.integral_ofEq]

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
