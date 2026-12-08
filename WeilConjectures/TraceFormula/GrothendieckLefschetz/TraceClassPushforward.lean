/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateComp
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalTermPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.OpenClosedPieces

/-!
# Proper pushforward of trace classes, finite coefficients

Let `Ω` be a field, `Λ` a finite ring of exponent invertible in `Ω`, `X` and `T` separated
`Ω`-schemes of finite type with structure morphisms `a` and `a_T`, and `c`, `c'` cohomological
correspondences on `K ∈ Dctf(X, Λ)` and `M ∈ Dctf(T, Λ)` with supports `c : C ⟶ X ×_s X` and
`c' : C' ⟶ T ×_s T`. Let `f : T ⟶ X` and `g : C' ⟶ C` be proper morphisms with
`g ≫ c = c' ≫ (f × f)`, and `φ : Fix(c') ⟶ Fix(c)` a proper morphism of fixed schemes over `g`
and `f`. The trace class of `c` is the `Lι^* ⊣ Rι_*` adjoint of the composite of its *kernel class*
`Λ_C ⟶ Rc^! (K ⊠ 𝔻_X K) ⟶ Rc^! RΔ_* ω_X`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelClass`) and the *tail of the trace
morphism* `Rc^! RΔ_* ω_X ≅ Rι_* ω_Fix(c)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceMapTail`).

This file proves that the trace class of `c` is the pushforward along `φ` of the trace class of
`c'`, `Tr_c(u) = φ_* Tr_c'(u')`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_eq_pushforward_of_kernelClass`),
from two steps:

* the *kernel step*: the kernel class of `c` is the transport along `g` of the kernel class of
  `c'`, followed by the *kernel exchange*
  `Rg_* Rc'^! RΔ_{T*} ω_T ⟶ Rc^! R(f × f)_* RΔ_{T*} ω_T ≅ Rc^! RΔ_{X*} Rf_* ω_T ⟶ Rc^! RΔ_{X*} ω_X`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelExchange`): the exchange map of the
  square of the supports and the trace of `f`. It is a hypothesis of the theorem, and it is stated
  for the graph correspondences `(𝟙, h)` with the pushforward coefficient
  `f_* ψ' : Lh^* Rf_* M ⟶ Rf_* M` (`AlgebraicGeometry.Etale.graphPushforwardCoeff`) and `(𝟙, h')`
  with coefficient `ψ'`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelClass_graphPushforwardCoeff`);
* the *fixed-locus step*: the kernel exchange followed by the tail of the trace morphism of `c` is
  the tail of the trace morphism of `c'`, transported along `g`, followed by the trace of `φ`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelExchange_comp_traceMapTail`).

## Main definitions

- `AlgebraicGeometry.Etale.rightDerivedLowerStarUpperShriekExchange`: the exchange map
  `Rg_* Rs'^! ⟶ Rs^! Rq_*` of a commutative square `g ≫ s = s' ≫ q` with `g` and `q` proper.
- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelClass`,
  `CohomologicalCorrespondence.traceMapTail`, `CohomologicalCorrespondence.kernelExchange`.
- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.graphFixedSchemeMap`: the morphism of
  fixed schemes `Fix(h') ⟶ Fix(h)` induced by `f : T ⟶ X` with `h' ≫ f = f ≫ h`.
- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.prodMap`: the product map
  `f × f : T ×_s T ⟶ X ×_s X`.

## Implementation details

The exchange map is the mate, under `Rs'_! ⊣ Rs'^!` and `Rs_! ⊣ Rs^!`, of the composition law
`Rs_! Rg_* ≅ Rs_! Rg_! ≅ R(g ≫ s)_! = R(s' ≫ q)_! ≅ Rq_! Rs'_! ≅ Rq_* Rs'_!` of the lower shriek.
The kernel class and the tail of the trace morphism are definitions, so that the two steps compose
by rewriting; the statement of the theorem is then the `Lι^* ⊣ Rι_*` adjoint of the composite,
through the compatibility of the units of `g ≫ ι` and `ι' ≫ φ`. The kernel step and the
fixed-locus step are not yet proved.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

/-! ### The exchange map of a square -/

section Exchange

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {C C' P P' : Scheme.{u}} {s : C ⟶ P}
  {s' : C' ⟶ P'} {g : C' ⟶ C} {q : P' ⟶ P} [IsProper g] [IsProper q] [HasCompactification s]
  [HasCompactification s'] [HasCompactification (g ≫ s)] [QuasiCompact (g ≫ s)]
  [HasCompactification (s' ≫ q)] [QuasiCompact (s' ≫ q)]

/-- The *exchange map* `Rg_* Rs'^! ⟶ Rs^! Rq_*` of a commutative square `g ≫ s = s' ≫ q` with
`g` and `q` proper: the mate, under `Rs'_! ⊣ Rs'^!` and `Rs_! ⊣ Rs^!`, of the composition law
`Rs_! Rg_* ≅ Rs_! Rg_! ≅ R(g ≫ s)_! = R(s' ≫ q)_! ≅ Rq_! Rs'_! ≅ Rq_* Rs'_!`. -/
noncomputable def rightDerivedLowerStarUpperShriekExchange (w : g ≫ s = s' ≫ q) :
    R(s')^![Λ] ⋙ R((g)_*[ModuleCat.{u + 1} Λ]) ⟶ R((q)_*[ModuleCat.{u + 1} Λ]) ⋙ R(s)^![Λ] :=
  mateEquiv (rightDerivedUpperShriekAdjunction Λ s') (rightDerivedUpperShriekAdjunction Λ s)
    (Functor.whiskerRight
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g).inv
        (R(s)_![ModuleCat.{u + 1} Λ]) ≫
      (rightDerivedLowerShriekSquareIso Λ w).hom ≫
      Functor.whiskerLeft (R(s')_![ModuleCat.{u + 1} Λ])
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) q).hom)

end Exchange

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace BorelMooreSection

/-- The pushforward of a transported section is the unit, followed by the section and the trace. -/
lemma pushforward_ofEq {F B S : Scheme.{u}} {aF : F ⟶ S} {aB : B ⟶ S} [HasCompactification aF]
    [HasCompactification aB] (j : B ⟶ F) [IsProper j] [HasCompactification (j ≫ aF)]
    [QuasiCompact (j ≫ aF)] (e : j ≫ aF = aB) (β : BorelMooreSection Λ aB) :
    pushforward j (ofEq e.symm β) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).unit.app (𝟙_ _) ≫
        (R((j)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) j).hom ≫ β) ≫
        dualizingComplexTrace Λ j aF e := by
  simp only [pushforward, Adjunction.sectionPushforward, ofEq, dualizingComplexTrace,
    Functor.map_comp, Category.assoc]

end BorelMooreSection

namespace CohomologicalCorrespondence

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} {f : T ⟶ X}
  {h : X ⟶ X} {h' : T ⟶ T}

/-! ### The map of fixed schemes -/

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

/-- The morphism of fixed schemes commutes with the projections to `X` and `T`. -/
@[reassoc]
lemma graphFixedSchemeMap_proj (hh : h ≫ a = a) (hh' : h' ≫ aT = aT) (w : h' ≫ f = f ≫ h) :
    graphFixedSchemeMap a aT hh hh' w ≫ fixedSchemeProj a (𝟙 X) h _ =
      fixedSchemeProj aT (𝟙 T) h' _ ≫ f := by
  rw [← fixedSchemeι_comp_fst, graphFixedSchemeMap_ι_assoc, ← fixedSchemeι_comp_fst_assoc]
  simp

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

/-! ### The product map -/

variable (a aT) in
/-- The product map `f × f : T ×_s T ⟶ X ×_s X` of a morphism `f` over `s = Spec Ω`. -/
noncomputable abbrev prodMap (hf : f ≫ a = aT) : pullback aT aT ⟶ pullback a a :=
  pullback.map aT aT a a f f (𝟙 _) (by rw [Category.comp_id, hf])
    (by rw [Category.comp_id, hf])

/-- The product of a proper morphism with itself is proper. -/
instance isProper_prodMap [IsProper f] (hf : f ≫ a = aT) : IsProper (prodMap a aT hf) :=
  MorphismProperty.pullbackMap (P := @IsProper) (inferInstanceAs (IsProper f))
    (inferInstanceAs (IsProper f)) hf.symm hf.symm

/-- The diagonals are compatible with the product map: `f ≫ Δ_X = Δ_T ≫ (f × f)`. -/
lemma diagonal_comp_prodMap (hf : f ≫ a = aT) :
    f ≫ pullback.diagonal a = pullback.diagonal aT ≫ prodMap a aT hf := by
  ext <;> simp

variable [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a]

/-- The support `(𝟙, h) : X ⟶ X ×_s X` of a graph correspondence is a closed immersion. -/
instance {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hh : h ≫ a = a) (v : (D((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    IsClosedImmersion (graph Λ h hh v).support := by
  have : IsClosedImmersion ((graph Λ h hh v).support ≫ pullback.fst a a) := by
    rw [pullback.lift_fst]
    exact inferInstanceAs (IsClosedImmersion (𝟙 X))
  exact IsClosedImmersion.of_comp _ (pullback.fst a a)

/-- The supports of graph correspondences are compatible with the product map:
`f ≫ (𝟙, h) = (𝟙, h') ≫ (f × f)`. -/
lemma support_graph_comp_prodMap {K : DerivedCategory (Sheaf X.smallEtaleTopology
      (ModuleCat.{u + 1} Λ))} {M : DerivedCategory (Sheaf T.smallEtaleTopology
      (ModuleCat.{u + 1} Λ))} [IsSeparated aT] [LocallyOfFiniteType aT] [QuasiCompact aT]
    (hf : f ≫ a = aT) (hh : h ≫ a = a) (hh' : h' ≫ aT = aT) (w : h' ≫ f = f ≫ h)
    (v : (D((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K)
    (v' : (D((h')^*[ModuleCat.{u + 1} Λ])).obj M ⟶ M) :
    f ≫ (graph Λ h hh v).support = (graph Λ h' hh' v').support ≫ prodMap a aT hf := by
  ext <;> simp [graph, w]


/-! ### The kernel class and the tail of the trace morphism -/

section KernelClass

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

/-- The *kernel class* `Λ_C ⟶ Rc^! (K ⊠ 𝔻_X K) ⟶ Rc^! RΔ_* ω_X` of a cohomological
correspondence on `K ∈ Dctf(X, Λ)`: the mate of the coefficient, the external duality isomorphism
and `Rc^!` of the evaluation kernel. -/
noncomputable def kernelClass [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    𝟙_ _ ⟶ (R(c.support)^![Λ]).obj
      ((R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) :=
  c.mate ≫ (c.verdierDualityIso hK).hom ≫ (R(c.support)^![Λ]).map (evaluationKernel a K)

/-- The *tail of the trace morphism* `Rc^! RΔ_* ω_X ≅ Rι_* Rd^! ω_X ≅ Rι_* ω_Fix(c)`: dual base
change in the cartesian fixed square and the composition isomorphism of the dualizing
complexes. -/
noncomputable def traceMapTail :
    (R(c.support)^![Λ]).obj
        ((R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) ⟶
      (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ c.fixedSchemeHom) :=
  ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ
      (isPullback_fixedScheme a c.c₁ c.c₂ c.w)).app (dualizingComplex Λ a)).hom ≫
    (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).map
      (rightDerivedUpperShriekDualizingComplexIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a
        (rightDerivedLowerShriekCompIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a)).hom

/-- The mate of the coefficient followed by the trace morphism is the kernel class followed by
the tail of the trace morphism. -/
lemma mate_comp_traceMap [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.mate ≫ c.traceMap hK = c.kernelClass hK ≫ c.traceMapTail := by
  simp only [kernelClass, traceMapTail, traceMap, Category.assoc]

/-- The mate of the coefficient followed by the trace morphism is the `Lι^* ⊣ Rι_*` adjoint of
the trace class. -/
lemma mate_comp_traceMap_eq_homEquiv [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.mate ≫ c.traceMap hK =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (fixedSchemeι a c.c₁ c.c₂ c.w)).homEquiv _ _
        ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (fixedSchemeι a c.c₁ c.c₂ c.w)).hom ≫
          c.traceClass hK) := by
  rw [traceClass, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

end KernelClass

/-! ### Proper pushforward of correspondences -/

section Pushforward

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  {M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K) (c' : CohomologicalCorrespondence Λ aT M)
  {f : T ⟶ X} [IsProper f] (g : c'.C ⟶ c.C) [IsProper g] (hf : f ≫ a = aT)

/-- The trace `RΔ_{X*} τ_f` of `f` on the diagonals, read through `Rq_* RΔ_{T*} ≅ RΔ_{X*} Rf_*` for
the product map `q = f × f`:
`Rq_* RΔ_{T*} ω_T ≅ RΔ_{X*} Rf_* ω_T ⟶ RΔ_{X*} ω_X`. -/
noncomputable def diagonalPushforwardTrace :
    (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).obj
        ((R((pullback.diagonal aT)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ aT)) ⟶
      (R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) :=
  (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) (pullback.diagonal aT)
      (prodMap a aT hf) _ rfl).hom.app _ ≫
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f (pullback.diagonal a) _
      (diagonal_comp_prodMap hf)).inv.app _ ≫
    (R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf)

include hf in
omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT]
  [LocallyOfFiniteType aT] [QuasiCompact aT] [IsProper f] in
/-- A morphism of fixed schemes over `f` is a morphism over `Ω`. -/
lemma comp_fixedSchemeHom_of_proj {φ : c'.fixedScheme ⟶ c.fixedScheme}
    (wd : φ ≫ fixedSchemeProj a c.c₁ c.c₂ c.w = fixedSchemeProj aT c'.c₁ c'.c₂ c'.w ≫ f) :
    φ ≫ c.fixedSchemeHom = c'.fixedSchemeHom := by
  simp only [fixedSchemeHom]
  rw [reassoc_of% wd, hf]

variable (wc : g ≫ c.support = c'.support ≫ prodMap a aT hf)
  [HasCompactification (g ≫ c.support)] [QuasiCompact (g ≫ c.support)]
  [HasCompactification (c'.support ≫ prodMap a aT hf)]
  [QuasiCompact (c'.support ≫ prodMap a aT hf)]

/-- The *kernel exchange* `Rg_* Rc'^! RΔ_{T*} ω_T ⟶ Rc^! RΔ_{X*} ω_X` along a proper morphism of
correspondences `g : C' ⟶ C` over `f : T ⟶ X`, with `g ≫ c = c' ≫ (f × f)`: the exchange map
`Rg_* Rc'^! ⟶ Rc^! Rq_*` followed by the trace of `f` on the diagonals. -/
noncomputable def kernelExchange :
    (R((g)_*[ModuleCat.{u + 1} Λ])).obj ((R(c'.support)^![Λ]).obj
        ((R((pullback.diagonal aT)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ aT))) ⟶
      (R(c.support)^![Λ]).obj
        ((R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) :=
  (rightDerivedLowerStarUpperShriekExchange Λ wc).app _ ≫
    (R(c.support)^![Λ]).map (diagonalPushforwardTrace hf)

variable (φ : c'.fixedScheme ⟶ c.fixedScheme) [IsProper φ]
  (wι : φ ≫ fixedSchemeι a c.c₁ c.c₂ c.w = fixedSchemeι aT c'.c₁ c'.c₂ c'.w ≫ g)
  (wd : φ ≫ fixedSchemeProj a c.c₁ c.c₂ c.w = fixedSchemeProj aT c'.c₁ c'.c₂ c'.w ≫ f)
  [HasCompactification (φ ≫ c.fixedSchemeHom)] [QuasiCompact (φ ≫ c.fixedSchemeHom)]

/-- **The fixed-locus step of the proper pushforward of trace classes**: let `g : C' ⟶ C` be a
proper morphism of correspondences over a proper `f : T ⟶ X` (with `g ≫ c = c' ≫ (f × f)` on the
supports), and `φ : Fix(c') ⟶ Fix(c)` a proper morphism of fixed schemes over `g` and `f`. Then
the kernel exchange followed by the tail of the trace morphism of `c` is the tail of the trace
morphism of `c'`, transported along `g`, followed by the trace `τ_φ` of `φ`:
```
Rg_* Rc'^! RΔ_{T*} ω_T ⟶ Rc^! RΔ_{X*} ω_X ≅ Rι_* ω_Fix(c)
  = Rg_* Rc'^! RΔ_{T*} ω_T ≅ Rg_* Rι'_* ω_Fix(c') ≅ Rι_* Rφ_* ω_Fix(c') --Rι_* τ_φ--> Rι_* ω_Fix(c).
```
-/
theorem kernelExchange_comp_traceMapTail :
    c.kernelExchange c' g hf wc ≫ c.traceMapTail =
      (R((g)_*[ModuleCat.{u + 1} Λ])).map c'.traceMapTail ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ)
          (fixedSchemeι aT c'.c₁ c'.c₂ c'.w) g _ rfl).hom.app _ ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) φ
          (fixedSchemeι a c.c₁ c.c₂ c.w) _ wι).inv.app _ ≫
        (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ φ c.fixedSchemeHom
            (comp_fixedSchemeHom_of_proj c c' hf wd)) := by
  sorry

/-- **The trace morphism of a proper pushforward of correspondences**, from the kernel step: if
the kernel class of `c` is the transport along `g` of the kernel class of `c'`, followed by the
kernel exchange, then the map `Λ_C ⟶ Rι_* ω_Fix(c)` defining the trace class of `c` (the mate of
the coefficient followed by the trace morphism) is the transport along `g` of the one of `c'`,
followed by the trace of `φ`:
```
Λ_C ⟶ Rg_* Λ_C' ⟶ Rg_* Rι'_* ω_Fix(c') ≅ Rι_* Rφ_* ω_Fix(c') --Rι_* τ_φ--> Rι_* ω_Fix(c).
```
-/
theorem mate_comp_traceMap_of_kernelClass [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) T M)
    (hKS : c.kernelClass hK =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app (𝟙_ _) ≫
        (R((g)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom ≫ c'.kernelClass hM) ≫
        c.kernelExchange c' g hf wc) :
    c.mate ≫ c.traceMap hK =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app (𝟙_ _) ≫
        (R((g)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom ≫ c'.mate ≫ c'.traceMap hM) ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ)
          (fixedSchemeι aT c'.c₁ c'.c₂ c'.w) g _ rfl).hom.app _ ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) φ
          (fixedSchemeι a c.c₁ c.c₂ c.w) _ wι).inv.app _ ≫
        (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ φ c.fixedSchemeHom
            (comp_fixedSchemeHom_of_proj c c' hf wd)) := by
  rw [c.mate_comp_traceMap, c'.mate_comp_traceMap, hKS, Category.assoc, Category.assoc,
    c.kernelExchange_comp_traceMapTail c' g hf wc φ wι wd]
  simp only [Functor.map_comp, Category.assoc]

omit [Finite Λ] in
/-- The adjoint step: a section `τ` whose `Lι^* ⊣ Rι_*` adjoint is the transport along `g` of the
adjoint of `τ'`, followed by `t`, is the pushforward of `τ'` along `φ` followed by `t`. -/
private lemma eq_unit_comp_map_comp_of_homEquiv {C₀ C₁ C₂ C₃ : Type*} [Category C₀]
    [Category C₁] [Category C₂] [Category C₃] {Lι' : C₁ ⥤ C₀} {Rι' : C₀ ⥤ C₁} (aι' : Lι' ⊣ Rι')
    {Lf : C₃ ⥤ C₁} {Rf : C₁ ⥤ C₃} (af : Lf ⊣ Rf) {Lφ : C₂ ⥤ C₀} {Rφ : C₀ ⥤ C₂} (aφ : Lφ ⊣ Rφ)
    {Lι : C₃ ⥤ C₂} {Rι : C₂ ⥤ C₃} (aι : Lι ⊣ Rι) {Lg : C₃ ⥤ C₀} {Rg : C₀ ⥤ C₃} (ag : Lg ⊣ Rg)
    (cU₁ : Lg ≅ Lf ⋙ Lι') (cR₁ : Rι' ⋙ Rf ≅ Rg)
    (hcR₁ : cR₁.inv = conjugateEquiv ag (af.comp aι') cU₁.inv)
    (cU₂ : Lg ≅ Lι ⋙ Lφ) (cR₂ : Rφ ⋙ Rι ≅ Rg)
    (hcR₂ : cR₂.inv = conjugateEquiv ag (aι.comp aφ) cU₂.inv)
    {e₀ : C₀} {e₁ : C₁} {e₂ : C₂} {e₃ : C₃}
    (εf : Lf.obj e₃ ⟶ e₁) (ει' : Lι'.obj e₁ ⟶ e₀) (εφ : Lφ.obj e₂ ⟶ e₀) (ει : Lι.obj e₃ ≅ e₂)
    (εg : Lg.obj e₃ ⟶ e₀) (h₁ : cU₁.hom.app e₃ ≫ Lι'.map εf ≫ ει' = εg)
    (h₂ : cU₂.hom.app e₃ ≫ Lφ.map ει.hom ≫ εφ = εg)
    {ω₀ : C₀} {ω₂ : C₂} (t : Rφ.obj ω₀ ⟶ ω₂) (τ' : e₀ ⟶ ω₀) (τ : e₂ ⟶ ω₂)
    (P' : e₁ ⟶ Rι'.obj ω₀) (hP' : P' = aι'.homEquiv _ _ (ει' ≫ τ'))
    (P : e₃ ⟶ Rι.obj ω₂) (hP : P = aι.homEquiv _ _ (ει.hom ≫ τ))
    (key : P = af.unit.app e₃ ≫ Rf.map (εf ≫ P') ≫ cR₁.hom.app ω₀ ≫ cR₂.inv.app ω₀ ≫
      Rι.map t) :
    τ = aφ.unit.app e₂ ≫ Rφ.map (εφ ≫ τ') ≫ t := by
  have hA := Adjunction.unit_map_comp_unit_map aι' af ag cU₁ cR₁ hcR₁ εf (ει' ≫ τ') (εg ≫ τ')
    (by rw [reassoc_of% h₁])
  have hB := Adjunction.unit_map_comp_unit_map aφ aι ag cU₂ cR₂ hcR₂ ει.hom (εφ ≫ τ') (εg ≫ τ')
    (by rw [reassoc_of% h₂])
  have hmain : aι.homEquiv _ _ (ει.hom ≫ aφ.unit.app e₂ ≫ Rφ.map (εφ ≫ τ') ≫ t) = P := by
    rw [key, hP', Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    simp only [Functor.map_comp, Category.assoc] at hA hB ⊢
    rw [reassoc_of% hB, reassoc_of% hA, Iso.inv_hom_id_app_assoc]
  rw [hP] at hmain
  have := congrArg (ει.inv ≫ ·) ((aι.homEquiv _ _).injective hmain)
  simpa using this.symm

include wι in
/-- **Proper pushforward of trace classes**, from the kernel step: if the kernel class of `c` is
the transport along `g` of the kernel class of `c'`, followed by the kernel exchange, then the
trace class of `c` is the pushforward along the proper morphism of fixed schemes `φ` of the trace
class of `c'`: `Tr_c(u) = φ_* Tr_c'(u')`. -/
theorem traceClass_eq_pushforward_of_kernelClass [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) T M)
    (hKS : c.kernelClass hK =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app (𝟙_ _) ≫
        (R((g)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom ≫ c'.kernelClass hM) ≫
        c.kernelExchange c' g hf wc) :
    c.traceClass hK =
      BorelMooreSection.pushforward (aF := c.fixedSchemeHom) φ
        (BorelMooreSection.ofEq (comp_fixedSchemeHom_of_proj c c' hf wd).symm
          (c'.traceClass hM)) := by
  have hε₁ := leftDerivedUpperStarComp_hom_app_unit (ModuleCat.{u + 1} Λ)
    (fixedSchemeι aT c'.c₁ c'.c₂ c'.w) g _ rfl
  have hε₂ := leftDerivedUpperStarComp_hom_app_unit (ModuleCat.{u + 1} Λ) φ
    (fixedSchemeι a c.c₁ c.c₂ c.w) _ wι.symm
  simp only [← leftDerivedUpperStarUnitIso_hom_eq_η] at hε₁ hε₂
  rw [BorelMooreSection.pushforward_ofEq φ (comp_fixedSchemeHom_of_proj c c' hf wd)]
  exact eq_unit_comp_map_comp_of_homEquiv
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (fixedSchemeι aT c'.c₁ c'.c₂ c'.w))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) φ)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (fixedSchemeι a c.c₁ c.c₂ c.w))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (fixedSchemeι aT c'.c₁ c'.c₂ c'.w ≫ g))
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (fixedSchemeι aT c'.c₁ c'.c₂ c'.w) g _ rfl)
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ)
      (fixedSchemeι aT c'.c₁ c'.c₂ c'.w) g _ rfl) rfl
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ (fixedSchemeι a c.c₁ c.c₂ c.w) _ wι.symm)
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) φ (fixedSchemeι a c.c₁ c.c₂ c.w) _
      wι) rfl
    _ _ _ _ _ hε₁ hε₂ _ _ _ _ (c'.mate_comp_traceMap_eq_homEquiv hM) _
    (c.mate_comp_traceMap_eq_homEquiv hK)
    (mate_comp_traceMap_of_kernelClass c c' g hf wc φ wι wd hK hM hKS)

end Pushforward

/-! ### The kernel step for graph correspondences -/

section Graph

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} {f : T ⟶ X}
  {h : X ⟶ X} {h' : T ⟶ T} [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a]
  [IsSeparated aT] [LocallyOfFiniteType aT] [QuasiCompact aT] [IsProper f]
  [HasInvertibleExponent Λ (Spec (.of Ω))]
  {M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (hf : f ≫ a = aT) (hh : h ≫ a = a) (hh' : h' ≫ aT = aT) (w : h' ≫ f = f ≫ h)
  (ψ' : (L((h')^*[ModuleCat.{u + 1} Λ])).obj M ⟶ M)
  (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) T M)
  (hfM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))

/-- The graph correspondence `(𝟙, h)` with the pushforward coefficient `f_* ψ'`. -/
local notation "𝔠" => graphOfLeftDerived h hh (graphPushforwardCoeff w ψ')

/-- The graph correspondence `(𝟙, h')` with the coefficient `ψ'`. -/
local notation "𝔠'" => graphOfLeftDerived h' hh' ψ'

/-- The scheme `X` of the correspondence `(𝟙, h)`. -/
local notation "𝒳" => CohomologicalCorrespondence.C
  (graphOfLeftDerived h hh (graphPushforwardCoeff w ψ'))

/-- The scheme `T` of the correspondence `(𝟙, h')`. -/
local notation "𝒯" => CohomologicalCorrespondence.C (graphOfLeftDerived h' hh' ψ')

/-- **The kernel step of the proper pushforward of trace classes, for graph correspondences**:
for `f : T ⟶ X` proper over `Ω`, `h' ≫ f = f ≫ h` and `ψ' : Lh'^* M ⟶ M`, the kernel class
`Λ_X ⟶ Rs^! (K' ⊠ 𝔻 K') ⟶ Rs^! RΔ_* ω_X` of the pushforward coefficient `f_* ψ'` on `K' = Rf_* M`
along the support `s = (𝟙, h)` is the transport along `f` of the kernel class of `ψ'`, followed by
the kernel exchange of the square `f ≫ s = s' ≫ (f × f)`:
```
Λ_X ⟶ Rf_* Λ_T ⟶ Rf_* Rs'^! RΔ_{T*} ω_T --E--> Rs^! R(f × f)_* RΔ_{T*} ω_T
  ≅ Rs^! RΔ_{X*} Rf_* ω_T --Rs^! RΔ_{X*} τ_f--> Rs^! RΔ_{X*} ω_X.
```
-/
theorem kernelClass_graphPushforwardCoeff :
    (𝔠).kernelClass hfM =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (Z := 𝒯) (Y := 𝒳) f).unit.app
          (𝟙_ _) ≫
        (R(lowerStar (ModuleCat.{u + 1} Λ) (Z := 𝒯) (Y := 𝒳) f)).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (Z := 𝒯) (Y := 𝒳) f).hom ≫
            (𝔠').kernelClass hM) ≫
        (𝔠).kernelExchange 𝔠' f hf (support_graph_comp_prodMap hf hh hh' w _ _) := by
  sorry

end Graph

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
