/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateComp
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalTermPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LowerShriekTrace
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.OpenClosedPieces
import WeilConjectures.Tactic.TransportExact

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
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelExchange_comp_traceMapTail`). It
  is deduced from the *transpose of dual base change*: for a cartesian square
  `ι ≫ c = d ≫ Δ`, the `Rc_! ⊣ Rc^!` adjoint of the inverse of
  `Rc^! RΔ_* ω_X ≅ Rι_* Rd^! ω_X ≅ Rι_* ω_F` is the composition law of the square followed by the
  trace of `d`
  (`AlgebraicGeometry.Etale.lowerShriek_map_baseChangeTail_comp_baseChangeTailTranspose`), and
  from the *trace cube*, an identity between composition laws of the lower shriek and traces
  (`AlgebraicGeometry.Etale.rightDerivedLowerStarLowerShriekSquare_comp_baseChangeTailTranspose`),
  read on lower shrieks through `Rp_! ≅ Rp_*` for the proper maps, where it is
  `AlgebraicGeometry.Etale.rightDerivedLowerShriekSquareIso_trace_cube`.

## Main definitions

- `AlgebraicGeometry.Etale.rightDerivedLowerStarUpperShriekExchange`: the exchange map
  `Rg_* Rs'^! ⟶ Rs^! Rq_*` of a commutative square `g ≫ s = s' ≫ q` with `g` and `q` proper.
- `AlgebraicGeometry.Etale.baseChangeTail`, `AlgebraicGeometry.Etale.baseChangeTailTranspose`:
  the tail of dual base change of a square and its transpose.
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
through the compatibility of the units of `g ≫ ι` and `ι' ≫ φ`. The tails of dual base change
and the trace cube are stated for variable squares and specialised to the fixed squares, which
keeps the specialisations syntactic. The diagonal is taken with target `pullback a a`, the target of
the support (`AlgebraicGeometry.Etale.productDiagonal`): `pullback.diagonal a` has target
`pullback.diagonalObj a`, which is `pullback a a` only after unfolding, and the kernel then times
out on instantiating the generic lemmas at the fixed squares.

The trace cube is reduced to lower shrieks by an abstract lemma over arbitrary functors and
isomorphisms `σ : S ≅ P` (`traceCube_aux`), instantiated with `Rp_! ≅ Rp_*`: unfolding the
composition law of a square of direct images directly makes the kernel time out.

The kernel step for graph correspondences is not yet proved. The intended proof: by the Künneth
formula for `f × f` and the exchange `𝔻 Rf_* ≅ Rf_* 𝔻`, the map `Rc_! Λ ⟶ K' ⊠ 𝔻 K'` adjoint to
the kernel class of `f_* ψ'` is the pushforward of the one of `ψ'` (both are computed by the
projection formulas for `c₁ = 𝟙` and `c₁' = 𝟙`), and the evaluation `e_{K'}` is the pushforward
of `e_M` followed by the trace of `f`, as the exchange `𝔻 Rf_* ≅ Rf_* 𝔻` is defined by the trace
of `f`. Both kernel classes pass through the Künneth–Verdier isomorphism
`AlgebraicGeometry.Etale.kunnethVerdierIso`, so the first identity needs its compatibility with
the direct image along `f × f`, which the library does not have yet.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

/-- The diagonal `X ⟶ X ×_S X` of a morphism `a : X ⟶ S`, as a morphism to `pullback a a`, the
target of the supports of correspondences, rather than to `pullback.diagonalObj a`. -/
noncomputable abbrev productDiagonal {X S : Scheme.{u}} (a : X ⟶ S) : X ⟶ pullback a a :=
  pullback.diagonal a

/-! ### The exchange map of a square -/

section Exchange

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {C C' P P' : Scheme.{u}} {s : C ⟶ P}
  {s' : C' ⟶ P'} {g : C' ⟶ C} {q : P' ⟶ P} [IsProper g] [IsProper q] [HasCompactification s]
  [HasCompactification s'] [HasCompactification (g ≫ s)] [QuasiCompact (g ≫ s)]
  [HasCompactification (s' ≫ q)] [QuasiCompact (s' ≫ q)]

/-- The composition law `Rs_! Rg_* ≅ Rs_! Rg_! ≅ R(g ≫ s)_! = R(s' ≫ q)_! ≅ Rq_! Rs'_! ≅ Rq_* Rs'_!`
of a commutative square `g ≫ s = s' ≫ q` with `g` and `q` proper. -/
noncomputable def rightDerivedLowerStarLowerShriekSquare (w : g ≫ s = s' ≫ q) :
    R((g)_*[ModuleCat.{u + 1} Λ]) ⋙ R(s)_![ModuleCat.{u + 1} Λ] ⟶
      R(s')_![ModuleCat.{u + 1} Λ] ⋙ R((q)_*[ModuleCat.{u + 1} Λ]) :=
  Functor.whiskerRight
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g).inv
      (R(s)_![ModuleCat.{u + 1} Λ]) ≫
    (rightDerivedLowerShriekSquareIso Λ w).hom ≫
    Functor.whiskerLeft (R(s')_![ModuleCat.{u + 1} Λ])
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) q).hom

/-- The *exchange map* `Rg_* Rs'^! ⟶ Rs^! Rq_*` of a commutative square `g ≫ s = s' ≫ q` with
`g` and `q` proper: the mate, under `Rs'_! ⊣ Rs'^!` and `Rs_! ⊣ Rs^!`, of the composition law
`AlgebraicGeometry.Etale.rightDerivedLowerStarLowerShriekSquare`. -/
noncomputable def rightDerivedLowerStarUpperShriekExchange (w : g ≫ s = s' ≫ q) :
    R(s')^![Λ] ⋙ R((g)_*[ModuleCat.{u + 1} Λ]) ⟶ R((q)_*[ModuleCat.{u + 1} Λ]) ⋙ R(s)^![Λ] :=
  mateEquiv (rightDerivedUpperShriekAdjunction Λ s') (rightDerivedUpperShriekAdjunction Λ s)
    (rightDerivedLowerStarLowerShriekSquare Λ w)

end Exchange

/-! ### The transpose of dual base change -/

section DualBaseChange

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {F C X P : Scheme.{u}} {ι : F ⟶ C}
  {d : F ⟶ X} {c : C ⟶ P} {Δ : X ⟶ P} [IsProper ι] [IsProper Δ] [HasCompactification c]
  [QuasiCompact c] [HasCompactification d] [QuasiCompact d] [HasCompactification (ι ≫ c)]
  [QuasiCompact (ι ≫ c)] [HasCompactification (d ≫ Δ)] [QuasiCompact (d ≫ Δ)]

/-- **The transpose of dual base change**: for a cartesian square `ι ≫ c = d ≫ Δ` with `ι` and
`Δ` proper, the `Rc_! ⊣ Rc^!` adjoint of the dual base change `Rι_* Rd^! N ⟶ Rc^! RΔ_* N` is the
composition law of the square followed by the counit of `Rd_! ⊣ Rd^!`:
```
Rc_! Rι_* Rd^! N ≅ Rc_! Rι_! Rd^! N ≅ RΔ_! Rd_! Rd^! N ⟶ RΔ_! N ≅ RΔ_* N.
``` -/
theorem homEquiv_symm_rightDerivedUpperShriekLowerStarBaseChangeMap_app
    (sq : IsPullback ι d c Δ) (N : DerivedCategory (Sheaf X.smallEtaleTopology
      (ModuleCat.{u + 1} Λ))) :
    ((rightDerivedUpperShriekAdjunction Λ c).homEquiv _ _).symm
        ((rightDerivedUpperShriekLowerStarBaseChangeMap Λ sq).app N) =
      (R(c)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι).inv.app
            ((R(d)^![Λ]).obj N)) ≫
        (rightDerivedLowerShriekSquareIso Λ sq.w).hom.app ((R(d)^![Λ]).obj N) ≫
        (R(Δ)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedUpperShriekAdjunction Λ d).counit.app N) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) Δ).hom.app N := by
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  have key := mateEquiv_rightDerivedLowerShriekBaseChangeMap_of_isProper Λ sq
  have hEx : rightDerivedLowerShriekBaseChangeMap Λ sq =
      (mateEquiv ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) ι).ofNatIsoRight
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι).symm)
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ).ofNatIsoRight
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) Δ).symm)).symm
        (rightDerivedLowerShriekSquareIso Λ sq.w).hom := by
    rw [Equiv.eq_symm_apply, CategoryTheory.mateEquiv_ofNatIsoRight, key]
    ext X
    simp [rightDerivedLowerShriekSquareIso]
  have h₁ := Adjunction.homEquiv_symm_conjugateIsoEquiv_inv_app
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) ι)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) Δ)
    (rightDerivedUpperShriekAdjunction Λ c) (rightDerivedUpperShriekAdjunction Λ d)
    (rightDerivedLowerShriekSquareIso Λ sq.w) (rightDerivedLowerShriekBaseChangeMap Λ sq) hEx N
  rw [conjugateIsoEquiv_apply_inv, Iso.symm_inv, asIso_hom] at h₁
  transport_exact h₁

omit [Finite Λ] in
/-- The transpose of an inverse dual base change, abstractly. -/
private lemma lowerShriek_map_inv_comp_transpose {CC CF CX CP : Type*} [Category CC] [Category CF]
    [Category CX] [Category CP] {Lc : CC ⥤ CP} {Rc : CP ⥤ CC} (Ac : Lc ⊣ Rc) {Ld : CF ⥤ CX}
    {Rd : CX ⥤ CF} (Ad : Ld ⊣ Rd) {Lι Sι : CF ⥤ CC} (σι : Lι ≅ Sι) {LΔ SΔ : CX ⥤ CP}
    (σΔ : LΔ ≅ SΔ) (Sq : Lι ⋙ Lc ≅ Ld ⋙ LΔ) {N : CX} {ωF : CF}
    (B : (Rd ⋙ Sι).obj N ⟶ (SΔ ⋙ Rc).obj N) (B' : (SΔ ⋙ Rc).obj N ⟶ (Rd ⋙ Sι).obj N)
    (hB : B' ≫ B = 𝟙 _) (e : Rd.obj N ≅ ωF)
    (h₁ : (Ac.homEquiv _ _).symm B = Lc.map (σι.inv.app (Rd.obj N)) ≫ Sq.hom.app (Rd.obj N) ≫
      LΔ.map (Ad.counit.app N) ≫ σΔ.hom.app N)
    (t : Rc.obj (SΔ.obj N) ⟶ Sι.obj ωF)
    (ht : t = (B' ≫ Sι.map e.hom : Rc.obj (SΔ.obj N) ⟶ Sι.obj ωF))
    (θ : Lc.obj (Sι.obj ωF) ⟶ SΔ.obj N) (hθ : θ = (Lc.map (σι.inv.app ωF) ≫ Sq.hom.app ωF ≫
        LΔ.map (Ld.map e.inv ≫ Ad.counit.app N) ≫ σΔ.hom.app N : Lc.obj (Sι.obj ωF) ⟶ SΔ.obj N)) :
    Lc.map t ≫ θ = Ac.counit.app (SΔ.obj N) := by
  subst ht hθ
  have n1 := σι.inv.naturality e.hom
  have n2 := Sq.hom.naturality e.hom
  simp only [Functor.comp_map] at n2
  rw [Adjunction.homEquiv_counit] at h₁
  simp only [Functor.map_comp, Category.assoc]
  rw [← Lc.map_comp_assoc (Sι.map e.hom), n1, Lc.map_comp_assoc, reassoc_of% n2,
    ← LΔ.map_comp_assoc (Ld.map e.hom), ← Ld.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, ← h₁,
    ← Lc.map_comp_assoc, hB]
  simp


variable {ωX : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  {ωF : DerivedCategory (Sheaf F.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- The *tail of dual base change* `Rc^! RΔ_* ω_X ≅ Rι_* Rd^! ω_X ≅ Rι_* ω_F` of a cartesian square
`ι ≫ c = d ≫ Δ`, for an isomorphism `e : Rd^! ω_X ≅ ω_F`. -/
noncomputable def baseChangeTail (sq : IsPullback ι d c Δ) (e : (R(d)^![Λ]).obj ωX ≅ ωF) :
    (R(c)^![Λ]).obj ((R((Δ)_*[ModuleCat.{u + 1} Λ])).obj ωX) ⟶
      (R((ι)_*[ModuleCat.{u + 1} Λ])).obj ωF :=
  ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).app ωX).hom ≫
    (R((ι)_*[ModuleCat.{u + 1} Λ])).map e.hom

/-- The *transpose of the tail of dual base change*
`Rc_! Rι_* ω_F ≅ Rc_! Rι_! ω_F ≅ RΔ_! Rd_! ω_F ≅ RΔ_! Rd_! Rd^! ω_X ⟶ RΔ_! ω_X ≅ RΔ_* ω_X`: the
composition law of the square followed by the counit of `Rd_! ⊣ Rd^!`. -/
noncomputable def baseChangeTailTranspose (w : ι ≫ c = d ≫ Δ)
    (e : (R(d)^![Λ]).obj ωX ≅ ωF) :
    (R(c)_![ModuleCat.{u + 1} Λ]).obj ((R((ι)_*[ModuleCat.{u + 1} Λ])).obj ωF) ⟶
      (R((Δ)_*[ModuleCat.{u + 1} Λ])).obj ωX :=
  (R(c)_![ModuleCat.{u + 1} Λ]).map
      ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι).inv.app ωF) ≫
    (rightDerivedLowerShriekSquareIso Λ w).hom.app ωF ≫
    (R(Δ)_![ModuleCat.{u + 1} Λ]).map ((R(d)_![ModuleCat.{u + 1} Λ]).map e.inv ≫
      (rightDerivedUpperShriekAdjunction Λ d).counit.app ωX) ≫
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) Δ).hom.app ωX

/-- The transpose of the tail of dual base change is the `Rc_! ⊣ Rc^!` adjoint of the inverse of
the tail: `Rc_!` of the tail followed by the transpose is the counit. -/
theorem lowerShriek_map_baseChangeTail_comp_baseChangeTailTranspose
    (sq : IsPullback ι d c Δ) (e : (R(d)^![Λ]).obj ωX ≅ ωF) :
    (R(c)_![ModuleCat.{u + 1} Λ]).map (baseChangeTail Λ sq e) ≫ baseChangeTailTranspose Λ sq.w e =
      (rightDerivedUpperShriekAdjunction Λ c).counit.app _ :=
  lowerShriek_map_inv_comp_transpose (rightDerivedUpperShriekAdjunction Λ c)
    (rightDerivedUpperShriekAdjunction Λ d)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) Δ)
    (rightDerivedLowerShriekSquareIso Λ sq.w) _ _
    ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).hom_inv_id_app _) e
    (homEquiv_symm_rightDerivedUpperShriekLowerStarBaseChangeMap_app Λ sq ωX)
    (baseChangeTail Λ sq e) rfl (baseChangeTailTranspose Λ sq.w e) rfl
end DualBaseChange

/-! ### The trace cube -/

/-- The trace cube, abstractly: the cube of lower shrieks, read through `σ : S ≅ P` on the
lower stars of the proper maps. -/
private lemma traceCube_aux {𝒜F' 𝒜C' 𝒜T 𝒜P' 𝒜F 𝒜C 𝒜X 𝒜P : Type*} [Category 𝒜F'] [Category 𝒜C']
    [Category 𝒜T] [Category 𝒜P'] [Category 𝒜F] [Category 𝒜C] [Category 𝒜X] [Category 𝒜P]
    {Sc : 𝒜C ⥤ 𝒜P} {Sc' : 𝒜C' ⥤ 𝒜P'} {Pg Sg : 𝒜C' ⥤ 𝒜C} {Pq Sq : 𝒜P' ⥤ 𝒜P}
    {Pι' Sι' : 𝒜F' ⥤ 𝒜C'} {PΔ' SΔ' : 𝒜T ⥤ 𝒜P'} {Sd' : 𝒜F' ⥤ 𝒜T} {PΔ SΔ : 𝒜X ⥤ 𝒜P}
    {Pf Sf : 𝒜T ⥤ 𝒜X} {PΔ'q SΔ'q : 𝒜T ⥤ 𝒜P} {Pι Sι : 𝒜F ⥤ 𝒜C} {Pφ Sφ : 𝒜F' ⥤ 𝒜F}
    {Sd : 𝒜F ⥤ 𝒜X} {Pι'g Sι'g : 𝒜F' ⥤ 𝒜C}
    (σg : Sg ≅ Pg) (σq : Sq ≅ Pq) (σι' : Sι' ≅ Pι') (σΔ' : SΔ' ≅ PΔ') (σΔ : SΔ ≅ PΔ)
    (σf : Sf ≅ Pf) (σΔ'q : SΔ'q ≅ PΔ'q) (σι : Sι ≅ Pι) (σφ : Sφ ≅ Pφ) (σι'g : Sι'g ≅ Pι'g)
    (Sqc : Sg ⋙ Sc ≅ Sc' ⋙ Sq) (Sqw' : Sι' ⋙ Sc' ≅ Sd' ⋙ SΔ') (Sqw : Sι ⋙ Sc ≅ Sd ⋙ SΔ)
    (Ξ : Pg ⋙ Sc ⟶ Sc' ⋙ Pq)
    (hΞ : Ξ = Functor.whiskerRight σg.inv Sc ≫ Sqc.hom ≫ Functor.whiskerLeft Sc' σq.hom)
    {ω' : 𝒜F'} {ωT : 𝒜T} {ωF : 𝒜F} {ωX : 𝒜X}
    {Z' : 𝒜T} {Z : 𝒜X} (a₁ : Sd'.obj ω' ⟶ Z') (e₁ : Z' ⟶ ωT) (tf : Sf.obj ωT ⟶ ωX)
    (tφ : Sφ.obj ω' ⟶ ωF) (a₂ : Sd.obj ωF ⟶ Z) (e₂ : Z ⟶ ωX)
    (B' : Sc'.obj (Pι'.obj ω') ⟶ PΔ'.obj ωT)
    (hB' : B' = Sc'.map (σι'.inv.app ω') ≫ Sqw'.hom.app ω' ≫ SΔ'.map (a₁ ≫ e₁) ≫ σΔ'.hom.app ωT)
    (lΔ'q : PΔ' ⋙ Pq ≅ PΔ'q) (lfΔ : Pf ⋙ PΔ ≅ PΔ'q) (dtf : Pf.obj ωT ⟶ ωX)
    (τ : Pq.obj (PΔ'.obj ωT) ⟶ PΔ.obj ωX)
    (hτ : τ = lΔ'q.hom.app ωT ≫ lfΔ.inv.app ωT ≫ PΔ.map dtf)
    {Y₁ Y₂ : 𝒜P} {Y₃ Y₄ : 𝒜C} (κ₁a : Sq.obj (SΔ'.obj ωT) ⟶ Y₁) (κ₁b : Y₁ ⟶ SΔ'q.obj ωT)
    (hl1 : lΔ'q.hom.app ωT = Pq.map (σΔ'.inv.app ωT) ≫ σq.inv.app (SΔ'.obj ωT) ≫ κ₁a ≫ κ₁b ≫
      σΔ'q.hom.app ωT)
    (κ₂a : SΔ'q.obj ωT ⟶ Y₂) (κ₂b : Y₂ ⟶ SΔ.obj (Sf.obj ωT))
    (hl2 : lfΔ.inv.app ωT = σΔ'q.inv.app ωT ≫ κ₂a ≫ κ₂b ≫ σΔ.hom.app (Sf.obj ωT) ≫
      PΔ.map (σf.hom.app ωT))
    (hdtf : dtf = σf.inv.app ωT ≫ tf)
    (lι'g : Pι' ⋙ Pg ≅ Pι'g) (lφι : Pφ ⋙ Pι ≅ Pι'g) (dtφ : Pφ.obj ω' ⟶ ωF)
    (κ₃a : Sg.obj (Sι'.obj ω') ⟶ Y₃) (κ₃b : Y₃ ⟶ Sι'g.obj ω')
    (hl3 : lι'g.hom.app ω' = Pg.map (σι'.inv.app ω') ≫ σg.inv.app (Sι'.obj ω') ≫ κ₃a ≫ κ₃b ≫
      σι'g.hom.app ω')
    (κ₄a : Sι'g.obj ω' ⟶ Y₄) (κ₄b : Y₄ ⟶ Sι.obj (Sφ.obj ω'))
    (hl4 : lφι.inv.app ω' = σι'g.inv.app ω' ≫ κ₄a ≫ κ₄b ≫ σι.hom.app (Sφ.obj ω') ≫
      Pι.map (σφ.hom.app ω'))
    (hdtφ : dtφ = σφ.inv.app ω' ≫ tφ)
    (B : Sc.obj (Pι.obj ωF) ⟶ PΔ.obj ωX)
    (hB : B = Sc.map (σι.inv.app ωF) ≫ Sqw.hom.app ωF ≫ SΔ.map (a₂ ≫ e₂) ≫ σΔ.hom.app ωX)
    (hcube : Sqc.hom.app (Sι'.obj ω') ≫ Sq.map (Sqw'.hom.app ω') ≫ Sq.map (SΔ'.map a₁) ≫
        Sq.map (SΔ'.map e₁) ≫ κ₁a ≫ κ₁b ≫ κ₂a ≫ κ₂b ≫ SΔ.map tf =
      Sc.map κ₃a ≫ Sc.map κ₃b ≫ Sc.map κ₄a ≫ Sc.map κ₄b ≫ Sc.map (Sι.map tφ) ≫
        Sqw.hom.app ωF ≫ SΔ.map a₂ ≫ SΔ.map e₂) :
    Ξ.app (Pι'.obj ω') ≫ Pq.map B' ≫ τ =
      Sc.map (lι'g.hom.app ω' ≫ lφι.inv.app ω' ≫ Pι.map dtφ) ≫ B := by
  subst hΞ hB' hτ hB hdtf hdtφ
  rw [hl1, hl2, hl3, hl4]
  have n₁ := Sqc.hom.naturality (σι'.inv.app ω')
  have n₂ := σg.inv.naturality (σι'.inv.app ω')
  simp only [Functor.comp_map] at n₁
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_map_assoc, Iso.hom_inv_id_app_assoc]
  rw [← σq.hom.naturality_assoc, ← σq.hom.naturality_assoc, ← σq.hom.naturality_assoc,
    ← σq.hom.naturality_assoc,
    Iso.hom_inv_id_app_assoc, ← σΔ.hom.naturality, ← reassoc_of% n₁, ← Sc.map_comp_assoc, ← n₂,
    Sc.map_comp_assoc, ← Sc.map_comp_assoc (σι.hom.app _) (Pι.map tφ), ← σι.hom.naturality,
    Sc.map_comp_assoc, Iso.hom_inv_id_app_map_assoc]
  rw [reassoc_of% hcube]

section TraceCube

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {S X T F F' C C' P P' : Scheme.{u}}
  {a : X ⟶ S} {aT : T ⟶ S} {ι : F ⟶ C} {d : F ⟶ X} {c : C ⟶ P} {Δ : X ⟶ P}
  {ι' : F' ⟶ C'} {d' : F' ⟶ T} {c' : C' ⟶ P'} {Δ' : T ⟶ P'} {g : C' ⟶ C} {q : P' ⟶ P}
  {f : T ⟶ X} {φ : F' ⟶ F}

/-- The trace `RΔ_* τ_f` of a proper `f : T ⟶ X` over `S`, read through
`Rq_* RΔ'_* ≅ RΔ_* Rf_*` for `f ≫ Δ = Δ' ≫ q`:
`Rq_* RΔ'_* ω_T ≅ RΔ_* Rf_* ω_T ⟶ RΔ_* ω_X`. -/
noncomputable def dualizingComplexTraceSquare [IsProper f] [HasCompactification a]
    [HasCompactification aT] [HasCompactification (f ≫ a)] [QuasiCompact (f ≫ a)]
    (wΔ : f ≫ Δ = Δ' ≫ q) (hf : f ≫ a = aT) :
    (R((q)_*[ModuleCat.{u + 1} Λ])).obj
        ((R((Δ')_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ aT)) ⟶
      (R((Δ)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) :=
  (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) Δ' q _ rfl).hom.app _ ≫
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f Δ _ wΔ).inv.app _ ≫
    (R((Δ)_*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf)

variable [IsProper ι] [IsProper Δ] [HasCompactification c] [QuasiCompact c]
  [HasCompactification d] [QuasiCompact d] [HasCompactification (ι ≫ c)] [QuasiCompact (ι ≫ c)]
  [HasCompactification (d ≫ Δ)] [QuasiCompact (d ≫ Δ)] [IsProper ι'] [IsProper Δ']
  [HasCompactification c'] [QuasiCompact c'] [HasCompactification d'] [QuasiCompact d']
  [HasCompactification (ι' ≫ c')] [QuasiCompact (ι' ≫ c')] [HasCompactification (d' ≫ Δ')]
  [QuasiCompact (d' ≫ Δ')] [IsProper g] [IsProper q] [IsProper f] [IsProper φ]
  [HasCompactification (g ≫ c)] [QuasiCompact (g ≫ c)] [HasCompactification (c' ≫ q)]
  [QuasiCompact (c' ≫ q)] [HasCompactification a] [HasCompactification aT]
  [HasCompactification (d ≫ a)] [QuasiCompact (d ≫ a)] [HasCompactification (d' ≫ aT)]
  [QuasiCompact (d' ≫ aT)] [HasCompactification (f ≫ a)] [QuasiCompact (f ≫ a)]
  [HasCompactification (φ ≫ d ≫ a)] [QuasiCompact (φ ≫ d ≫ a)] [QuasiCompact a]

/-- **The trace cube**: for squares `ι ≫ c = d ≫ Δ` and `ι' ≫ c' = d' ≫ Δ'` and proper maps
`(φ, g, f, q)` between them, the composition law of the square `g ≫ c = c' ≫ q`, followed by
the transpose of the tail of dual base change of the second square and the trace of `f`, is the
transport of the trace of `φ` followed by the transpose of the tail of dual base change of the
first square, as maps `Rc_! Rg_* Rι'_* ω_F' ⟶ RΔ_* ω_X`. -/
theorem rightDerivedLowerStarLowerShriekSquare_comp_baseChangeTailTranspose
    (wc : g ≫ c = c' ≫ q) (w : ι ≫ c = d ≫ Δ) (w' : ι' ≫ c' = d' ≫ Δ')
    (wΔ : f ≫ Δ = Δ' ≫ q) (wι : φ ≫ ι = ι' ≫ g) (wd : φ ≫ d = d' ≫ f) (hf : f ≫ a = aT) :
    (rightDerivedLowerStarLowerShriekSquare Λ wc).app
        ((R((ι')_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (d' ≫ aT))) ≫
      (R((q)_*[ModuleCat.{u + 1} Λ])).map (baseChangeTailTranspose Λ w'
        (rightDerivedUpperShriekDualizingComplexIso Λ d' aT
          (rightDerivedLowerShriekCompIso Λ d' aT))) ≫
      dualizingComplexTraceSquare Λ wΔ hf =
    (R(c)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) ι' g _ rfl).hom.app _ ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) φ ι _ wι).inv.app _ ≫
        (R((ι)_*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ φ (d ≫ a) (by rw [reassoc_of% wd, hf]))) ≫
      baseChangeTailTranspose Λ w (rightDerivedUpperShriekDualizingComplexIso Λ d a
        (rightDerivedLowerShriekCompIso Λ d a)) := by
  have : HasCompactification (d' ≫ f) := HasCompactification.comp_of_isProper d' f
  have : HasCompactification (φ ≫ d) := .of_eq wd.symm
  have : HasCompactification ((ι' ≫ c') ≫ q) := HasCompactification.comp_of_isProper _ q
  have : HasCompactification (ι' ≫ g ≫ c) :=
    .of_eq (by rw [Category.assoc, ← wc] : (ι' ≫ c') ≫ q = ι' ≫ g ≫ c)
  have hcube := rightDerivedLowerShriekSquareIso_trace_cube Λ wc w w' wΔ wι wd hf
    (by rw [reassoc_of% wd, hf])
  rw [lowerShriekDualizingComplexTrace_eq_map_comp_counit,
    lowerShriekDualizingComplexTrace_eq_map_comp_counit] at hcube
  have hΔ : (rightDerivedLowerShriekSquareIso Λ wΔ).inv.app (dualizingComplex Λ aT) =
      (rightDerivedLowerShriekCompIso Λ Δ' q).inv.app _ ≫
        (rightDerivedLowerShriekCongrIso Λ (rfl : Δ' ≫ q = Δ' ≫ q)).hom.app _ ≫
        (rightDerivedLowerShriekCongrIso Λ wΔ).inv.app _ ≫
        (rightDerivedLowerShriekCompIso Λ f Δ).hom.app _ := by
    simp [rightDerivedLowerShriekSquareIso]
  have hι : (rightDerivedLowerShriekCompIso Λ ι' g).inv.app (dualizingComplex Λ (d' ≫ aT)) ≫
      (rightDerivedLowerShriekCongrIso Λ wι).inv.app _ =
      (rightDerivedLowerShriekCompIso Λ ι' g).inv.app _ ≫
        (rightDerivedLowerShriekCongrIso Λ (rfl : ι' ≫ g = ι' ≫ g)).hom.app _ ≫
        (rightDerivedLowerShriekCongrIso Λ wι).inv.app _ := by
    simp
  rw [hΔ, reassoc_of% hι] at hcube
  simp only [Functor.map_comp, Category.assoc] at hcube
  have key := traceCube_aux
    (ω' := dualizingComplex Λ (d' ≫ aT)) (ωT := dualizingComplex Λ aT)
    (ωF := dualizingComplex Λ (d ≫ a)) (ωX := dualizingComplex Λ a)
    (Z' := (R(d')_![ModuleCat.{u + 1} Λ]).obj ((R(d')^![Λ]).obj (dualizingComplex Λ aT)))
    (Z := (R(d)_![ModuleCat.{u + 1} Λ]).obj ((R(d)^![Λ]).obj (dualizingComplex Λ a)))
    (σg := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g)
    (σq := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) q)
    (σι' := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι')
    (σΔ' := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) Δ')
    (σΔ := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) Δ)
    (σf := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f)
    (σΔ'q := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (Δ' ≫ q))
    (σι := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι)
    (σφ := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) φ)
    (σι'g := rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (ι' ≫ g))
    (Sqc := rightDerivedLowerShriekSquareIso Λ wc) (Sqw' := rightDerivedLowerShriekSquareIso Λ w')
    (Sqw := rightDerivedLowerShriekSquareIso Λ w)
    (Ξ := rightDerivedLowerStarLowerShriekSquare Λ wc) (hΞ := rfl)
    (a₁ := (R(d')_![ModuleCat.{u + 1} Λ]).map (rightDerivedUpperShriekDualizingComplexIso Λ d' aT
        (rightDerivedLowerShriekCompIso Λ d' aT)).inv)
    (e₁ := (rightDerivedUpperShriekAdjunction Λ d').counit.app (dualizingComplex Λ aT))
    (tf := lowerShriekDualizingComplexTrace Λ f a hf)
    (tφ := lowerShriekDualizingComplexTrace Λ φ (d ≫ a) (by rw [reassoc_of% wd, hf]))
    (a₂ := (R(d)_![ModuleCat.{u + 1} Λ]).map (rightDerivedUpperShriekDualizingComplexIso Λ d a
        (rightDerivedLowerShriekCompIso Λ d a)).inv)
    (e₂ := (rightDerivedUpperShriekAdjunction Λ d).counit.app (dualizingComplex Λ a))
    (B' := baseChangeTailTranspose Λ w' (rightDerivedUpperShriekDualizingComplexIso Λ d' aT
          (rightDerivedLowerShriekCompIso Λ d' aT))) (hB' := rfl)
    (lΔ'q := rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) Δ' q _ rfl)
    (lfΔ := rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f Δ _ wΔ)
    (dtf := dualizingComplexTrace Λ f a hf)
    (τ := dualizingComplexTraceSquare Λ wΔ hf) (hτ := rfl)
    (hl1 := rightDerivedLowerStarCompIsoOfComp_hom_app_eq Λ Δ' q _ rfl _)
    (hl2 := rightDerivedLowerStarCompIsoOfComp_inv_app_eq Λ f Δ _ wΔ _)
    (hdtf := dualizingComplexTrace_eq_lowerShriekDualizingComplexTrace Λ f a hf)
    (lι'g := rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) ι' g _ rfl)
    (lφι := rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) φ ι _ wι)
    (dtφ := dualizingComplexTrace Λ φ (d ≫ a) (by rw [reassoc_of% wd, hf]))
    (hl3 := rightDerivedLowerStarCompIsoOfComp_hom_app_eq Λ ι' g _ rfl _)
    (hl4 := rightDerivedLowerStarCompIsoOfComp_inv_app_eq Λ φ ι _ wι _)
    (hdtφ := dualizingComplexTrace_eq_lowerShriekDualizingComplexTrace Λ φ (d ≫ a) _)
    (B := baseChangeTailTranspose Λ w (rightDerivedUpperShriekDualizingComplexIso Λ d a
        (rightDerivedLowerShriekCompIso Λ d a))) (hB := rfl)
    (hcube := by transport_exact hcube)
  transport_exact key

end TraceCube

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
    f ≫ productDiagonal a = productDiagonal aT ≫ prodMap a aT hf := by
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
      ((R((productDiagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) :=
  c.mate ≫ (c.verdierDualityIso hK).hom ≫ (R(c.support)^![Λ]).map (evaluationKernel a K)

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] in
/-- The fixed square of a correspondence is cartesian, through its support. -/
lemma isPullback_fixedScheme_support :
    IsPullback (fixedSchemeι a c.c₁ c.c₂ c.w) (fixedSchemeProj a c.c₁ c.c₂ c.w) c.support
      (productDiagonal a) :=
  isPullback_fixedScheme a c.c₁ c.c₂ c.w

/-- The composition isomorphism `Rd^! ω_X ≅ ω_Fix(c)` of the dualizing complexes, along the
projection `d : Fix(c) ⟶ X`. -/
noncomputable def fixedSchemeDualizingIso :
    (R(fixedSchemeProj a c.c₁ c.c₂ c.w)^![Λ]).obj (dualizingComplex Λ a) ≅
      dualizingComplex Λ c.fixedSchemeHom :=
  rightDerivedUpperShriekDualizingComplexIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a
    (rightDerivedLowerShriekCompIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a)

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] in
/-- The fixed square `ι ≫ c = d ≫ Δ` of a correspondence. -/
lemma fixedSchemeι_comp_support :
    fixedSchemeι a c.c₁ c.c₂ c.w ≫ c.support =
      fixedSchemeProj a c.c₁ c.c₂ c.w ≫ productDiagonal a :=
  (isPullback_fixedScheme a c.c₁ c.c₂ c.w).w

instance : QuasiCompact c.support :=
  HasCompactification.quasiCompact_of_locallyOfFiniteType _ (pullback.fst a a ≫ a)

instance : HasCompactification (fixedSchemeι a c.c₁ c.c₂ c.w ≫ c.support) :=
  HasCompactification.of_comp_eq _ c.fixedSchemeHom (pullback.fst a a ≫ a)
    (by rw [fixedSchemeHom_eq_ι_comp_support, Category.assoc])

instance : QuasiCompact (fixedSchemeι a c.c₁ c.c₂ c.w ≫ c.support) :=
  HasCompactification.quasiCompact_of_locallyOfFiniteType _ (pullback.fst a a ≫ a)

instance : HasCompactification (fixedSchemeProj a c.c₁ c.c₂ c.w ≫ productDiagonal a) :=
  HasCompactification.of_eq c.fixedSchemeι_comp_support

instance : QuasiCompact (fixedSchemeProj a c.c₁ c.c₂ c.w ≫ productDiagonal a) := by
  rw [← c.fixedSchemeι_comp_support]
  infer_instance

/-- The *tail of the trace morphism* `Rc^! RΔ_* ω_X ≅ Rι_* Rd^! ω_X ≅ Rι_* ω_Fix(c)`: dual base
change in the cartesian fixed square and the composition isomorphism of the dualizing
complexes. -/
noncomputable def traceMapTail :
    (R(c.support)^![Λ]).obj
        ((R((productDiagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) ⟶
      (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ c.fixedSchemeHom) :=
  baseChangeTail Λ c.isPullback_fixedScheme_support c.fixedSchemeDualizingIso

instance : IsIso c.traceMapTail := by
  unfold traceMapTail baseChangeTail
  infer_instance

/-- The *transpose of the tail of the trace morphism*
`Rc_! Rι_* ω_Fix(c) ≅ Rc_! Rι_! ω_Fix(c) ≅ RΔ_! Rd_! ω_Fix(c) ⟶ RΔ_! ω_X ≅ RΔ_* ω_X`: the
composition law of the fixed square followed by the trace of `d : Fix(c) ⟶ X`. -/
noncomputable def traceMapTailTranspose :
    (R(c.support)_![ModuleCat.{u + 1} Λ]).obj
        ((R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).obj
          (dualizingComplex Λ c.fixedSchemeHom)) ⟶
      (R((productDiagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) :=
  baseChangeTailTranspose Λ c.fixedSchemeι_comp_support c.fixedSchemeDualizingIso

/-- **The transpose of the tail of the trace morphism**: the `Rc_! ⊣ Rc^!` adjoint of the inverse
of the tail of the trace morphism is the composition law of the fixed square followed by the
trace of `d`, that is, `Rc_!` of the tail followed by the transpose is the counit. -/
lemma lowerShriek_map_traceMapTail_comp_traceMapTailTranspose :
    (R(c.support)_![ModuleCat.{u + 1} Λ]).map c.traceMapTail ≫ c.traceMapTailTranspose =
      (rightDerivedUpperShriekAdjunction Λ c.support).counit.app _ :=
  lowerShriek_map_baseChangeTail_comp_baseChangeTailTranspose Λ _ _

/-- The mate of the coefficient followed by the trace morphism is the kernel class followed by
the tail of the trace morphism. -/
lemma mate_comp_traceMap [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.mate ≫ c.traceMap hK = c.kernelClass hK ≫ c.traceMapTail := by
  simp only [kernelClass, traceMapTail, baseChangeTail, fixedSchemeDualizingIso, traceMap,
    Category.assoc]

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
        ((R((productDiagonal aT)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ aT)) ⟶
      (R((productDiagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) :=
  dualizingComplexTraceSquare Λ (diagonal_comp_prodMap hf) hf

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
        ((R((productDiagonal aT)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ aT))) ⟶
      (R(c.support)^![Λ]).obj
        ((R((productDiagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) :=
  (rightDerivedLowerStarUpperShriekExchange Λ wc).app _ ≫
    (R(c.support)^![Λ]).map (diagonalPushforwardTrace hf)

variable (φ : c'.fixedScheme ⟶ c.fixedScheme) [IsProper φ]
  (wι : φ ≫ fixedSchemeι a c.c₁ c.c₂ c.w = fixedSchemeι aT c'.c₁ c'.c₂ c'.w ≫ g)
  (wd : φ ≫ fixedSchemeProj a c.c₁ c.c₂ c.w = fixedSchemeProj aT c'.c₁ c'.c₂ c'.w ≫ f)
  [HasCompactification (φ ≫ c.fixedSchemeHom)] [QuasiCompact (φ ≫ c.fixedSchemeHom)]

/-- **The trace cube**: the composition law of the square of the supports, followed by the
transpose of the tail of the trace morphism of `c'` and the trace of `f` on the diagonals, is the
transport of the trace of `φ` followed by the transpose of the tail of the trace morphism of `c`,
as maps `Rc_! Rg_* Rι'_* ω_Fix(c') ⟶ RΔ_{X*} ω_X`. -/
theorem lowerStarLowerShriekSquare_comp_traceMapTailTranspose :
    (rightDerivedLowerStarLowerShriekSquare Λ wc).app
        ((R((fixedSchemeι aT c'.c₁ c'.c₂ c'.w)_*[ModuleCat.{u + 1} Λ])).obj
          (dualizingComplex Λ c'.fixedSchemeHom)) ≫
      (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map c'.traceMapTailTranspose ≫
      diagonalPushforwardTrace hf =
    (R(c.support)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ)
          (fixedSchemeι aT c'.c₁ c'.c₂ c'.w) g _ rfl).hom.app _ ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) φ
          (fixedSchemeι a c.c₁ c.c₂ c.w) _ wι).inv.app _ ≫
        (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ φ c.fixedSchemeHom
            (comp_fixedSchemeHom_of_proj c c' hf wd))) ≫
      c.traceMapTailTranspose := by
  unfold traceMapTailTranspose fixedSchemeDualizingIso diagonalPushforwardTrace
  transport_exact rightDerivedLowerStarLowerShriekSquare_comp_baseChangeTailTranspose Λ wc
    c.fixedSchemeι_comp_support c'.fixedSchemeι_comp_support (diagonal_comp_prodMap hf) wι wd hf

omit [Finite Λ] in
/-- The fixed-locus step, abstractly: the mate `E` of `Ξ : G ⋙ L ⟶ L' ⋙ H`, followed by
`R χ` and an isomorphism `t : R Y ⟶ W` whose transpose is `θ`, is `G t' ≫ k` as soon as the
transposes agree: `Ξ_{W'} ≫ H θ' ≫ χ = L k ≫ θ`. -/
private lemma mateEquiv_app_comp_eq_of_transpose {𝒜 ℬ 𝒞 𝒟 : Type*} [Category 𝒜] [Category ℬ]
    [Category 𝒞] [Category 𝒟] {L' : 𝒜 ⥤ ℬ} {R' : ℬ ⥤ 𝒜} (adj' : L' ⊣ R') {L : 𝒞 ⥤ 𝒟}
    {R : 𝒟 ⥤ 𝒞} (adj : L ⊣ R) {G : 𝒜 ⥤ 𝒞} {H : ℬ ⥤ 𝒟} (Ξ : G ⋙ L ⟶ L' ⋙ H) {z : ℬ}
    {Y : 𝒟} {W : 𝒞} {ℰ : Type*} [Category ℰ] {I : ℰ ⥤ 𝒜} {ω : ℰ} (χ : H.obj z ⟶ Y)
    (t : R.obj Y ⟶ W) [IsIso t]
    (θ : L.obj W ⟶ Y) (ht : L.map t ≫ θ = adj.counit.app Y) (t' : R'.obj z ⟶ I.obj ω)
    (θ' : L'.obj (I.obj ω) ⟶ z) (ht' : L'.map t' ≫ θ' = adj'.counit.app z)
    (k : G.obj (I.obj ω) ⟶ W) (hb : Ξ.app (I.obj ω) ≫ H.map θ' ≫ χ = L.map k ≫ θ) :
    ((mateEquiv adj' adj Ξ).app z ≫ R.map χ) ≫ t = G.map t' ≫ k := by
  have hθ : L.map (inv t) ≫ adj.counit.app Y = θ := by
    rw [← ht, ← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hm := mateEquiv_counit adj' adj Ξ z
  have hn := Ξ.naturality t'
  simp only [Functor.comp_map] at hn
  rw [← cancel_mono (inv t), Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  apply (adj.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, hθ]
  rw [Adjunction.counit_naturality, reassoc_of% hm, ← ht', Functor.map_comp_assoc,
    ← reassoc_of% hn, hb]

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
  unfold kernelExchange rightDerivedLowerStarUpperShriekExchange
  have key := mateEquiv_app_comp_eq_of_transpose (rightDerivedUpperShriekAdjunction Λ c'.support)
    (rightDerivedUpperShriekAdjunction Λ c.support) (rightDerivedLowerStarLowerShriekSquare Λ wc)
    (ht := c.lowerShriek_map_traceMapTail_comp_traceMapTailTranspose)
    (ht' := c'.lowerShriek_map_traceMapTail_comp_traceMapTailTranspose)
    (hb := lowerStarLowerShriekSquare_comp_traceMapTailTranspose c c' g hf wc φ wι wd)
  transport_exact key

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
