/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.IntegralTraceFormula

/-!
# The Grothendieck–Lefschetz trace formula for integral Weil complexes

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ` with ring of integers `𝒪_E`, `Φ` the model Frobenius
of `X = X₀ ×_{k₀} k` and `(K, φ)` a bounded constructible `𝒪_E`-complex with a Weil structure
`φ : LΦ^* K ≅ K`. Its geometric Frobenius operator is
`Frob_{X,K} = RΓ_c(X, φ) ∘ Φ^♯` on `RΓ_c(X, K)`, and this file proves the trace formula
```
tr_{𝒪_E}(Frob_{X,K}^m | RΓ_c(X, K)) = ∑_{x ∈ X₀(𝔽_{q^m})} tr_{𝒪_E}(φ_{m,x} | K_x)
```
for every `m ≥ 1` (`ProEtale.CondensedRing.PadicIntegersRingObj.trace_pow_compactFrobenius_eq_sum`).

## Implementation details

The integral trace formula `PadicIntegersRingObj.trace_frobeniusCompactOperator_eq_sum` is stated
for the operators `T_{c_m}(φ_m)` of the iterates `φ_m`. The traces of `T_{c_m}(φ_m)` and of the
power `Frob_{X,K}^m = T_{c_1}(φ)^m` agree: both are carried by the extension of scalars
`T = ℚ̄_ℓ ⊗ᴸ_{𝒪_E} -` to the traces of the corresponding `ℚ̄_ℓ`-operators of `ψ = T φ`, which agree
by `ProEtale.CondensedRing.frobeniusCompactOperator_eq_pow`, and `T` is injective on the scalars
of the point. For this, `T` carries the iterates `φ_m` to the iterates `ψ_m`
(`ProEtale.CondensedRing.integersToPadicAlgCl_frobeniusCoefficientIterate`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ) {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

-- The coefficient ring `𝒪_E`.
set_option quotPrecheck false in
local notation "𝒪" => Profinite.padicIntegersRingObj ℓ E.1

-- The coefficient ring `ℚ̄_ℓ`.
set_option quotPrecheck false in
local notation "ℚ̄" => Profinite.padicAlgClRingObj ℓ

-- The extension of scalars `T_X = ℚ̄_ℓ ⊗ᴸ_{𝒪_E} -`.
set_option quotPrecheck false in
local notation "𝐓" => boundedConstructibleIntegersToPadicAlgCl ℓ E

/-! ### Abstract identities -/

section Abstract

variable {D D' : Type*} [Category* D] [Category* D'] {T : D ⥤ D'}

/-- The step of the induction in `integersToPadicAlgCl_frobeniusCoefficientIterate`, for abstract
functors: comparisons `σ` compatible with a composition isomorphism `c` carry `c ≫ U θₘ ≫ θ` to
`c' ≫ U' ψₘ ≫ ψ`, for `ψ = σ⁻¹ ≫ T θ` and `ψₘ = σₘ⁻¹ ≫ T θₘ`. -/
lemma map_frobeniusCoefficientIterate_succ_aux {Ua Um U : D ⥤ D} {Ua' Um' U' : D' ⥤ D'}
    (σa : Ua ⋙ T ≅ T ⋙ Ua') (σm : Um ⋙ T ≅ T ⋙ Um') (σ : U ⋙ T ≅ T ⋙ U')
    (c : Ua ≅ Um ⋙ U) (c' : Ua' ≅ Um' ⋙ U') {K : D}
    (hc : T.map (c.hom.app K) ≫ σ.hom.app (Um.obj K) ≫ U'.map (σm.hom.app K) =
      σa.hom.app K ≫ c'.hom.app (T.obj K))
    (θm : Um.obj K ⟶ K) (θ : U.obj K ⟶ K) {ψm : Um'.obj (T.obj K) ⟶ T.obj K}
    (hψm : σm.inv.app K ≫ T.map θm = ψm) :
    σa.inv.app K ≫ T.map (c.hom.app K ≫ U.map θm ≫ θ) =
      c'.hom.app (T.obj K) ≫ U'.map ψm ≫ σ.inv.app K ≫ T.map θ := by
  subst hψm
  have h₁ : σa.inv.app K ≫ T.map (c.hom.app K) =
      c'.hom.app (T.obj K) ≫ U'.map (σm.inv.app K) ≫ σ.inv.app (Um.obj K) := by
    rw [← cancel_epi (σa.hom.app K), Iso.hom_inv_id_app_assoc, ← reassoc_of% hc]
    simp only [← U'.map_comp_assoc, Iso.hom_inv_id_app, Functor.comp_obj,
      U'.map_id, Category.id_comp, Category.comp_id]
  have h₂ := σ.inv.naturality θm
  simp only [Functor.comp_map] at h₂
  simp only [Functor.map_comp, ← Category.assoc, h₁]
  simp only [Category.assoc, h₂]

/-- If `T a` and `b` are intertwined by an isomorphism `e`, then so are `T (aᵐ)` and `c = bᵐ`. -/
lemma map_pow_comp_hom_eq_aux {X : D} {Y : D'} (e : T.obj X ≅ Y) {a : X ⟶ X} {b c : Y ⟶ Y}
    (h : T.map a ≫ e.hom = e.hom ≫ b) (m : ℕ) (hc : c = (End.of b ^ m).asHom) :
    T.map (End.of a ^ m).asHom ≫ e.hom = e.hom ≫ c := by
  subst hc
  induction m with
  | zero => exact (T.map_id X ▸ Category.id_comp _).trans (Category.comp_id _).symm
  | succ m ih =>
    rw [pow_succ', pow_succ']
    change T.map (_ ≫ a) ≫ e.hom = e.hom ≫ _ ≫ b
    rw [T.map_comp, Category.assoc, h, ← Category.assoc, ih, Category.assoc]

/-- Rewriting the coefficient map `v` in an intertwining relation `T a ≫ e = e ≫ c ≫ G v`. -/
lemma map_comp_hom_eq_of_eq_aux {C : Type*} [Category* C] {G : C ⥤ D'} {X : D} {Z W : C}
    (e : T.obj X ≅ G.obj W) {a : X ⟶ X} {c : G.obj W ⟶ G.obj Z} {v w : Z ⟶ W}
    {d : G.obj W ⟶ G.obj W} (h : T.map a ≫ e.hom = e.hom ≫ c ≫ G.map v) (hv : v = w)
    (hd : d = c ≫ G.map w) :
    T.map a ≫ e.hom = e.hom ≫ d := by
  subst hv hd
  exact h
end Abstract

variable {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]

/-- The comparisons `T Lh^* ≅ Lh^* T` along equal morphisms agree up to the casts, read on the
inverses. -/
lemma boundedConstructibleUpperStarIntegersToPadicAlgClIso_inv_app_comp_eqToHom {a b : X ⟶ X}
    (e : a = b) (K : Dᵇc(X.left)⟦𝒪⟧) (v : (boundedConstructibleUpperStar 𝒪 ℓ b).obj K ⟶ K) :
    (boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E a).inv.app K ≫
        (𝐓 X).map (eqToHom (by rw [e]) ≫ v) =
      eqToHom (by rw [e]) ≫
        (boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E b).inv.app K ≫ (𝐓 X).map v := by
  subst e
  simp

/-- **The extension of scalars carries the iterates of a Frobenius correspondence to the
iterates**: for `θ : LΦ^* K ⟶ K` with `𝒪_E`-coefficients and `ψ = T θ`, read through the
comparison `T LΦ^* ≅ LΦ^* T`, the iterates satisfy `ψ_m = T θ_m` for `m ≥ 1`, read through the
comparison for `Φ_m`. -/
theorem integersToPadicAlgCl_frobeniusCoefficientIterate {Φ : X ⟶ X} (K : Dᵇc(X.left)⟦𝒪⟧)
    (θ : (boundedConstructibleUpperStar 𝒪 ℓ Φ).obj K ⟶ K) {m : ℕ} (hm : 1 ≤ m) :
    (boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E (frobeniusIterate Φ m)).inv.app K ≫
        (𝐓 X).map (frobeniusCoefficientIterate (ℓ := ℓ) θ m) =
      frobeniusCoefficientIterate (ℓ := ℓ)
        ((boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E Φ).inv.app K ≫ (𝐓 X).map θ)
        m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [frobeniusCoefficientIterate_one (ℓ := ℓ), frobeniusCoefficientIterate_one (ℓ := ℓ)]
    exact boundedConstructibleUpperStarIntegersToPadicAlgClIso_inv_app_comp_eqToHom ℓ E
      (frobeniusIterate_one Φ) K θ
  | succ m hm ih =>
    simp only [frobeniusCoefficientIterate]
    rw [boundedConstructibleUpperStarIntegersToPadicAlgClIso_inv_app_comp_eqToHom ℓ E
      (frobeniusIterate_succ Φ m)]
    exact eqToHom _ ≫= map_frobeniusCoefficientIterate_succ_aux
      (boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E (Φ ≫ frobeniusIterate Φ m))
      (boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E (frobeniusIterate Φ m))
      (boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E Φ)
      (boundedConstructibleUpperStarComp 𝒪 ℓ Φ (frobeniusIterate Φ m))
      (boundedConstructibleUpperStarComp ℚ̄ ℓ Φ (frobeniusIterate Φ m))
      (integersToPadicAlgCl_map_upperStarComp_hom_app ℓ E Φ (frobeniusIterate Φ m) K) _ θ ih


namespace PadicIntegersRingObj

variable {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom]

/-- The pullbacks along equal morphisms agree up to the cast. -/
lemma compactPullback_app_congr {h h' : Y ⟶ X} (e : h = h') [IsProper h.left]
    [IsProper h'.left] (K : Dᵇc(X.left)⟦𝒪⟧) :
    (compactPullback ℓ E.val h).app K ≫
        (boundedConstructibleLowerShriek ℓ E.val (toPoint Y)).map (eqToHom (by rw [e])) =
      (compactPullback ℓ E.val h').app K := by
  subst e
  simp

/-- The global operator in degree one is `T_{c_1}(θ) = RΓ_c(X, θ) ∘ Φ^♯`. -/
lemma frobeniusCompactOperator_one {Φ : X ⟶ X} [IsProper Φ.left] {K : Dᵇc(X.left)⟦𝒪⟧}
    (θ : (boundedConstructibleUpperStar 𝒪 ℓ Φ).obj K ⟶ K) :
    frobeniusCompactOperator ℓ E.val θ 1 =
      (compactPullback ℓ E.val Φ).app K ≫
        (boundedConstructibleLowerShriek ℓ E.val (toPoint X)).map θ := by
  rw [frobeniusCompactOperator, frobeniusCoefficientIterate_one (ℓ := ℓ), Functor.map_comp,
    ← Category.assoc, compactPullback_app_congr ℓ E (frobeniusIterate_one Φ)]

end PadicIntegersRingObj

section TraceFormula

attribute [local instance] boundedConstructibleBraiding
  PadicIntegersRingObj.boundedConstructibleBraiding
  boundedConstructibleIntegersToPadicAlgClBraided

/-- **The extension of scalars of the powers of the geometric Frobenius**: under the comparison
`T RΓ_c ≅ RΓ_c T`, the extension of scalars of `(RΓ_c(X, θ) ∘ Φ^♯)^m` is the operator
`T_{c_m}(ψ_m)` of `ψ = T θ`. -/
theorem integersToPadicAlgCl_map_pow_compactPullback_app_comp {Φ : X ⟶ X} [IsProper Φ.left]
    (K : Dᵇc(X.left)⟦𝒪⟧) (θ : (boundedConstructibleUpperStar 𝒪 ℓ Φ).obj K ⟶ K) (m : ℕ) :
    (𝐓 (point k)).map (End.of ((PadicIntegersRingObj.compactPullback ℓ E.val Φ).app K ≫
          (PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val (toPoint X)).map θ) ^
          m).asHom ≫
        (lowerShriekIntegersToPadicAlgClIso ℓ E (toPoint X)).hom.app K =
      (lowerShriekIntegersToPadicAlgClIso ℓ E (toPoint X)).hom.app K ≫
        frobeniusCompactOperator ℓ (K := (𝐓 X).obj K)
          ((boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E Φ).inv.app K ≫
            (𝐓 X).map θ) m := by
  refine map_pow_comp_hom_eq_aux (T := 𝐓 (point k))
    ((lowerShriekIntegersToPadicAlgClIso ℓ E (toPoint X)).app K)
    (b := (compactPullback ℓ Φ).app ((𝐓 X).obj K) ≫
      (CondensedRing.boundedConstructibleLowerShriek ℓ (toPoint X)).map
        ((boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E Φ).inv.app K ≫ (𝐓 X).map θ))
    ?_ m ?_
  · exact integersToPadicAlgCl_map_compactPullback_app_comp ℓ E K θ
  · rw [frobeniusCompactOperator_eq_pow, frobeniusCompactOperator_one]

/-- **The extension of scalars of the operators of the iterates**: for `m ≥ 1`, under the
comparison `T RΓ_c ≅ RΓ_c T`, the extension of scalars of `T_{c_m}(θ_m)` is `T_{c_m}(ψ_m)` for
`ψ = T θ`. -/
theorem integersToPadicAlgCl_map_frobeniusCompactOperator {Φ : X ⟶ X} [IsProper Φ.left]
    (K : Dᵇc(X.left)⟦𝒪⟧) (θ : (boundedConstructibleUpperStar 𝒪 ℓ Φ).obj K ⟶ K) {m : ℕ}
    (hm : 1 ≤ m) :
    (𝐓 (point k)).map (PadicIntegersRingObj.frobeniusCompactOperator ℓ E.val θ m) ≫
        (lowerShriekIntegersToPadicAlgClIso ℓ E (toPoint X)).hom.app K =
      (lowerShriekIntegersToPadicAlgClIso ℓ E (toPoint X)).hom.app K ≫
        frobeniusCompactOperator ℓ (K := (𝐓 X).obj K)
          ((boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E Φ).inv.app K ≫
            (𝐓 X).map θ) m := by
  rw [PadicIntegersRingObj.frobeniusCompactOperator]
  refine map_comp_hom_eq_of_eq_aux (T := 𝐓 (point k))
    (G := CondensedRing.boundedConstructibleLowerShriek ℓ (toPoint X))
    ((lowerShriekIntegersToPadicAlgClIso ℓ E (toPoint X)).app K)
    (c := (compactPullback ℓ (frobeniusIterate Φ m)).app ((𝐓 X).obj K)) ?_
    (integersToPadicAlgCl_frobeniusCoefficientIterate ℓ E K θ hm) rfl
  exact integersToPadicAlgCl_map_compactPullback_app_comp ℓ E K _

/-- For `k` separably closed and `m ≥ 1`, the trace of the power `(RΓ_c(X, θ) ∘ Φ^♯)^m` is the
trace of the operator `T_{c_m}(θ_m)` of the iterate. -/
theorem PadicIntegersRingObj.trace_pow_compactPullback_app_comp [IsSepClosed k] {Φ : X ⟶ X}
    [IsProper Φ.left] (K : Dᵇc(X.left)⟦𝒪⟧) (θ : (boundedConstructibleUpperStar 𝒪 ℓ Φ).obj K ⟶ K)
    {m : ℕ} (hm : 1 ≤ m)
    [HasRightDual
      ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val (toPoint X)).obj K)] :
    trace (End.of ((PadicIntegersRingObj.compactPullback ℓ E.val Φ).app K ≫
        (PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val (toPoint X)).map θ) ^ m).asHom
            =
      trace (PadicIntegersRingObj.frobeniusCompactOperator ℓ E.val θ m) := by
  let T := 𝐓 (point k)
  let A := (PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val (toPoint X)).obj K
  let : ExactPairing (T.obj A) (T.obj Aᘁ) := ExactPairing.map T A Aᘁ
  let : HasRightDual (T.obj A) := ⟨T.obj Aᘁ⟩
  have := (nonempty_hasRightDual_point ℓ k
    ((𝐓 X ⋙ CondensedRing.boundedConstructibleLowerShriek ℓ (toPoint X)).obj K)).some
  have h₁ := T.trace_eq_unitEndRingHom_trace _ _
    ((lowerShriekIntegersToPadicAlgClIso ℓ E (toPoint X)).app K)
    (integersToPadicAlgCl_map_pow_compactPullback_app_comp ℓ E K θ m)
  have h₂ := T.trace_eq_unitEndRingHom_trace _ _
    ((lowerShriekIntegersToPadicAlgClIso ℓ E (toPoint X)).app K)
    (integersToPadicAlgCl_map_frobeniusCompactOperator ℓ E K θ hm)
  exact congrArg End.asHom (injective_unitEndRingHom_boundedConstructibleIntegersToPadicAlgCl ℓ E
    (End.ext (h₁.symm.trans h₂)))

/-- **The Grothendieck–Lefschetz trace formula with integral coefficients**: let `Φ` be the
model Frobenius of a separated model `X₀` of finite type over a finite field `k₀`, and `(K, φ)` a
bounded constructible `𝒪_E`-complex with a Weil structure `φ : LΦ^* K ≅ K`. For every `m ≥ 1`
the trace of the `m`-th power of the geometric Frobenius `Frob_{X,K} = RΓ_c(X, φ) ∘ Φ^♯` is
```
tr_{𝒪_E}(Frob_{X,K}^m | RΓ_c(X, K)) = ∑_{x ∈ X₀(𝔽_{q^m})} tr_{𝒪_E}(φ_{m,x} | K_x),
```
the sum running over the rational points `x` fixed by `Φ_m`, with the stalk maps of the iterated
Weil structures `φ_m`. -/
theorem PadicIntegersRingObj.trace_pow_compactFrobenius_eq_sum [IsAlgClosed k] {k₀ : Type u}
    [Field k₀] [Finite k₀] [Algebra k₀ k] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)}
    [LocallyOfFiniteType f₀] {p : X.left ⟶ X₀} {Φ : X ⟶ X} (hΦ : IsModelFrobenius Φ f₀ p)
    [IsProper Φ.left] (K : Dᵇc(X.left)⟦𝒪⟧) (φ : (boundedConstructibleUpperStar 𝒪 ℓ Φ).obj K ≅ K)
    {m : ℕ} (hm : 1 ≤ m) [Fintype (FixedPoint Φ m)]
    [HasRightDual
      ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val (toPoint X)).obj K)]
    [∀ x : RationalPoint X, HasRightDual ((boundedConstructibleUpperStar 𝒪 ℓ x).obj K)] :
    trace (End.of ((PadicIntegersRingObj.compactPullback ℓ E.val Φ).app K ≫
        (PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val (toPoint X)).map φ.hom) ^
          m).asHom =
      ∑ x : FixedPoint Φ m, trace (PadicIntegersRingObj.graphStalkMap K (frobeniusIterate Φ m)
        (frobeniusCoefficientIterate (ℓ := ℓ) φ.hom m) x.val x.property) :=
  (PadicIntegersRingObj.trace_pow_compactPullback_app_comp ℓ E K φ.hom hm).trans
    (PadicIntegersRingObj.trace_frobeniusCompactOperator_eq_sum ℓ E hΦ K φ.hom hm)

end TraceFormula

end AlgebraicGeometry.ProEtale.CondensedRing
