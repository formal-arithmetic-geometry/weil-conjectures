/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.PoincareDuality.Biduality.Rational
public import WeilConjectures.PoincareDuality.Biduality.Rational
public import WeilConjectures.TraceFormula.IntegralWeilTraceFormula
public import WeilConjectures.TraceFormula.RationalModelOperator
public import WeilConjectures.ZetaFunction.PerfectComplexLogDeterminant

/-!
# The Grothendieck–Lefschetz trace formula for Weil complexes with coefficients in `E`

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ`, `Φ` the model Frobenius of `X = X₀ ×_{k₀} k` and
`(K, φ)` a bounded constructible `E`-complex with a Weil structure `φ : LΦ^* K ≅ K`. This file
proves the trace formula
```
tr_E(Frob_{X,K}^m | RΓ_c(X, K)) = ∑_{x ∈ X₀(𝔽_{q^m})} tr_E(φ_{m,x} | K_x)
```
for every `m ≥ 1`, with `Frob_{X,K} = RΓ_c(X, φ) ∘ Φ^♯`
(`ProEtale.CondensedRing.ContinuousMapRingObj.trace_pow_compactFrobenius_eq_sum`). The case
`E = ℚ_ℓ` is the trace formula with `ℚ_ℓ`-coefficients.

## Implementation details

By `ProEtale.CondensedRing.exists_integralModel_frobeniusCorrespondence`, `(K, φ)` has an integral
model: a bounded constructible `𝒪_E`-complex `K₀` with `E ⊗ᴸ K₀ ≅ K` and a map
`θ : LΦ^* K₀ ⟶ K₀` with `ℓ^N φ = θ ⊗ E`. Then `ℓ^{N m} Frob_{X,K}^m` and `ℓ^{N m} φ_{m,x}` are the
extensions of scalars of `(RΓ_c(X, θ) ∘ Φ^♯)^m` and of `θ_{m,x}`
(`ProEtale.CondensedRing.pow_smul_frobeniusCompactOperator_eq`,
`ProEtale.CondensedRing.pow_smul_upperStar_map_frobeniusCoefficientIterate_eq`). The further
extension of scalars `T' = ℚ̄_ℓ ⊗ᴸ_E -` carries them to the `ℚ̄_ℓ`-operators of `T K₀`,
`T = ℚ̄_ℓ ⊗ᴸ_{𝒪_E} -`, for which the trace formula holds
(`ProEtale.CondensedRing.trace_frobeniusCompactOperator_eq_sum`). The map `End(𝟙) ⟶ End(𝟙)`
induced by `T'` on the scalars of the point is injective
(`ProEtale.CondensedRing.injective_unitEndRingHom_constructibleToPadicAlgCl`), and `ℓ` is
invertible on the `E`-complexes, which gives the formula over `E`.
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

-- The coefficient ring `E`.
set_option quotPrecheck false in
local notation "𝔼" => Profinite.continuousMapRingObj E.1

-- The coefficient ring `ℚ̄_ℓ`.
set_option quotPrecheck false in
local notation "ℚ̄" => Profinite.padicAlgClRingObj ℓ

-- The extension of scalars `T_X = ℚ̄_ℓ ⊗ᴸ_{𝒪_E} -`.
set_option quotPrecheck false in
local notation "𝐓" => boundedConstructibleIntegersToPadicAlgCl ℓ E

/-! ### Abstract identities -/

section Abstract

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D']

/-- Composing `cp ≫ R f = cp'` with `R ψ`. -/
lemma comp_map_comp_eq_aux (R : D ⥤ D') {P : D'} {Y₁ Y₂ Z : D} {cp : P ⟶ R.obj Y₁}
    {cp' : P ⟶ R.obj Y₂} (f : Y₁ ⟶ Y₂) (ψ : Y₂ ⟶ Z) (h : cp ≫ R.map f = cp') :
    cp ≫ R.map (f ≫ ψ) = cp' ≫ R.map ψ := by
  rw [R.map_comp, ← Category.assoc, h]

/-- A scalar `t` killed by `n` is zero, when `n` acts invertibly on an object isomorphic to the
source of `t`. -/
lemma eq_zero_of_zsmul_eq_zero_aux [Preadditive D] {Q Q' : D} (ε : Q ≅ Q') {n : ℤ}
    [IsIso (n • 𝟙 Q')] {t : Q ⟶ Q} (h : n • t = 0) : t = 0 := by
  have h' : (n • 𝟙 Q') ≫ ε.inv ≫ t ≫ ε.hom = 0 := by
    rw [Preadditive.zsmul_comp, Category.id_comp, ← Preadditive.comp_zsmul,
      ← Preadditive.zsmul_comp, h, zero_comp, comp_zero]
  rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero] at h'

/-- If `T' t = 0`, `n • t` is (up to `ε`) the image of `b` under `G`, `T' ∘ G` kills no nonzero
endomorphism and `n` acts invertibly, then `t = 0`. -/
lemma eq_zero_of_map_eq_zero_aux [Preadditive C] [Preadditive D] [Preadditive D'] (G : C ⥤ D)
    (T' : D ⥤ D') [G.Additive] [T'.Additive] {P : C} {Q : D} (ε : Q ≅ G.obj P) {t : Q ⟶ Q}
    (ht : T'.map t = 0) {n : ℤ} {b : P ⟶ P} (hb : n • (ε.inv ≫ t ≫ ε.hom) = G.map b)
    (hT : ∀ b : P ⟶ P, T'.map (G.map b) = 0 → b = 0) [IsIso (n • 𝟙 (G.obj P))] : t = 0 := by
  have hb₀ : b = 0 := hT b (by
    rw [← hb, Functor.map_zsmul, T'.map_comp, T'.map_comp, ht, zero_comp, comp_zero, smul_zero])
  rw [hb₀, G.map_zero] at hb
  have h := eq_zero_of_zsmul_eq_zero_aux (Iso.refl _) hb
  rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at h

/-- If `n • a` is conjugate to `G b`, then `nᵐ • aᵐ` is conjugate to `G (bᵐ)`. -/
lemma zsmul_pow_eq_conj_aux [Preadditive D] (G : C ⥤ D) {P : C} {Q : D} (u : Q ≅ G.obj P)
    {a : Q ⟶ Q} {b : P ⟶ P} {n : ℤ} (h : n • a = u.hom ≫ G.map b ≫ u.inv) (m : ℕ) :
    n ^ m • (End.of a ^ m).asHom = u.hom ≫ G.map (End.of b ^ m).asHom ≫ u.inv := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_zsmul]
    change 𝟙 Q = u.hom ≫ G.map (𝟙 P) ≫ u.inv
    simp
  | succ m ih =>
    rw [pow_succ' (End.of a), pow_succ' (End.of b), pow_succ' n]
    change (n * n ^ m) • ((End.of a ^ m).asHom ≫ a) =
      u.hom ≫ G.map ((End.of b ^ m).asHom ≫ b) ≫ u.inv
    rw [← smul_smul, ← Preadditive.zsmul_comp, ← Preadditive.comp_zsmul, h, ih]
    simp

/-- An endomorphism `s` conjugate to `G s₀` along `u`, with `T' (G s₀)` conjugate to `c` along
`w`, has `T' s` conjugate to `c` along `T' u ≪≫ w`. -/
lemma map_conj_aux (G : C ⥤ D) (T' : D ⥤ D') {P : C} {Q : D} {R : D'} (u : Q ≅ G.obj P)
    (w : T'.obj (G.obj P) ≅ R) {s : Q ⟶ Q} {s₀ : P ⟶ P} {c : R ⟶ R}
    (hs : s = u.hom ≫ G.map s₀ ≫ u.inv) (h₀ : T'.map (G.map s₀) ≫ w.hom = w.hom ≫ c) :
    T'.map s ≫ (T'.mapIso u ≪≫ w).hom = (T'.mapIso u ≪≫ w).hom ≫ c := by
  subst hs
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [← T'.map_comp_assoc u.inv u.hom, Iso.inv_hom_id, T'.map_id, Category.id_comp, h₀]

/-- Reading `ℓ^N ψ = θ ⊗ E` on the operators in degree one. -/
lemma zsmul_eq_conj_of_eq_aux [Preadditive D] (G : C ⥤ D) {P : C} {Q Q' : D}
    {x₁ : Q ⟶ Q'} {x₂ : Q' ⟶ G.obj P} {x₃ : G.obj P ⟶ Q'} {x₄ : Q' ⟶ Q} {a a' : Q ⟶ Q}
    {b b' : P ⟶ P} {n n' : ℤ} (h : n' • a' = x₁ ≫ x₂ ≫ G.map b' ≫ x₃ ≫ x₄) (hn : n' = n)
    (ha : a' = a) (hb : b' = b) :
    n • a = (x₁ ≫ x₂) ≫ G.map b ≫ (x₃ ≫ x₄) := by
  subst hn ha hb
  simpa only [Category.assoc] using h

/-- The stalk maps of `ψ` and of an integral model `θ`, for abstract functors: if
`n ψₘ = Uh e⁻¹ ≫ w ≫ e` and the stalk map of `w` is conjugate to `G s₀` along `v`, then `n`
times the stalk map of `ψₘ` is conjugate to `G s₀`. -/
lemma zsmul_graphStalkMap_eq_conj_aux {C₀ D₀ : Type*} [Category* C₀] [Category* D₀]
    [Preadditive D] [Preadditive D₀] (G : C₀ ⥤ D₀) {Ux Uxh : D ⥤ D₀} {Uh : D ⥤ D} [Ux.Additive]
    (c : Uxh ≅ Uh ⋙ Ux) (hU : Uxh = Ux) {K K' : D} (e : K' ≅ K) {P : C₀}
    (v : G.obj P ≅ Ux.obj K') {s₀ : P ⟶ P} {w : Uh.obj K' ⟶ K'} {ψ : Uh.obj K ⟶ K} {n : ℤ}
    (hψ : n • ψ = Uh.map e.inv ≫ w ≫ e.hom) (hK : Ux.obj K = Uxh.obj K)
    (hK' : Ux.obj K' = Uxh.obj K')
    (h₃ : G.map s₀ ≫ v.hom = v.hom ≫ eqToHom hK' ≫ c.hom.app K' ≫ Ux.map w) :
    n • (eqToHom hK ≫ c.hom.app K ≫ Ux.map ψ) =
      (Ux.mapIso e.symm ≪≫ v.symm).hom ≫ G.map s₀ ≫ (Ux.mapIso e.symm ≪≫ v.symm).inv := by
  subst hU
  simp only [eqToHom_refl, Category.id_comp] at h₃ ⊢
  have h₁ := c.hom.naturality e.inv
  simp only [Functor.comp_map] at h₁
  rw [← Preadditive.comp_zsmul, ← Functor.map_zsmul, hψ]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom,
    Iso.symm_inv, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₁, reassoc_of% h₃, Iso.inv_hom_id_assoc]

/-- **The trace formula transported along an injective map of scalars**: let `T'` be braided
monoidal with `ρ_{T'}` injective on the scalars, and `n` a non-zero-divisor on the scalars of
the source. If `T' (n • a)` and `T' (n • sᵢ)` are conjugate to `c` and `cᵢ` with
`tr c = ∑ᵢ tr cᵢ`, then `tr a = ∑ᵢ tr sᵢ`. -/
lemma trace_eq_sum_of_map_aux [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
    [BraidedCategory D] [Preadditive D'] [MonoidalCategory D'] [BraidedCategory D']
    (T' : D ⥤ D') [T'.Braided] [T'.Additive] (hT : Function.Injective T'.unitEndRingHom)
    {ι : Type*} [Fintype ι] {n : ℤ} (hn : ∀ t : 𝟙_ D ⟶ 𝟙_ D, n • t = 0 → t = 0)
    {Q : D} [hQ : HasRightDual Q] [hTQ : HasRightDual (T'.obj Q)] {R : D'} [hR : HasRightDual R]
    {a : Q ⟶ Q}
    {c : R ⟶ R} (W : T'.obj Q ≅ R) (hW : T'.map (n • a) ≫ W.hom = W.hom ≫ c)
    {Qx : ι → D} [hQx : ∀ i, HasRightDual (Qx i)] [hTQx : ∀ i, HasRightDual (T'.obj (Qx i))]
    {Rx : ι → D'} [hRx : ∀ i, HasRightDual (Rx i)] {s : ∀ i, Qx i ⟶ Qx i} {cx : ∀ i, Rx i ⟶ Rx i}
    (Wx : ∀ i, T'.obj (Qx i) ≅ Rx i) (hWx : ∀ i, T'.map (n • s i) ≫ (Wx i).hom = (Wx i).hom ≫ cx i)
    (h : trace c = ∑ i, trace (cx i)) :
    trace a = ∑ i, trace (s i) := by
  have h₁ := T'.trace_eq_unitEndRingHom_trace _ _ W hW
  have h₂ := fun i ↦ T'.trace_eq_unitEndRingHom_trace _ _ (Wx i) (hWx i)
  have key : End.of (trace (n • a)) = ∑ i, End.of (trace (n • s i)) := by
    apply hT
    apply End.ext
    rw [map_sum, End.sum_asHom, ← h₁, h]
    exact Finset.sum_congr rfl fun i _ ↦ h₂ i
  have key' : n • (trace a - ∑ i, trace (s i)) = 0 := by
    have h₃ := congrArg End.asHom key
    rw [End.sum_asHom] at h₃
    change trace (n • a) = ∑ i, trace (n • s i) at h₃
    have lin : ∀ {X : D} [HasRightDual X] (f : X ⟶ X), trace (n • f) = n • trace f :=
      fun f ↦ map_zsmul (traceAddMonoidHom _) n f
    simp only [lin] at h₃
    rw [smul_sub, h₃, Finset.smul_sum, sub_self]
  exact sub_eq_zero.1 (hn _ key')

/-- Rewriting the argument `v` of the right-hand side of an intertwining relation. -/
lemma comp_eq_comp_of_eq_aux {X Y : D} {f : X ⟶ X} {g : X ⟶ Y} {V : Sort*} (F : V → (Y ⟶ Y))
    {v v' : V} (h : f ≫ g = g ≫ F v) (hv : v = v') : f ≫ g = g ≫ F v' :=
  hv ▸ h

/-- Rewriting both sides of an identity `n' • ψ = r'`. -/
lemma zsmul_eq_of_eq_aux [Preadditive D] {Y Z : D} {ψ : Y ⟶ Z} {n n' : ℤ} {r r' : Y ⟶ Z}
    (h : n' • ψ = r') (hn : n' = n) (hr : r' = r) : n • ψ = r := by
  subst hn hr
  exact h

end Abstract

variable {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]

namespace ContinuousMapRingObj

variable (K : BoundedConstructible (condensedRingObj (Profinite.continuousMapRingObj E.1) X.left))

/-- The *stalk map* `v_x : K_x ⟶ K_x` of a coefficient map `v : Lh^* K ⟶ K` with
`E`-coefficients at a rational point `x` fixed by `h`:
```
K_x = L(x ≫ h)^* K ≅ Lx^* Lh^* K --Lx^* v--> Lx^* K = K_x.
```
For `h = Φ_m` and `v = φ_m` it is the stalk map `φ_{m, x}`. -/
noncomputable def graphStalkMap (h : X ⟶ X) (v : (boundedConstructibleUpperStar 𝔼 ℓ h).obj K ⟶ K)
    (x : RationalPoint X) (hx : x ≫ h = x) :
    (boundedConstructibleUpperStar 𝔼 ℓ x).obj K ⟶ (boundedConstructibleUpperStar 𝔼 ℓ x).obj K :=
  eqToHom (by rw [hx]) ≫ (boundedConstructibleUpperStarComp 𝔼 ℓ x h).hom.app K ≫
    (boundedConstructibleUpperStar 𝔼 ℓ x).map v

end ContinuousMapRingObj

section Monoidal

attribute [local instance] boundedConstructibleBraiding
  ContinuousMapRingObj.boundedConstructibleBraiding

attribute [local instance] boundedConstructibleBraiding ContinuousMapRingObj.boundedConstructibleBraiding

/-- The extension of scalars `T' = ℚ̄_ℓ ⊗ᴸ_E -` is a braided monoidal functor for the Koszul
braidings (`constructibleToPadicAlgClLaxBraided`). -/
@[instance_reducible]
noncomputable def constructibleToPadicAlgClBraided (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] :
    (constructibleToPadicAlgCl X.left ℓ E).Braided :=
  { braided := (constructibleToPadicAlgClLaxBraided ℓ E X).braided }


end Monoidal

namespace ContinuousMapRingObj

variable {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom]

/-- The pullbacks along equal morphisms agree up to the cast. -/
lemma compactPullback_app_congr {h h' : Y ⟶ X} (e : h = h') [IsProper h.left]
    [IsProper h'.left] (K : Dᵇc(X.left)⟦𝔼⟧) :
    (compactPullback ℓ E h).app K ≫
        (boundedConstructibleLowerShriek ℓ E (toPoint Y)).map (eqToHom (by rw [e])) =
      (compactPullback ℓ E h').app K := by
  subst e
  simp

/-- The global operator in degree one is `T_{c_1}(ψ) = RΓ_c(X, ψ) ∘ Φ^♯`. -/
lemma frobeniusCompactOperator_one {Φ : X ⟶ X} [IsProper Φ.left] {K : Dᵇc(X.left)⟦𝔼⟧}
    (ψ : (boundedConstructibleUpperStar 𝔼 ℓ Φ).obj K ⟶ K) :
    frobeniusCompactOperator (E := E) ψ 1 =
      (compactPullback ℓ E Φ).app K ≫ (boundedConstructibleLowerShriek ℓ E (toPoint X)).map ψ := by
  refine (congrArg (fun v ↦ (compactPullback ℓ E (frobeniusIterate Φ 1)).app K ≫
    (boundedConstructibleLowerShriek ℓ E (toPoint X)).map v)
      (frobeniusCoefficientIterate_one (ℓ := ℓ) ψ)).trans ?_
  exact comp_map_comp_eq_aux (boundedConstructibleLowerShriek ℓ E (toPoint X)) _ ψ
    (compactPullback_app_congr ℓ E (frobeniusIterate_one Φ) K)

end ContinuousMapRingObj

/-- The comparisons `E ⊗ᴸ Lh^* ≅ Lh^* (E ⊗ᴸ -)` along equal morphisms agree up to the casts. -/
lemma boundedConstructibleUpperStarExtendScalarsIso_hom_app_congr {Y : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] {a b : Y ⟶ X}
    (h : a = b) (K₀ : Dᵇc(X.left)⟦𝒪⟧) :
    (boundedConstructibleExtendScalars Y.left ℓ E).map (eqToHom (by rw [h])) ≫
        (boundedConstructibleUpperStarExtendScalarsIso ℓ E b).hom.app K₀ =
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E a).hom.app K₀ ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- **The stalk maps commute with the extension of scalars `𝒪_E ⟶ E`**: for a rational point `x`
fixed by `h`, under the comparison `E ⊗ᴸ Lx^* ≅ Lx^* (E ⊗ᴸ -)`, the extension of scalars of the
stalk map `v_x` of an integral coefficient map `v : Lh^* K ⟶ K` is the stalk map of
`Lh^* (E ⊗ᴸ K) ≅ E ⊗ᴸ Lh^* K --E ⊗ᴸ v--> E ⊗ᴸ K`. -/
theorem extendScalars_map_graphStalkMap {h : X ⟶ X} (K : Dᵇc(X.left)⟦𝒪⟧)
    (v : (boundedConstructibleUpperStar 𝒪 ℓ h).obj K ⟶ K) (x : RationalPoint X)
    (hx : x ≫ h = x) :
    (boundedConstructibleExtendScalars (point k).left ℓ E).map
        (PadicIntegersRingObj.graphStalkMap K h v x hx) ≫
        (boundedConstructibleUpperStarExtendScalarsIso ℓ E x).hom.app K =
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E x).hom.app K ≫
        ContinuousMapRingObj.graphStalkMap ℓ E ((boundedConstructibleExtendScalars X.left ℓ E).obj K)
          h ((boundedConstructibleUpperStarExtendScalarsIso ℓ E h).inv.app K ≫
            (boundedConstructibleExtendScalars X.left ℓ E).map v) x hx :=
  map_graphStalkMap_aux (TP := boundedConstructibleExtendScalars (point k).left ℓ E)
    (TX := boundedConstructibleExtendScalars X.left ℓ E)
    (boundedConstructibleUpperStarComp 𝒪 ℓ x h) (boundedConstructibleUpperStarComp 𝔼 ℓ x h)
    (boundedConstructibleUpperStarExtendScalarsIso ℓ E x)
    (boundedConstructibleUpperStarExtendScalarsIso ℓ E h)
    (boundedConstructibleUpperStarExtendScalarsIso ℓ E (x ≫ h)) K
    (eqToHom (congrArg (fun y ↦ (boundedConstructibleUpperStar 𝒪 ℓ y).obj K) hx.symm))
    (eqToHom (congrArg (fun y ↦ (boundedConstructibleUpperStar 𝔼 ℓ y).obj
      ((boundedConstructibleExtendScalars X.left ℓ E).obj K)) hx.symm))
    (by convert extendScalars_map_upperStarComp_hom_app ℓ E x h K using 4)
    (boundedConstructibleUpperStarExtendScalarsIso_hom_app_congr ℓ E hx.symm K) v

/-- **The iterates of a rational model**, read through the canonical comparisons: if
`ℓ^N ψ = θ ⊗ E`, then `(ℓ^N)^m ψ_m = θ_m ⊗ E` for every `m`. -/
theorem pow_pow_smul_frobeniusCoefficientIterate_eq (Φ : X ⟶ X) {K : Dᵇc(X.left)⟦𝔼⟧}
    {K₀ : Dᵇc(X.left)⟦𝒪⟧} (e : (boundedConstructibleExtendScalars X.left ℓ E).obj K₀ ≅ K) {N : ℕ}
    {ψ : (boundedConstructibleUpperStar 𝔼 ℓ Φ).obj K ⟶ K}
    {θ : (boundedConstructibleUpperStar 𝒪 ℓ Φ).obj K₀ ⟶ K₀}
    (h : ((ℓ : ℤ) ^ N) • ψ =
      (boundedConstructibleUpperStar 𝔼 ℓ Φ).map e.inv ≫
        (boundedConstructibleUpperStarExtendScalarsIso ℓ E Φ).inv.app K₀ ≫
        (boundedConstructibleExtendScalars X.left ℓ E).map θ ≫ e.hom)
    (m : ℕ) :
    (((ℓ : ℤ) ^ N) ^ m) • frobeniusCoefficientIterate (ℓ := ℓ) ψ m =
      (boundedConstructibleUpperStar 𝔼 ℓ (frobeniusIterate Φ m)).map e.inv ≫
        (boundedConstructibleUpperStarExtendScalarsIso ℓ E (frobeniusIterate Φ m)).inv.app K₀ ≫
        (boundedConstructibleExtendScalars X.left ℓ E).map
          (frobeniusCoefficientIterate (ℓ := ℓ) θ m) ≫ e.hom := by
  have h₁ := pow_smul_frobeniusCoefficientIterate_eq ℓ E Φ
    (boundedConstructibleUpperStarExtendScalarsIso ℓ E Φ) e h m
  convert h₁ using 2
  · exact (pow_mul _ _ _).symm
  · simp only [extendScalarsUpperStarIterateIso_eq]

/-- **The stalk maps of a rational Frobenius correspondence and of its integral model**: if
`ℓ^N φ = θ ⊗ E`, then for a point `x` fixed by `Φ_m`, `T' = ℚ̄_ℓ ⊗ᴸ_E -` carries `(ℓ^N)^m φ_{m,x}` to
the stalk map of `ψ_m` for `ψ = T θ`, `T = ℚ̄_ℓ ⊗ᴸ_{𝒪_E} -`, up to conjugation. -/
theorem constructibleToPadicAlgCl_map_zsmul_graphStalkMap {Φ : X ⟶ X} {K : Dᵇc(X.left)⟦𝔼⟧}
    {K₀ : Dᵇc(X.left)⟦𝒪⟧} (e : (boundedConstructibleExtendScalars X.left ℓ E).obj K₀ ≅ K) {N : ℕ}
    {φ : (boundedConstructibleUpperStar 𝔼 ℓ Φ).obj K ⟶ K}
    {θ : (boundedConstructibleUpperStar 𝒪 ℓ Φ).obj K₀ ⟶ K₀}
    (hθ : ((ℓ : ℤ) ^ N) • φ =
      (boundedConstructibleUpperStar 𝔼 ℓ Φ).map e.inv ≫
        (boundedConstructibleUpperStarExtendScalarsIso ℓ E Φ).inv.app K₀ ≫
        (boundedConstructibleExtendScalars X.left ℓ E).map θ ≫ e.hom)
    {m : ℕ} (hm : 1 ≤ m) (x : RationalPoint X) (hx : x ≫ frobeniusIterate Φ m = x) :
    (constructibleToPadicAlgCl (point k).left ℓ E).map ((((ℓ : ℤ) ^ N) ^ m) •
        ContinuousMapRingObj.graphStalkMap ℓ E K (frobeniusIterate Φ m)
          (frobeniusCoefficientIterate (ℓ := ℓ) φ m) x hx) ≫
        ((constructibleToPadicAlgCl (point k).left ℓ E).mapIso
          ((boundedConstructibleUpperStar 𝔼 ℓ x).mapIso e.symm ≪≫
            ((boundedConstructibleUpperStarExtendScalarsIso ℓ E x).app K₀).symm) ≪≫
          (boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E x).app K₀).hom =
      ((constructibleToPadicAlgCl (point k).left ℓ E).mapIso
          ((boundedConstructibleUpperStar 𝔼 ℓ x).mapIso e.symm ≪≫
            ((boundedConstructibleUpperStarExtendScalarsIso ℓ E x).app K₀).symm) ≪≫
          (boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E x).app K₀).hom ≫
        Correspondence.graphStalkMap ((𝐓 X).obj K₀) (frobeniusIterate Φ m)
          (frobeniusCoefficientIterate
            ((boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E Φ).inv.app K₀ ≫
              (𝐓 X).map θ) m) x hx := by
  refine map_conj_aux (boundedConstructibleExtendScalars (point k).left ℓ E)
    (constructibleToPadicAlgCl (point k).left ℓ E) _ _
    (s₀ := PadicIntegersRingObj.graphStalkMap K₀ (frobeniusIterate Φ m)
      (frobeniusCoefficientIterate (ℓ := ℓ) θ m) x hx) ?_ ?_
  · exact zsmul_graphStalkMap_eq_conj_aux (boundedConstructibleExtendScalars (point k).left ℓ E)
      (Ux := boundedConstructibleUpperStar 𝔼 ℓ x)
      (Uxh := boundedConstructibleUpperStar 𝔼 ℓ (x ≫ frobeniusIterate Φ m))
      (Uh := boundedConstructibleUpperStar 𝔼 ℓ (frobeniusIterate Φ m))
      (s₀ := PadicIntegersRingObj.graphStalkMap K₀ (frobeniusIterate Φ m)
        (frobeniusCoefficientIterate (ℓ := ℓ) θ m) x hx)
      (w := (boundedConstructibleUpperStarExtendScalarsIso ℓ E (frobeniusIterate Φ m)).inv.app K₀ ≫
        (boundedConstructibleExtendScalars X.left ℓ E).map (frobeniusCoefficientIterate (ℓ := ℓ) θ m))
      (ψ := frobeniusCoefficientIterate (ℓ := ℓ) φ m) (n := ((ℓ : ℤ) ^ N) ^ m)
      (boundedConstructibleUpperStarComp 𝔼 ℓ x (frobeniusIterate Φ m))
      (congrArg (boundedConstructibleUpperStar 𝔼 ℓ) hx) e
      ((boundedConstructibleUpperStarExtendScalarsIso ℓ E x).app K₀)
      (by
        convert pow_pow_smul_frobeniusCoefficientIterate_eq ℓ E Φ e hθ m using 2
        exact Category.assoc _ _ _)
      (congrArg (fun y ↦ (boundedConstructibleUpperStar 𝔼 ℓ y).obj K) hx.symm)
      (congrArg (fun y ↦ (boundedConstructibleUpperStar 𝔼 ℓ y).obj
        ((boundedConstructibleExtendScalars X.left ℓ E).obj K₀)) hx.symm)
      (by
        convert extendScalars_map_graphStalkMap ℓ E K₀
          (frobeniusCoefficientIterate (ℓ := ℓ) θ m) x hx using 2 <;> rfl)
  · exact comp_eq_comp_of_eq_aux
      (fun v ↦ Correspondence.graphStalkMap ((𝐓 X).obj K₀) (frobeniusIterate Φ m) v x hx)
      (integersToPadicAlgCl_map_graphStalkMap ℓ E K₀ (frobeniusCoefficientIterate (ℓ := ℓ) θ m)
        x hx)
      (integersToPadicAlgCl_frobeniusCoefficientIterate ℓ E K₀ θ hm)


/-- **The geometric Frobenius of a rational Frobenius correspondence and of its integral
model**: if `ℓ^N φ = θ ⊗ E`, then `T' = ℚ̄_ℓ ⊗ᴸ_E -` carries `(ℓ^N)^m (RΓ_c(X, φ) ∘ Φ^♯)^m` to the
operator `T_{c_m}(ψ_m)` of `ψ = T θ`, `T = ℚ̄_ℓ ⊗ᴸ_{𝒪_E} -`, up to conjugation. -/
theorem constructibleToPadicAlgCl_map_zsmul_pow_compactPullback_app_comp {Φ : X ⟶ X}
    [IsProper Φ.left] {K : Dᵇc(X.left)⟦𝔼⟧} {K₀ : Dᵇc(X.left)⟦𝒪⟧}
    (e : (boundedConstructibleExtendScalars X.left ℓ E).obj K₀ ≅ K) {N : ℕ}
    {φ : (boundedConstructibleUpperStar 𝔼 ℓ Φ).obj K ⟶ K}
    {θ : (boundedConstructibleUpperStar 𝒪 ℓ Φ).obj K₀ ⟶ K₀}
    (hθ : ((ℓ : ℤ) ^ N) • φ =
      (boundedConstructibleUpperStar 𝔼 ℓ Φ).map e.inv ≫
        (boundedConstructibleUpperStarExtendScalarsIso ℓ E Φ).inv.app K₀ ≫
        (boundedConstructibleExtendScalars X.left ℓ E).map θ ≫ e.hom) (m : ℕ) :
    (constructibleToPadicAlgCl (point k).left ℓ E).map ((((ℓ : ℤ) ^ N) ^ m) •
        (End.of ((ContinuousMapRingObj.compactPullback ℓ E Φ).app K ≫
          (ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E (toPoint X)).map φ) ^
            m).asHom) ≫
        ((constructibleToPadicAlgCl (point k).left ℓ E).mapIso
          ((ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E (toPoint X)).mapIso e.symm ≪≫
            ((boundedConstructibleLowerShriekExtendScalarsIso ℓ E (toPoint X)).app K₀).symm) ≪≫
          (lowerShriekIntegersToPadicAlgClIso ℓ E (toPoint X)).app K₀).hom =
      ((constructibleToPadicAlgCl (point k).left ℓ E).mapIso
          ((ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E (toPoint X)).mapIso e.symm ≪≫
            ((boundedConstructibleLowerShriekExtendScalarsIso ℓ E (toPoint X)).app K₀).symm) ≪≫
          (lowerShriekIntegersToPadicAlgClIso ℓ E (toPoint X)).app K₀).hom ≫
        frobeniusCompactOperator ℓ (K := (𝐓 X).obj K₀)
          ((boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E Φ).inv.app K₀ ≫
            (𝐓 X).map θ) m := by
  refine map_conj_aux (boundedConstructibleExtendScalars (point k).left ℓ E)
    (constructibleToPadicAlgCl (point k).left ℓ E) _ _
    (s₀ := (End.of ((PadicIntegersRingObj.compactPullback ℓ E.1 Φ).app K₀ ≫
      (PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.1 (toPoint X)).map θ) ^ m).asHom)
    ?_ (integersToPadicAlgCl_map_pow_compactPullback_app_comp ℓ E K₀ θ m)
  refine zsmul_pow_eq_conj_aux (boundedConstructibleExtendScalars (point k).left ℓ E) _ ?_ m
  exact zsmul_eq_conj_of_eq_aux (boundedConstructibleExtendScalars (point k).left ℓ E)
    (pow_smul_frobeniusCompactOperator_eq ℓ E e hθ 1) (by rw [mul_one])
    (ContinuousMapRingObj.frobeniusCompactOperator_one ℓ E φ)
    (PadicIntegersRingObj.frobeniusCompactOperator_one ℓ E θ)


section Point

attribute [local instance] boundedConstructibleBraiding
  ContinuousMapRingObj.boundedConstructibleBraiding
  PadicIntegersRingObj.boundedConstructibleBraiding
  boundedConstructibleIntegersToPadicAlgClBraided constructibleToPadicAlgClBraided

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- On the point, a scalar of `Dᵇc(Spec k)⟦E⟧` killed by a power of `ℓ` is zero: `ℓ` acts
invertibly on `E`-complexes. -/
lemma eq_zero_of_zsmul_eq_zero (t : 𝟙_ (Dᵇc((point k).left)⟦𝔼⟧) ⟶ 𝟙_ _) {n : ℤ}
    (hn : n ∈ Submonoid.powers (ℓ : ℤ)) (h : n • t = 0) : t = 0 :=
  have : IsIso (n • 𝟙 ((boundedConstructibleExtendScalars (point k).left ℓ E).obj (𝟙_ _))) :=
    Rationalization.isIso_smul_id_map_obj (M := Submonoid.powers (ℓ : ℤ))
      (boundedConstructibleExtendScalars (point k).left ℓ E) hn _
  eq_zero_of_zsmul_eq_zero_aux
    (Functor.Monoidal.εIso (boundedConstructibleExtendScalars (point k).left ℓ E)) h

/-- **The extension of scalars `E ⟶ ℚ̄_ℓ` is injective on the scalars of the point**: for `k`
separably closed, the ring map `End(𝟙) ⟶ End(𝟙)` induced by `T' = ℚ̄_ℓ ⊗ᴸ_E -` on the units of
`Dᵇc(Spec k)⟦E⟧` and `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧` is injective. -/
theorem injective_unitEndRingHom_constructibleToPadicAlgCl [IsSepClosed k] :
    Function.Injective (constructibleToPadicAlgCl (point k).left ℓ E).unitEndRingHom := by
  let G := boundedConstructibleExtendScalars (point k).left ℓ E
  let T' := constructibleToPadicAlgCl (point k).left ℓ E
  refine (injective_iff_map_eq_zero T'.unitEndRingHom.toAddMonoidHom).2 fun t ht ↦ ?_
  have h : Functor.LaxMonoidal.ε T' ≫ T'.map t.asHom ≫ Functor.OplaxMonoidal.η T' = 0 :=
    congrArg End.asHom ht
  rw [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at h
  let ε := Functor.Monoidal.εIso G
  obtain ⟨N, b, hb⟩ := exists_pow_smul_eq_boundedConstructibleExtendScalars_map (point k).left ℓ E
    (ε.inv ≫ t.asHom ≫ ε.hom)
  have : IsIso (((ℓ : ℤ) ^ N) • 𝟙 (G.obj (𝟙_ _))) :=
    Rationalization.isIso_smul_id_map_obj (M := Submonoid.powers (ℓ : ℤ)) G
      (show (ℓ : ℤ) ^ N ∈ Submonoid.powers (ℓ : ℤ) from ⟨N, rfl⟩) _
  apply End.ext
  exact eq_zero_of_map_eq_zero_aux G T' ε h hb
    (fun b hb ↦ eq_zero_of_boundedConstructibleIntegersToPadicAlgCl_map_eq_zero ℓ E b hb)

end Point

section TraceFormula

attribute [local instance] boundedConstructibleBraiding
  ContinuousMapRingObj.boundedConstructibleBraiding
  PadicIntegersRingObj.boundedConstructibleBraiding
  boundedConstructibleIntegersToPadicAlgClBraided constructibleToPadicAlgClBraided

/-- **The Grothendieck–Lefschetz trace formula with coefficients in a finite extension `E` of
`ℚ_ℓ`**: let `Φ` be the model Frobenius of a separated model `X₀` of finite type over a finite
field `k₀`, and `(K, φ)` a bounded constructible `E`-complex with a Weil structure
`φ : LΦ^* K ≅ K`. For every `m ≥ 1` the trace of the `m`-th power of the geometric Frobenius
`Frob_{X,K} = RΓ_c(X, φ) ∘ Φ^♯` is
```
tr_E(Frob_{X,K}^m | RΓ_c(X, K)) = ∑_{x ∈ X₀(𝔽_{q^m})} tr_E(φ_{m,x} | K_x),
```
the sum running over the rational points `x` fixed by `Φ_m`, with the stalk maps of the iterated
Weil structures `φ_m`. -/
theorem ContinuousMapRingObj.trace_pow_compactFrobenius_eq_sum [IsAlgClosed k] {k₀ : Type u}
    [Field k₀] [Finite k₀] [Algebra k₀ k] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)}
    [LocallyOfFiniteType f₀] {p : X.left ⟶ X₀} {Φ : X ⟶ X} (hΦ : IsModelFrobenius Φ f₀ p)
    [IsProper Φ.left] (K : Dᵇc(X.left)⟦𝔼⟧) (φ : (boundedConstructibleUpperStar 𝔼 ℓ Φ).obj K ≅ K)
    {m : ℕ} (hm : 1 ≤ m) [Fintype (FixedPoint Φ m)]
    [hA : HasRightDual ((ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E (toPoint X)).obj K)]
    [hK : ∀ x : RationalPoint X, HasRightDual ((boundedConstructibleUpperStar 𝔼 ℓ x).obj K)] :
    trace (End.of ((ContinuousMapRingObj.compactPullback ℓ E Φ).app K ≫
        (ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E (toPoint X)).map φ.hom) ^
          m).asHom =
      ∑ x : FixedPoint Φ m, trace (ContinuousMapRingObj.graphStalkMap ℓ E K
        (frobeniusIterate Φ m) (frobeniusCoefficientIterate (ℓ := ℓ) φ.hom m) x.1 x.2) := by
  have h := exists_integralModel_frobeniusCorrespondence ℓ E Φ K φ.hom
  refine h.elim fun K₀ h ↦ h.elim fun e h ↦ h.elim fun N h ↦ h.elim fun θ hθ ↦ ?_
  let G := boundedConstructibleExtendScalars (point k).left ℓ E
  let T' := constructibleToPadicAlgCl (point k).left ℓ E
  let ψ' := (boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E Φ).inv.app K₀ ≫ (𝐓 X).map θ
  let A := (ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E (toPoint X)).obj K
  let : ExactPairing (T'.obj A) (T'.obj Aᘁ) := ExactPairing.map T' A Aᘁ
  let hTA : HasRightDual (T'.obj A) := ⟨T'.obj Aᘁ⟩
  let hTx : ∀ x : FixedPoint Φ m,
      HasRightDual (T'.obj ((boundedConstructibleUpperStar 𝔼 ℓ x.1).obj K)) := fun x ↦
    letI := ExactPairing.map T' ((boundedConstructibleUpperStar 𝔼 ℓ x.1).obj K)
      ((boundedConstructibleUpperStar 𝔼 ℓ x.1).obj K)ᘁ
    ⟨T'.obj ((boundedConstructibleUpperStar 𝔼 ℓ x.1).obj K)ᘁ⟩
  have hR := (nonempty_hasRightDual_point ℓ k
    ((CondensedRing.boundedConstructibleLowerShriek ℓ (toPoint X)).obj ((𝐓 X).obj K₀))).some
  have hRx : ∀ x : RationalPoint X,
      HasRightDual ((boundedConstructibleUpperStar ℚ̄ ℓ x).obj ((𝐓 X).obj K₀)) :=
    fun x ↦ (nonempty_hasRightDual_point ℓ k _).some
  let u := (ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E (toPoint X)).mapIso e.symm ≪≫
    ((boundedConstructibleLowerShriekExtendScalarsIso ℓ E (toPoint X)).app K₀).symm
  let ux : ∀ x : FixedPoint Φ m, _ := fun x ↦
    (boundedConstructibleUpperStar 𝔼 ℓ x.1).mapIso e.symm ≪≫
      ((boundedConstructibleUpperStarExtendScalarsIso ℓ E x.1).app K₀).symm
  have hF : trace (CondensedRing.frobeniusCompactOperator ℓ ψ' m) =
      ∑ x : FixedPoint Φ m, trace (Correspondence.graphStalkMap ((𝐓 X).obj K₀)
        (frobeniusIterate Φ m) (frobeniusCoefficientIterate ψ' m) x.1 x.2) :=
    trace_frobeniusCompactOperator_eq_sum ℓ hΦ ((𝐓 X).obj K₀) ψ' hm
  let W : T'.obj A ≅
      (CondensedRing.boundedConstructibleLowerShriek ℓ (toPoint X)).obj ((𝐓 X).obj K₀) :=
    T'.mapIso u ≪≫ (lowerShriekIntegersToPadicAlgClIso ℓ E (toPoint X)).app K₀
  let Wx : ∀ x : FixedPoint Φ m, T'.obj ((boundedConstructibleUpperStar 𝔼 ℓ x.1).obj K) ≅
      (boundedConstructibleUpperStar ℚ̄ ℓ x.1).obj ((𝐓 X).obj K₀) := fun x ↦
    T'.mapIso (ux x) ≪≫ (boundedConstructibleUpperStarIntegersToPadicAlgClIso ℓ E x.1).app K₀
  have key := trace_eq_sum_of_map_aux (D := Dᵇc((point k).left)⟦𝔼⟧)
    (D' := Dᵇc((point k).left)⟦ℚ̄⟧) (T' := T') (ι := FixedPoint Φ m)
    (hT := injective_unitEndRingHom_constructibleToPadicAlgCl ℓ E)
    (n := ((ℓ : ℤ) ^ N) ^ m) (hn := fun t ↦ eq_zero_of_zsmul_eq_zero ℓ E t ⟨N * m, pow_mul _ _ _⟩)
    (Q := A) (R := (CondensedRing.boundedConstructibleLowerShriek ℓ (toPoint X)).obj ((𝐓 X).obj K₀))
    (a := (End.of ((ContinuousMapRingObj.compactPullback ℓ E Φ).app K ≫
      (ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E (toPoint X)).map φ.hom) ^ m).asHom)
    (c := CondensedRing.frobeniusCompactOperator ℓ ψ' m) (hQ := hA) (hTQ := hTA) (hR := hR) (W := W)
    (hW := constructibleToPadicAlgCl_map_zsmul_pow_compactPullback_app_comp ℓ E e hθ m)
    (Qx := fun x ↦ (boundedConstructibleUpperStar 𝔼 ℓ x.1).obj K)
    (Rx := fun x ↦ (boundedConstructibleUpperStar ℚ̄ ℓ x.1).obj ((𝐓 X).obj K₀))
    (s := fun x ↦ ContinuousMapRingObj.graphStalkMap ℓ E K (frobeniusIterate Φ m)
      (frobeniusCoefficientIterate (ℓ := ℓ) φ.hom m) x.1 x.2)
    (cx := fun x ↦ Correspondence.graphStalkMap ((𝐓 X).obj K₀) (frobeniusIterate Φ m)
      (frobeniusCoefficientIterate ψ' m) x.1 x.2) (hQx := fun x ↦ hK x.1) (hTQx := hTx) (hRx := fun x ↦ hRx x.1)
    (Wx := Wx) (hWx := fun x ↦ constructibleToPadicAlgCl_map_zsmul_graphStalkMap ℓ E e hθ hm x.1 x.2) (h := hF)
  exact key

end TraceFormula

end AlgebraicGeometry.ProEtale.CondensedRing
