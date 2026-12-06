/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerShriekInterfaces
public import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import WeilConjectures.Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Gluing representing pairs for compact support on constructible towers

Let `T ⟶ Z` be an open immersion and `g : Z ⟶ Y` a proper morphism. A *representing pair* for
`Hom(Rf_{!,•}(-), K)` on constructible towers on `T`, where `Rf_{!,•}` is the compactly supported
direct image for the compactification `(i, g)`, is a constructible tower `H` on `T` with a
morphism `ε : Rf_{!,•} H ⟶ K` such that `β ↦ ε ∘ Rf_{!,•}(β)` is a bijection
`Hom(M, H) ≃ Hom(Rf_{!,•} M, K)` for every constructible tower `M` on `T`.

We glue such pairs over finite open covers, and deduce their existence for a smooth morphism
from their existence on étale charts over affine spaces.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.hasRepresentingPair_of_cover`: representing
  pairs on two open subschemes covering `T` glue to a representing pair on `T`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.hasRepresentingPair_of_smooth`: for a smooth
  morphism `f : X ⟶ Y` of separated schemes of finite type over a field, every constructible
  tower on `Y` admits a representing pair.

## Implementation details

The gluing over `T = U ∪ V` has three steps.

* `exists_isRepresentingOn_of_hasRepresentingPair`: from representing pairs `(H_U, ε_U)` and
  `(H_V, ε_V)` on `U` and `V` one constructs a constructible tower `H` on `T` with a counit
  `ε : Rf_{!,•} H ⟶ K` which represents `Hom(Rf_{!,•}(-), K)` on the extensions by zero of
  constructible towers on `U` and on `V`. One takes for `H` the cone of
  `j_{W!}H_W ⟶ j_{U!}H_U ⊕ j_{V!}H_V`, where `W = U ∩ V` and `H_W` is the common restriction of
  `H_U` and `H_V` (the two restrictions represent the same functor on `W`, hence are uniquely
  isomorphic compatibly with the counits), and lifts `ε_U` and `ε_V`, which agree on
  `Rf_{!,•} j_{W!} H_W`, along the exact Hom sequence. By adjunction `j_! ⊣ j^*` and the
  composition `Rf_{!,•} j_{U!} ≅ R(f j_U)_{!,•}` (`openComposition`), representing on the
  extensions by zero from `U` means that the restriction of `(H, ε)` to `U` is a representing
  pair on `U`.
* `exists_distTriang_openExtension`: the Mayer–Vietoris triangle
  `j_{W!}(M|_W) ⟶ j_{U!}(M|_U) ⊕ j_{V!}(M|_V) ⟶ M ⟶` of a constructible tower `M` on `T`;
  only the shape of its terms is recorded (`j_{W!} = j_{U!} j'_!` for `j' : W ⟶ U`).
* the five lemma (`CategoryTheory.Functor.bijective_map_comp_of_distTriang`), applied to the
  Mayer–Vietoris triangle of a test object `M`, as in the finite case.

The local pairs on étale charts `W ⟶ 𝔸ⁿ_Y` (`hasRepresentingPair_of_etale_affineSpace`) come
from the trace map of the projective line in towers.

The categories of towers on a scheme with no points are not identified with zero here; the
finite cover by charts is therefore glued by induction on nonempty finite sets of points.
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory Limits Pretriangulated

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

section Instances

variable (b : SpTowerShriek.Base l E) (T : Scheme.{u}) (a : SpCoefficientTowersAbelian l E T)

noncomputable instance : (realization l E b T a).functor.CommShift ℤ := by
  let := a.hasDerived
  let := b.realizationAdditive T
  change ((b.realization T).functor.mapDerivedCategory).CommShift ℤ
  infer_instance

noncomputable instance : (realization l E b T a).inverse.CommShift ℤ := by
  let := a.hasDerived
  let := b.realizationAdditive T
  change ((b.realization T).inverse.mapDerivedCategory).CommShift ℤ
  infer_instance

instance : (realization l E b T a).functor.IsTriangulated := by
  let := a.hasDerived
  let := b.realizationAdditive T
  change ((b.realization T).functor.mapDerivedCategory).IsTriangulated
  infer_instance

instance : (realization l E b T a).inverse.IsTriangulated := by
  let := a.hasDerived
  let := b.realizationAdditive T
  change ((b.realization T).inverse.mapDerivedCategory).IsTriangulated
  infer_instance

end Instances

section CompactSupportInstances

variable (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
  (A : ∀ T : Scheme.{u}, SpCoefficientTowersAbelian l E T)
  {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

noncomputable instance : (compactSupport l E b o A c).CommShift ℤ :=
  show ((realization l E b X (A X)).functor ⋙ SpTowerShriek.F l E b o c ⋙
    (realization l E b Y (A Y)).inverse).CommShift ℤ from inferInstance

instance : (compactSupport l E b o A c).IsTriangulated :=
  show ((realization l E b X (A X)).functor ⋙ SpTowerShriek.F l E b o c ⋙
    (realization l E b Y (A Y)).inverse).IsTriangulated from inferInstance

variable (q : Coordinates l E b) {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

noncomputable instance : (openExtension l E b o q j).CommShift ℤ :=
  show ((realization l E b U (q.abelian U)).functor ⋙ SpTowerShriek.openD l E b (o.openOp j) ⋙
    (realization l E b X (q.abelian X)).inverse).CommShift ℤ from inferInstance

end CompactSupportInstances

/-- Constructible towers are stable under shifts. -/
theorem spConstructibleTorTowers_shift {T : Scheme.{u}} (a : SpCoefficientTowersAbelian l E T)
    {K : spDerivedCoefficientTowers l E T a} (hK : spConstructibleTorTowers l E T a K) (n : ℤ) :
    spConstructibleTorTowers l E T a (K⟦n⟧) := by
  sorry

/-- **Representing pairs for compact support on constructible towers.** For an open immersion
`i : T ⟶ Z` and a proper morphism `g : Z ⟶ Y`, a tower `K` on `Y` admits a representing pair
for `Hom(Rf_{!,•}(-), K)` on constructible towers on `T`, where `Rf_{!,•}` is compact support
for the compactification `(i, g)` of `i ≫ g`: a constructible tower `H` on `T` and a morphism
`ε : Rf_{!,•} H ⟶ K` such that `β ↦ ε ∘ Rf_{!,•}(β)` is a bijection
`Hom(M, H) ≃ Hom(Rf_{!,•} M, K)` for every constructible tower `M` on `T`. -/
def HasRepresentingPair (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) {T Z Y : Scheme.{u}} (i : T ⟶ Z) [IsOpenImmersion i] (g : Z ⟶ Y)
    [IsProper g] (K : spDerivedCoefficientTowers l E Y (q.abelian Y)) : Prop :=
  ∃ (H : spDerivedCoefficientTowers l E T (q.abelian T))
    (_ : spConstructibleTorTowers l E T (q.abelian T) H)
    (ε : (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
      Compactification (i ≫ g))).obj H ⟶ K),
    ∀ M : spDerivedCoefficientTowers l E T (q.abelian T),
      spConstructibleTorTowers l E T (q.abelian T) M →
      Function.Bijective fun β : M ⟶ H ↦
        (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
          Compactification (i ≫ g))).map β ≫ ε

/-- Representing pairs only depend on the open immersion, not on how it is written. -/
theorem HasRepresentingPair.congr {b : SpTowerShriek.Base l E}
    {o : SpTowerShriek.Operations l E b} {q : Coordinates l E b} {T Z Y : Scheme.{u}}
    {i i' : T ⟶ Z} [IsOpenImmersion i] [IsOpenImmersion i'] {g : Z ⟶ Y} [IsProper g]
    {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    (hK : HasRepresentingPair l E b o q i g K) (h : i = i') :
    HasRepresentingPair l E b o q i' g K := by
  subst h
  exact hK

/-- **Representing on extensions by zero.** For an open immersion `e : U ⟶ T`, a pair
`(H, ε)` with `ε : Rf_{!,•} H ⟶ K` represents `Hom(Rf_{!,•}(-), K)` on the extensions by zero
`e_! N` of the constructible towers `N` on `U`. -/
def IsRepresentingOn (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) {T Z Y : Scheme.{u}} (i : T ⟶ Z) [IsOpenImmersion i] (g : Z ⟶ Y)
    [IsProper g] {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    {H : spDerivedCoefficientTowers l E T (q.abelian T)}
    (ε : (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
      Compactification (i ≫ g))).obj H ⟶ K)
    {U : Scheme.{u}} (e : U ⟶ T) [IsOpenImmersion e] : Prop :=
  ∀ N : spDerivedCoefficientTowers l E U (q.abelian U),
    spConstructibleTorTowers l E U (q.abelian U) N →
    Function.Bijective fun β : (openExtension l E b o q e).obj N ⟶ H ↦
      (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
        Compactification (i ≫ g))).map β ≫ ε

/-- **Gluing representing pairs, construction.** Let `U ⟶ T` and `V ⟶ T` be open immersions of
quasi-compact schemes covering the quasi-separated scheme `T`. Given representing pairs on `U`
and on `V`, there is a constructible tower `H` on `T` with a morphism `ε : Rf_{!,•} H ⟶ K`
which represents `Hom(Rf_{!,•}(-), K)` on the extensions by zero of the constructible towers on
`U` and on `V`. -/
theorem exists_isRepresentingOn_of_hasRepresentingPair (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (x : SpTowerShriek.OpenExchange l E b o)
    (_hL : SpTowerShriek.Laws l E b o x) (q : Coordinates l E b)
    {T Z Y U V : Scheme.{u}} [QuasiSeparatedSpace T] [CompactSpace U] [CompactSpace V]
    (i : T ⟶ Z) [IsOpenImmersion i] (g : Z ⟶ Y) [IsProper g]
    (eU : U ⟶ T) (eV : V ⟶ T) [IsOpenImmersion eU] [IsOpenImmersion eV]
    (hcov : eU.opensRange ⊔ eV.opensRange = ⊤)
    {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    (hU : HasRepresentingPair l E b o q (eU ≫ i) g K)
    (hV : HasRepresentingPair l E b o q (eV ≫ i) g K) :
    ∃ (H : spDerivedCoefficientTowers l E T (q.abelian T))
      (_ : spConstructibleTorTowers l E T (q.abelian T) H)
      (ε : (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
        Compactification (i ≫ g))).obj H ⟶ K),
      IsRepresentingOn l E b o q i g ε eU ∧ IsRepresentingOn l E b o q i g ε eV := by
  sorry

/-- **Mayer–Vietoris triangle for constructible towers.** Let `U ⟶ T` and `V ⟶ T` be open
immersions of quasi-compact schemes covering the quasi-separated scheme `T`. Every constructible
tower `M` on `T` is the third vertex of a distinguished triangle
`e_{U!} N₀ ⟶ e_{U!} N₁ ⊞ e_{V!} N₂ ⟶ M ⟶` with constructible towers `N₀`, `N₁` on `U` and
`N₂` on `V` (namely `N₁ = M|_U`, `N₂ = M|_V` and `N₀` the extension by zero of `M|_{U ∩ V}`). -/
theorem exists_distTriang_openExtension (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (x : SpTowerShriek.OpenExchange l E b o)
    (_hL : SpTowerShriek.Laws l E b o x) (q : Coordinates l E b)
    {T U V : Scheme.{u}} [QuasiSeparatedSpace T] [CompactSpace U] [CompactSpace V]
    (eU : U ⟶ T) (eV : V ⟶ T) [IsOpenImmersion eU] [IsOpenImmersion eV]
    (hcov : eU.opensRange ⊔ eV.opensRange = ⊤)
    (M : spDerivedCoefficientTowers l E T (q.abelian T))
    (hM : spConstructibleTorTowers l E T (q.abelian T) M) :
    ∃ (Δ : Triangle (spDerivedCoefficientTowers l E T (q.abelian T))) (_ : Δ ∈ distTriang _)
      (N₀ N₁ : spDerivedCoefficientTowers l E U (q.abelian U))
      (N₂ : spDerivedCoefficientTowers l E V (q.abelian V)),
      spConstructibleTorTowers l E U (q.abelian U) N₀ ∧
      spConstructibleTorTowers l E U (q.abelian U) N₁ ∧
      spConstructibleTorTowers l E V (q.abelian V) N₂ ∧
      Nonempty (Δ.obj₁ ≅ (openExtension l E b o q eU).obj N₀) ∧
      Nonempty (Δ.obj₂ ≅
        (openExtension l E b o q eU).obj N₁ ⊞ (openExtension l E b o q eV).obj N₂) ∧
      Nonempty (Δ.obj₃ ≅ M) := by
  sorry

/-- **Gluing representing pairs.** Let `U ⟶ T` and `V ⟶ T` be open immersions of quasi-compact
schemes covering the quasi-separated scheme `T`. If `K` admits representing pairs on `U` and on
`V`, then it admits a representing pair on `T`. -/
theorem hasRepresentingPair_of_cover (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (x : SpTowerShriek.OpenExchange l E b o)
    (hL : SpTowerShriek.Laws l E b o x) (q : Coordinates l E b)
    {T Z Y U V : Scheme.{u}} [QuasiSeparatedSpace T] [CompactSpace U] [CompactSpace V]
    (i : T ⟶ Z) [IsOpenImmersion i] (g : Z ⟶ Y) [IsProper g]
    (eU : U ⟶ T) (eV : V ⟶ T) [IsOpenImmersion eU] [IsOpenImmersion eV]
    (hcov : eU.opensRange ⊔ eV.opensRange = ⊤)
    {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    (hU : HasRepresentingPair l E b o q (eU ≫ i) g K)
    (hV : HasRepresentingPair l E b o q (eV ≫ i) g K) :
    HasRepresentingPair l E b o q i g K := by
  obtain ⟨H, hH, ε, hεU, hεV⟩ :=
    exists_isRepresentingOn_of_hasRepresentingPair l E b o x hL q i g eU eV hcov hU hV
  refine ⟨H, hH, ε, fun M hM ↦ ?_⟩
  obtain ⟨Δ, hΔ, N₀, N₁, N₂, h₀, h₁, h₂, ⟨e₀⟩, ⟨e₁⟩, ⟨e₂⟩⟩ :=
    exists_distTriang_openExtension l E b o x hL q eU eV hcov M hM
  let G := F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ : Compactification (i ≫ g))
  have shiftU : ∀ N : spDerivedCoefficientTowers l E U (q.abelian U),
      spConstructibleTorTowers l E U (q.abelian U) N →
      Function.Bijective fun β : ((openExtension l E b o q eU).obj N)⟦(1 : ℤ)⟧ ⟶ H ↦
        G.map β ≫ ε := fun N hN ↦
    Functor.bijective_map_comp_of_iso G ε
      (((openExtension l E b o q eU).commShiftIso (1 : ℤ)).app N).symm
      (hεU _ (spConstructibleTorTowers_shift l E (q.abelian U) hN 1))
  have shiftV : ∀ N : spDerivedCoefficientTowers l E V (q.abelian V),
      spConstructibleTorTowers l E V (q.abelian V) N →
      Function.Bijective fun β : ((openExtension l E b o q eV).obj N)⟦(1 : ℤ)⟧ ⟶ H ↦
        G.map β ≫ ε := fun N hN ↦
    Functor.bijective_map_comp_of_iso G ε
      (((openExtension l E b o q eV).commShiftIso (1 : ℤ)).app N).symm
      (hεV _ (spConstructibleTorTowers_shift l E (q.abelian V) hN 1))
  have := preservesBinaryBiproducts_of_preservesBinaryProducts
    (shiftFunctor (spDerivedCoefficientTowers l E T (q.abelian T)) (1 : ℤ))
  refine Functor.bijective_map_comp_of_iso G ε e₂.symm
    (Functor.bijective_map_comp_of_distTriang G ε Δ hΔ
      (Functor.bijective_map_comp_of_iso G ε e₀ (hεU N₀ h₀))
      (Functor.bijective_map_comp_of_iso G ε e₁
        (Functor.bijective_map_comp_biprod G ε (hεU N₁ h₁) (hεV N₂ h₂)))
      (Functor.bijective_map_comp_of_iso G ε ((shiftFunctor _ (1 : ℤ)).mapIso e₀)
        (shiftU N₀ h₀))
      (Functor.bijective_map_comp_of_iso G ε
        ((shiftFunctor _ (1 : ℤ)).mapIso e₁ ≪≫ (shiftFunctor _ (1 : ℤ)).mapBiprod _ _)
        (Functor.bijective_map_comp_biprod G ε (shiftU N₁ h₁) (shiftV N₂ h₂))))

/-- **Representing pairs on étale charts.** Let `f : X ⟶ Y` be a smooth morphism of separated
schemes of finite type over a field `k` in which `ℓ` is invertible, with a compactification
`c`, and let `K` be a constructible tower on `Y`. For an affine open chart `ι : W ⟶ X` with an
étale morphism `e : W ⟶ 𝔸ⁿ_Y` over `Y`, the tower `K` admits a representing pair on `W`. -/
theorem hasRepresentingPair_of_etale_affineSpace (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (x : SpTowerShriek.OpenExchange l E b o) (_hL : SpTowerShriek.Laws l E b o x)
    (q : Coordinates l E b) (_h : Preservation l E k b o q) {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Smooth f]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (c : Compactification f)
    {W : Scheme.{u}} [IsAffine W] (ι : W ⟶ X) [IsOpenImmersion ι] {n : ℕ}
    (e : W ⟶ 𝔸(ULift.{u} (Fin n); Y)) [Etale e]
    (_he : e ≫ 𝔸(ULift.{u} (Fin n); Y) ↘ Y = ι ≫ f)
    {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    (_hK : spConstructibleTorTowers l E Y (q.abelian Y) K) :
    HasRepresentingPair l E b o q (ι ≫ c.i) c.g K := by
  sorry

/-- Representing pairs on two quasi-compact open subschemes of a quasi-separated scheme glue to
a representing pair on their union. -/
theorem hasRepresentingPair_sup (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (x : SpTowerShriek.OpenExchange l E b o)
    (hL : SpTowerShriek.Laws l E b o x) (q : Coordinates l E b)
    {X Z Y : Scheme.{u}} [QuasiSeparatedSpace X] (i : X ⟶ Z) [IsOpenImmersion i] (g : Z ⟶ Y)
    [IsProper g] {A B : X.Opens} (hA : IsCompact (A : Set X)) (hB : IsCompact (B : Set X))
    {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    (hKA : HasRepresentingPair l E b o q (A.ι ≫ i) g K)
    (hKB : HasRepresentingPair l E b o q (B.ι ≫ i) g K) :
    HasRepresentingPair l E b o q ((A ⊔ B).ι ≫ i) g K := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have : QuasiSeparatedSpace (A ⊔ B : X.Opens) :=
    (quasiSeparated_iff_quasiSeparatedSpace (A ⊔ B).ι).1 inferInstance
  refine hasRepresentingPair_of_cover l E b o x hL q ((A ⊔ B).ι ≫ i) g
    (X.homOfLE le_sup_left) (X.homOfLE le_sup_right) ?_
    (hKA.congr l E (by rw [← Category.assoc, Scheme.homOfLE_ι]))
    (hKB.congr l E (by rw [← Category.assoc, Scheme.homOfLE_ι]))
  refine eq_top_iff.2 fun t _ ↦ ?_
  obtain ⟨y, hy⟩ := t
  rcases (TopologicalSpace.Opens.mem_sup.1 hy) with hyA | hyB
  · exact Or.inl ⟨⟨y, hyA⟩, Scheme.homOfLE_apply' le_sup_left y hyA⟩
  · exact Or.inr ⟨⟨y, hyB⟩, Scheme.homOfLE_apply' le_sup_right y hyB⟩

/-- **Representing pairs for smooth morphisms.** Let `f : X ⟶ Y` be a smooth morphism of
separated schemes of finite type over a field `k` in which `ℓ` is invertible, with a
compactification `c`. Every constructible tower `K` on `Y` admits a representing pair for
`Hom(Rf_{!,•}(-), K)` on constructible towers on `X`. -/
theorem hasRepresentingPair_of_smooth (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (x : SpTowerShriek.OpenExchange l E b o) (hL : SpTowerShriek.Laws l E b o x)
    (q : Coordinates l E b) (h : Preservation l E k b o q) {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Smooth f]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (c : Compactification f)
    {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    (hK : spConstructibleTorTowers l E Y (q.abelian Y) K) :
    HasRepresentingPair l E b o q c.i c.g K := by
  have : QuasiSeparatedSpace X :=
    (quasiSeparated_iff_quasiSeparatedSpace (X ↘ Spec (.of k))).1 inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  rcases isEmpty_or_nonempty X with hX | hX
  · let e := (isInitialOfIsEmpty (X := X)).to (𝔸(ULift.{u} (Fin 0); Y))
    have : Etale e := inferInstance
    exact (hasRepresentingPair_of_etale_affineSpace l E k b o x hL q h f c (𝟙 X) e
      ((isInitialOfIsEmpty (X := X)).hom_ext _ _) hK).congr l E (Category.id_comp _)
  -- Every point lies in a quasi-compact open subscheme carrying a representing pair.
  have chart : ∀ p : X, ∃ O : X.Opens, p ∈ O ∧ IsCompact (O : Set X) ∧
      HasRepresentingPair l E b o q (O.ι ≫ c.i) c.g K := by
    intro p
    obtain ⟨W, ι, _, _, hp, n, e, _, he⟩ := Smooth.exists_etale_affineSpace f p
    have : QuasiSeparatedSpace ι.opensRange :=
      (quasiSeparated_iff_quasiSeparatedSpace ι.opensRange.ι).1 inferInstance
    have hW := hasRepresentingPair_of_etale_affineSpace l E k b o x hL q h f c ι e he hK
    refine ⟨ι.opensRange, hp, isCompact_range ι.base.hom.continuous, ?_⟩
    refine hasRepresentingPair_of_cover l E b o x hL q (ι.opensRange.ι ≫ c.i) c.g
      ι.isoOpensRange.hom ι.isoOpensRange.hom ?_ (hW.congr l E ?_) (hW.congr l E ?_)
    · rw [Scheme.Hom.opensRange_of_isIso ι.isoOpensRange.hom, sup_idem]
    all_goals rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
  choose O hpO hO hKO using chart
  -- Finite unions of these open subschemes carry representing pairs.
  have union : ∀ s : Finset X, s.Nonempty → IsCompact ((s.sup O : X.Opens) : Set X) ∧
      HasRepresentingPair l E b o q ((s.sup O).ι ≫ c.i) c.g K := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton p => rw [Finset.sup_singleton]; exact ⟨hO p, hKO p⟩
    | cons p s hps _ ih =>
      rw [Finset.sup_cons]
      exact ⟨by simpa using (hO p).union ih.1,
        hasRepresentingPair_sup l E b o x hL q c.i c.g (hO p) ih.1 (hKO p) ih.2⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ (O p : Set X))
    (fun p ↦ (O p).isOpen) (fun p _ ↦ Set.mem_iUnion.2 ⟨p, hpO p⟩)
  have hsne : s.Nonempty := by
    obtain ⟨p⟩ := hX
    obtain ⟨p', hp', -⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ p))
    exact ⟨p', hp'⟩
  have htop : s.sup O = ⊤ := by
    refine eq_top_iff.2 fun p _ ↦ ?_
    obtain ⟨p', hp', hp⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ p))
    exact Finset.le_sup (f := O) hp' hp
  obtain ⟨hc, hKs⟩ := union s hsne
  have : CompactSpace (s.sup O : X.Opens) := isCompact_iff_compactSpace.mp hc
  exact hasRepresentingPair_of_cover l E b o x hL q c.i c.g (s.sup O).ι (s.sup O).ι
    (by rw [Scheme.Opens.opensRange_ι, htop, sup_idem]) hKs hKs

end AlgebraicGeometry.ProEtale.SpTowerCalculus
