/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerShriekInterfaces
public import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import WeilConjectures.Mathlib.CategoryTheory.Triangulated.Yoneda
public import WeilConjectures.CategoryTheory.FilteredTwoColimitAdjunction
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersShift
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersOpen
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersTriangulated
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerOpenRestriction
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerMayerVietoris

/-!
# Gluing representing pairs for compact support on constructible towers

Let `i : T ⟶ Z` be an open immersion and `g : Z ⟶ Y` a proper morphism. A *representing pair* for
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
  only the shape of its terms is recorded: `N₁ = M|_U`, `N₂ = M|_V` and `N₀ = j'_!(M|_W)` for
  `j' : W ⟶ U`, so that `j_{W!}(M|_W) = j_{U!} N₀`.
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

noncomputable instance (e : U ⟶ X) : (etalePullback l E b o q e).CommShift ℤ :=
  show ((realization l E b X (q.abelian X)).functor ⋙ SpTowerShriek.pull l E b (o.geometry e) ⋙
    (realization l E b U (q.abelian U)).inverse).CommShift ℤ from inferInstance

instance (e : U ⟶ X) : (etalePullback l E b o q e).IsTriangulated :=
  show ((realization l E b X (q.abelian X)).functor ⋙ SpTowerShriek.pull l E b (o.geometry e) ⋙
    (realization l E b U (q.abelian U)).inverse).IsTriangulated from inferInstance

end CompactSupportInstances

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

section GluingLemmas

/-- For a fully faithful functor `L`, post-composition with `L.map f` is bijective on morphisms
out of `L.obj X` if and only if post-composition with `f` is bijective on morphisms out of `X`. -/
theorem _root_.CategoryTheory.Functor.FullyFaithful.bijective_comp_map_iff {C D : Type*}
    [Category* C] [Category* D] {L : C ⥤ D} (hL : L.FullyFaithful) (X : C) {A B : C}
    (f : A ⟶ B) :
    Function.Bijective (fun β : L.obj X ⟶ L.obj A ↦ β ≫ L.map f) ↔
      Function.Bijective (fun β : X ⟶ A ↦ β ≫ f) := by
  have key : (fun β : L.obj X ⟶ L.obj A ↦ β ≫ L.map f) ∘ L.map =
      L.map ∘ (fun β : X ⟶ A ↦ β ≫ f) := by
    funext β
    simp
  rw [← Function.Bijective.of_comp_iff _ (hL.map_bijective X A), key]
  exact Function.Bijective.of_comp_iff' (hL.map_bijective X B) _

/-- For an adjunction `L ⊣ R` with `L` fully faithful, post-composition with the counit
`L R H ⟶ H` is bijective on morphisms out of `L N`. -/
theorem _root_.CategoryTheory.Adjunction.bijective_comp_counit_app {C D : Type*}
    [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (hL : L.FullyFaithful)
    (N : C) (H : D) :
    Function.Bijective (fun β : L.obj N ⟶ L.obj (R.obj H) ↦ β ≫ adj.counit.app H) := by
  have key : (fun β : L.obj N ⟶ L.obj (R.obj H) ↦ β ≫ adj.counit.app H) ∘ L.map =
      (adj.homEquiv N H).symm := by
    funext β
    simp [Adjunction.homEquiv_counit]
  rw [← Function.Bijective.of_comp_iff _ (hL.map_bijective N (R.obj H)), key]
  exact (adj.homEquiv N H).symm.bijective

/-- Let `F` be a triangulated functor and `A ⟶ B₁ ⊞ B₂ ⟶ X ⟶` a distinguished triangle. If `F`
sends the component `A ⟶ B₂` to an isomorphism, it sends the composite `B₁ ⟶ X` to an
isomorphism. -/
theorem _root_.CategoryTheory.Functor.isIso_map_inl_comp_of_distTriang {C D : Type*}
    [Category* C] [Category* D] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Additive] {A B₁ B₂ X : C}
    (u : A ⟶ B₁ ⊞ B₂)
    (v : B₁ ⊞ B₂ ⟶ X) (w : X ⟶ A⟦(1 : ℤ)⟧) (hT : Triangle.mk u v w ∈ distTriang C)
    (h : IsIso (F.map (u ≫ biprod.snd))) : IsIso (F.map (biprod.inl ≫ v)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have : IsIso ((F.mapTriangle.obj (Triangle.mk u v w)).mor₁ ≫ (F.mapBiprod B₁ B₂).hom ≫
      biprod.snd) := by
    rw [Functor.mapBiprod_hom, biprod.lift_snd]
    simpa using h
  have h' := Triangle.isIso_inl_comp_mor₂ (F.map_distinguished _ hT) (F.mapBiprod B₁ B₂)
  rw [Functor.mapBiprod_inv, biprod.inl_desc_assoc] at h'
  simpa using h'

/-- Let `F` be a triangulated functor and `A ⟶ B₁ ⊞ B₂ ⟶ X ⟶` a distinguished triangle. If `F`
sends the component `A ⟶ B₁` to an isomorphism, it sends the composite `B₂ ⟶ X` to an
isomorphism. -/
theorem _root_.CategoryTheory.Functor.isIso_map_inr_comp_of_distTriang {C D : Type*}
    [Category* C] [Category* D] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Additive] {A B₁ B₂ X : C}
    (u : A ⟶ B₁ ⊞ B₂)
    (v : B₁ ⊞ B₂ ⟶ X) (w : X ⟶ A⟦(1 : ℤ)⟧) (hT : Triangle.mk u v w ∈ distTriang C)
    (h : IsIso (F.map (u ≫ biprod.fst))) : IsIso (F.map (biprod.inr ≫ v)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have : IsIso ((F.mapTriangle.obj (Triangle.mk u v w)).mor₁ ≫
      (F.mapBiprod B₁ B₂ ≪≫ biprod.braiding _ _).hom ≫ biprod.snd) := by
    rw [Iso.trans_hom, Category.assoc, biprod.braiding, biprod.lift_snd, Functor.mapBiprod_hom,
      biprod.lift_fst]
    simpa using h
  have h' := Triangle.isIso_inl_comp_mor₂ (F.map_distinguished _ hT)
    (F.mapBiprod B₁ B₂ ≪≫ biprod.braiding _ _)
  rw [Iso.trans_inv, Category.assoc, biprod.braiding, Functor.mapBiprod_inv] at h'
  simpa using h'


/-- Extension by zero along an open immersion is fully faithful, since the unit of the open
adjunction is an isomorphism. -/
noncomputable def openExtensionFullyFaithful (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {U T : Scheme.{u}}
    (j : U ⟶ T) [IsOpenImmersion j] : (openExtension l E b o q j).FullyFaithful :=
  haveI := isIso_openAdjunction_unit l E b o q j
  haveI : IsIso (openAdjunction l E b o q j).unit := NatIso.isIso_of_isIso_app _
  (openAdjunction l E b o q j).fullyFaithfulLOfIsIsoUnit

/-- Restriction to an open subscheme sends the counit of the open adjunction to an
isomorphism. -/
theorem isIso_etalePullback_map_openAdjunction_counit (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {U T : Scheme.{u}}
    (j : U ⟶ T) [IsOpenImmersion j] (M : spDerivedCoefficientTowers l E T (q.abelian T)) :
    IsIso ((etalePullback l E b o q j).map ((openAdjunction l E b o q j).counit.app M)) := by
  have := isIso_openAdjunction_unit l E b o q j ((etalePullback l E b o q j).obj M)
  have : IsIso ((openAdjunction l E b o q j).unit.app ((etalePullback l E b o q j).obj M) ≫
      (etalePullback l E b o q j).map ((openAdjunction l E b o q j).counit.app M)) := by
    rw [Adjunction.right_triangle_components]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_left ((openAdjunction l E b o q j).unit.app _) _

/-- Base change: for a pullback square of open immersions `h : U' ⟶ V`, `j' : U' ⟶ U`,
`eV : V ⟶ T`, `eU : U ⟶ T`, if `h^*` sends a morphism `f` to an isomorphism, then so does
`eU^* eV_!`. -/
theorem isIso_etalePullback_map_openExtension_map (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (x : SpTowerShriek.OpenExchange l E b o)
    (q : Coordinates l E b) {U' U V T : Scheme.{u}} (h : U' ⟶ V) (j' : U' ⟶ U) (eV : V ⟶ T)
    (eU : U ⟶ T) [IsOpenImmersion eV] [IsOpenImmersion j'] (sq : IsPullback h j' eV eU)
    {M N : spDerivedCoefficientTowers l E V (q.abelian V)} (f : M ⟶ N)
    (hf : IsIso ((etalePullback l E b o q h).map f)) :
    IsIso ((etalePullback l E b o q eU).map ((openExtension l E b o q eV).map f)) :=
  (NatIso.isIso_map_iff (openExtensionBaseChange l E b o q x h j' eV eU sq) f).2
    (inferInstanceAs (IsIso ((openExtension l E b o q j').map ((etalePullback l E b o q h).map f))))

/-- Extensions by zero along equal open immersions are isomorphic. -/
theorem nonempty_openExtension_obj_iso_of_eq (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {U T : Scheme.{u}}
    {j j' : U ⟶ T} [IsOpenImmersion j] [IsOpenImmersion j'] (h : j = j')
    (N : spDerivedCoefficientTowers l E U (q.abelian U)) :
    Nonempty ((openExtension l E b o q j).obj N ≅ (openExtension l E b o q j').obj N) := by
  subst h
  exact ⟨Iso.refl _⟩

/-- If `(H, ε)` represents `Hom(R(f e)_{!,•}(-), K)` at `N`, then `e_! H`, with the composite
`θ : Rf_{!,•} e_! H ≅ R(f e)_{!,•} H ⟶ K`, represents `Hom(Rf_{!,•}(-), K)` at `e_! N`. -/
theorem bijective_map_comp_openExtensionCompactSupportIso (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {T Z Y U : Scheme.{u}}
    (i : T ⟶ Z) [IsOpenImmersion i] (g : Z ⟶ Y) [IsProper g] (e : U ⟶ T) [IsOpenImmersion e]
    {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    {H N : spDerivedCoefficientTowers l E U (q.abelian U)}
    (ε : (F l E b o q (⟨Z, g, e ≫ i, rfl, inferInstance, inferInstance⟩ :
      Compactification ((e ≫ i) ≫ g))).obj H ⟶ K)
    (h : Function.Bijective fun β : N ⟶ H ↦
      (F l E b o q (⟨Z, g, e ≫ i, rfl, inferInstance, inferInstance⟩ :
        Compactification ((e ≫ i) ≫ g))).map β ≫ ε) :
    Function.Bijective fun β : (openExtension l E b o q e).obj N ⟶
        (openExtension l E b o q e).obj H ↦
      (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
        Compactification (i ≫ g))).map β ≫
        (openExtensionCompactSupportIso l E b o q i g e).hom.app H ≫ ε := by
  refine (Function.Bijective.of_comp_iff _
    ((openExtensionFullyFaithful l E b o q e).map_bijective N H)).1 ?_
  have key : (fun β : (openExtension l E b o q e).obj N ⟶ (openExtension l E b o q e).obj H ↦
      (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
        Compactification (i ≫ g))).map β ≫
        (openExtensionCompactSupportIso l E b o q i g e).hom.app H ≫ ε) ∘
        (openExtension l E b o q e).map =
      (fun γ ↦ (openExtensionCompactSupportIso l E b o q i g e).hom.app N ≫ γ) ∘
        (fun β : N ⟶ H ↦ (F l E b o q (⟨Z, g, e ≫ i, rfl, inferInstance, inferInstance⟩ :
          Compactification ((e ≫ i) ≫ g))).map β ≫ ε) := by
    funext β
    exact (openExtensionCompactSupportIso l E b o q i g e).hom.naturality_assoc β ε
  rw [key]
  refine Function.Bijective.comp ⟨fun _ _ hγ ↦ (cancel_epi _).1 hγ, fun γ ↦
    ⟨(openExtensionCompactSupportIso l E b o q i g e).inv.app N ≫ γ, by simp⟩⟩ h

/-- Let `(H', ε')` be a representing pair for `Hom(R(f e)_{!,•}(-), K)` on the constructible
towers on `U`, and `ψ : e_! H' ⟶ H` a morphism compatible with `ε'` and `ε : Rf_{!,•} H ⟶ K`
whose restriction to `U` is an isomorphism. Then `(H, ε)` represents `Hom(Rf_{!,•}(-), K)` on
the extensions by zero from `U`. -/
theorem isRepresentingOn_of_isIso_etalePullback_map (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {T Z Y U : Scheme.{u}}
    (i : T ⟶ Z) [IsOpenImmersion i] (g : Z ⟶ Y) [IsProper g] (e : U ⟶ T) [IsOpenImmersion e]
    {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    {H : spDerivedCoefficientTowers l E T (q.abelian T)}
    (ε : (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
      Compactification (i ≫ g))).obj H ⟶ K)
    {H' : spDerivedCoefficientTowers l E U (q.abelian U)}
    (ε' : (F l E b o q (⟨Z, g, e ≫ i, rfl, inferInstance, inferInstance⟩ :
      Compactification ((e ≫ i) ≫ g))).obj H' ⟶ K)
    (hε' : ∀ N : spDerivedCoefficientTowers l E U (q.abelian U),
      spConstructibleTorTowers l E U (q.abelian U) N →
      Function.Bijective fun β : N ⟶ H' ↦
        (F l E b o q (⟨Z, g, e ≫ i, rfl, inferInstance, inferInstance⟩ :
          Compactification ((e ≫ i) ≫ g))).map β ≫ ε')
    (ψ : (openExtension l E b o q e).obj H' ⟶ H)
    (hψ : (F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ :
      Compactification (i ≫ g))).map ψ ≫ ε =
        (openExtensionCompactSupportIso l E b o q i g e).hom.app H' ≫ ε')
    (hiso : IsIso ((etalePullback l E b o q e).map ψ)) :
    IsRepresentingOn l E b o q i g ε e := by
  intro N hN
  rw [bijective_map_comp_openExtension_iff]
  have := isIso_openAdjunction_unit l E b o q e H'
  let s := (openAdjunction l E b o q e).unit.app H' ≫ (etalePullback l E b o q e).map ψ
  have key : (F l E b o q (⟨Z, g, e ≫ i, rfl, inferInstance, inferInstance⟩ :
      Compactification ((e ≫ i) ≫ g))).map s ≫ restrictCounit l E b o q i g e ε = ε' := by
    dsimp only [s, restrictCounit]
    rw [Functor.map_comp_assoc, NatTrans.naturality_assoc, Functor.comp_map,
      ← Functor.map_comp_assoc]
    erw [(openAdjunction l E b o q e).counit_naturality ψ]
    rw [Functor.map_comp_assoc, hψ, NatTrans.naturality_assoc, Functor.comp_map,
      ← Functor.map_comp_assoc]
    erw [(openAdjunction l E b o q e).left_triangle_components H']
    simp
  refine Functor.bijective_map_comp_of_iso _ (Iso.refl N) (asIso s).symm (Iso.refl K) _ _ ?_
    (hε' N hN)
  rw [← key]
  simp

end GluingLemmas

-- The construction does not use the covering hypothesis `hcov`.
set_option linter.unusedVariables false in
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
  obtain ⟨HU, hHU, εU, hεU⟩ := hU
  obtain ⟨HV, hHV, εV, hεV⟩ := hV
  have : QuasiSeparatedSpace U := (quasiSeparated_iff_quasiSeparatedSpace eU).1 inferInstance
  have : QuasiSeparatedSpace V := (quasiSeparated_iff_quasiSeparatedSpace eV).1 inferInstance
  let G := F l E b o q (⟨Z, g, i, rfl, inferInstance, inferInstance⟩ : Compactification (i ≫ g))
  let a := pullback.fst eU eV
  let a' := pullback.snd eU eV
  -- The counits `Rf_{!,•} e_{U!} H_U ⟶ K` and `Rf_{!,•} e_{V!} H_V ⟶ K`.
  let θU := (openExtensionCompactSupportIso l E b o q i g eU).hom.app HU ≫ εU
  let θV := (openExtensionCompactSupportIso l E b o q i g eV).hom.app HV ≫ εV
  -- The restrictions of `H_U` and `H_V` to `W = U ×_T V`, extended by zero to `T`.
  let P := (openExtension l E b o q eU).obj
    ((openExtension l E b o q a).obj ((etalePullback l E b o q a).obj HU))
  let P' := (openExtension l E b o q eV).obj
    ((openExtension l E b o q a').obj ((etalePullback l E b o q a').obj HV))
  let φU₀ : P ⟶ (openExtension l E b o q eU).obj HU :=
    (openExtension l E b o q eU).map ((openAdjunction l E b o q a).counit.app HU)
  let φV₀ : P' ⟶ (openExtension l E b o q eV).obj HV :=
    (openExtension l E b o q eV).map ((openAdjunction l E b o q a').counit.app HV)
  let θP := G.map φU₀ ≫ θU
  let θP' := G.map φV₀ ≫ θV
  have hP (N : spDerivedCoefficientTowers l E (pullback eU eV) (q.abelian (pullback eU eV)))
      (hN : spConstructibleTorTowers l E _ (q.abelian (pullback eU eV)) N) :
      Function.Bijective fun β : (openExtension l E b o q eU).obj
          ((openExtension l E b o q a).obj N) ⟶ P ↦ G.map β ≫ θP := by
    have key : (fun β : (openExtension l E b o q eU).obj
        ((openExtension l E b o q a).obj N) ⟶ P ↦ G.map β ≫ θP) =
        (fun γ ↦ G.map γ ≫ θU) ∘ (fun β ↦ β ≫ φU₀) := by
      funext β
      simp [θP]
    rw [key]
    exact (bijective_map_comp_openExtensionCompactSupportIso l E b o q i g eU εU
      (hεU _ (spConstructibleTorTowers_openExtension l E b o q a hN))).comp
      (((openExtensionFullyFaithful l E b o q eU).bijective_comp_map_iff _ _).2
        ((openAdjunction l E b o q a).bijective_comp_counit_app
          (openExtensionFullyFaithful l E b o q a) N HU))
  have hP' (N : spDerivedCoefficientTowers l E (pullback eU eV) (q.abelian (pullback eU eV)))
      (hN : spConstructibleTorTowers l E _ (q.abelian (pullback eU eV)) N) :
      Function.Bijective fun β : (openExtension l E b o q eV).obj
          ((openExtension l E b o q a').obj N) ⟶ P' ↦ G.map β ≫ θP' := by
    have key : (fun β : (openExtension l E b o q eV).obj
        ((openExtension l E b o q a').obj N) ⟶ P' ↦ G.map β ≫ θP') =
        (fun γ ↦ G.map γ ≫ θV) ∘ (fun β ↦ β ≫ φV₀) := by
      funext β
      simp [θP']
    rw [key]
    exact (bijective_map_comp_openExtensionCompactSupportIso l E b o q i g eV εV
      (hεV _ (spConstructibleTorTowers_openExtension l E b o q a' hN))).comp
      (((openExtensionFullyFaithful l E b o q eV).bijective_comp_map_iff _ _).2
        ((openAdjunction l E b o q a').bijective_comp_counit_app
          (openExtensionFullyFaithful l E b o q a') N HV))
  have hκ (N : spDerivedCoefficientTowers l E (pullback eU eV) (q.abelian (pullback eU eV))) :
      Nonempty ((openExtension l E b o q eU).obj ((openExtension l E b o q a).obj N) ≅
        (openExtension l E b o q eV).obj ((openExtension l E b o q a').obj N)) := by
    obtain ⟨κ⟩ := nonempty_openExtension_obj_iso_of_eq l E b o q
      (pullback.condition (f := eU) (g := eV)) N
    exact ⟨(openExtensionComp l E b o q a eU).app N ≪≫ κ ≪≫
      ((openExtensionComp l E b o q a' eV).app N).symm⟩
  have hHUW := spConstructibleTorTowers_etalePullback l E b o q a hHU
  have hHVW := spConstructibleTorTowers_etalePullback l E b o q a' hHV
  obtain ⟨κ₁⟩ := hκ ((etalePullback l E b o q a).obj HU)
  obtain ⟨κ₂⟩ := hκ ((etalePullback l E b o q a').obj HV)
  -- The two restrictions to `W` are isomorphic, compatibly with the counits.
  obtain ⟨τ, hτ⟩ := G.exists_iso_map_comp_eq θP θP'
    (G.bijective_map_comp_of_iso κ₁ (Iso.refl _) (Iso.refl K) θP' θP' (by simp)
      (hP' _ hHUW)).2
    (G.bijective_map_comp_of_iso κ₂.symm (Iso.refl _) (Iso.refl K) θP θP (by simp)
      (hP _ hHVW)).2
    (hP _ hHUW).1 (hP' _ hHVW).1
  let φV : P ⟶ (openExtension l E b o q eV).obj HV := τ.hom ≫ φV₀
  have hφV : G.map φV ≫ θV = θP := by
    rw [Functor.map_comp_assoc]
    exact hτ
  obtain ⟨H, ψ, δ, hT⟩ := distinguished_cocone_triangle (biprod.lift φU₀ (-φV))
  let θ' : G.obj ((openExtension l E b o q eU).obj HU ⊞ (openExtension l E b o q eV).obj HV) ⟶
      K := G.map biprod.fst ≫ θU + G.map biprod.snd ≫ θV
  obtain ⟨ε, hε⟩ : ∃ ε, θ' = G.map ψ ≫ ε :=
    Triangle.yoneda_exact₂ _ (G.map_distinguished _ hT) θ' (by
      simp [θ', Preadditive.comp_add, ← G.map_comp_assoc, hφV, θP])
  have hctf : spConstructibleTorTowers l E T (q.abelian T) H :=
    spConstructibleTorTowers_ext₃ l E (q.abelian T) _ hT
      (spConstructibleTorTowers_openExtension l E b o q eU
        (spConstructibleTorTowers_openExtension l E b o q a hHUW))
      (spConstructibleTorTowers_biprod l E (q.abelian T)
        (spConstructibleTorTowers_openExtension l E b o q eU hHU)
        (spConstructibleTorTowers_openExtension l E b o q eV hHV))
  refine ⟨H, hctf, ε, ?_, ?_⟩
  · refine isRepresentingOn_of_isIso_etalePullback_map l E b o q i g eU ε εU hεU
      (biprod.inl ≫ ψ) ?_ ?_
    · rw [Functor.map_comp_assoc, ← hε]
      simp [G, θ', θU, Preadditive.comp_add, ← Functor.map_comp_assoc]
    · refine Functor.isIso_map_inl_comp_of_distTriang _ _ ψ δ hT ?_
      rw [biprod.lift_snd, Functor.map_neg]
      have : IsIso ((etalePullback l E b o q eU).map φV) := by
        have := isIso_etalePullback_map_openExtension_map l E b o x q a' a eV eU
          (IsPullback.of_hasPullback eU eV).flip _
          (isIso_etalePullback_map_openAdjunction_counit l E b o q a' HV)
        dsimp only [φV]
        rw [Functor.map_comp]
        infer_instance
      exact ⟨-inv ((etalePullback l E b o q eU).map φV), by simp, by simp⟩
  · refine isRepresentingOn_of_isIso_etalePullback_map l E b o q i g eV ε εV hεV
      (biprod.inr ≫ ψ) ?_ ?_
    · rw [Functor.map_comp_assoc, ← hε]
      simp [G, θ', θV, Preadditive.comp_add, ← Functor.map_comp_assoc]
    · refine Functor.isIso_map_inr_comp_of_distTriang _ _ ψ δ hT ?_
      rw [biprod.lift_fst]
      exact isIso_etalePullback_map_openExtension_map l E b o x q a a' eU eV
        (IsPullback.of_hasPullback eU eV) _
        (isIso_etalePullback_map_openAdjunction_counit l E b o q a HU)

/-- **Mayer–Vietoris triangle for constructible towers.** Let `U ⟶ T` and `V ⟶ T` be open
immersions of quasi-compact schemes covering the quasi-separated scheme `T`. Every constructible
tower `M` on `T` is the third vertex of a distinguished triangle
`e_{U!} N₀ ⟶ e_{U!} N₁ ⊞ e_{V!} N₂ ⟶ M ⟶` with constructible towers `N₀`, `N₁` on `U` and
`N₂` on `V`. -/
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
  obtain ⟨Δ, hΔ, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ :=
    exists_distTriang_openExtension_mayerVietoris l E b o x _hL q eU eV hcov M
  have : QuasiSeparatedSpace U := (quasiSeparated_iff_quasiSeparatedSpace eU).1 inferInstance
  refine ⟨Δ, hΔ, (openExtension l E b o q (pullback.fst eU eV)).obj
    ((etalePullback l E b o q (pullback.fst eU eV ≫ eU)).obj M), _, _,
    spConstructibleTorTowers_openExtension l E b o q _
      (spConstructibleTorTowers_etalePullback l E b o q _ hM),
    spConstructibleTorTowers_etalePullback l E b o q _ hM,
    spConstructibleTorTowers_etalePullback l E b o q _ hM,
    ⟨e₁ ≪≫ ((openExtensionComp l E b o q _ eU).app _).symm⟩, ⟨e₂⟩, ⟨e₃⟩⟩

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
  have iso : ∀ {A A' : spDerivedCoefficientTowers l E T (q.abelian T)} (σ : A ≅ A'),
      Function.Bijective (fun β : A' ⟶ H ↦ G.map β ≫ ε) →
      Function.Bijective (fun β : A ⟶ H ↦ G.map β ≫ ε) := fun σ ↦
    G.bijective_map_comp_of_iso σ (Iso.refl H) (Iso.refl K) ε ε (by simp)
  have shiftU : ∀ N : spDerivedCoefficientTowers l E U (q.abelian U),
      spConstructibleTorTowers l E U (q.abelian U) N →
      Function.Bijective fun β : ((openExtension l E b o q eU).obj N)⟦(1 : ℤ)⟧ ⟶ H ↦
        G.map β ≫ ε := fun N hN ↦
    iso
      (((openExtension l E b o q eU).commShiftIso (1 : ℤ)).app N).symm
      (hεU _ (spConstructibleTorTowers_shift l E (q.abelian U) hN 1))
  have shiftV : ∀ N : spDerivedCoefficientTowers l E V (q.abelian V),
      spConstructibleTorTowers l E V (q.abelian V) N →
      Function.Bijective fun β : ((openExtension l E b o q eV).obj N)⟦(1 : ℤ)⟧ ⟶ H ↦
        G.map β ≫ ε := fun N hN ↦
    iso
      (((openExtension l E b o q eV).commShiftIso (1 : ℤ)).app N).symm
      (hεV _ (spConstructibleTorTowers_shift l E (q.abelian V) hN 1))
  have := preservesBinaryBiproducts_of_preservesBinaryProducts
    (shiftFunctor (spDerivedCoefficientTowers l E T (q.abelian T)) (1 : ℤ))
  refine iso e₂.symm
    (Functor.bijective_map_comp_of_distTriang G ε Δ hΔ
      (iso e₀ (hεU N₀ h₀)).1
      (iso e₁
        (Functor.bijective_map_comp_biprod G ε (hεU N₁ h₁) (hεV N₂ h₂)))
      (iso ((shiftFunctor _ (1 : ℤ)).mapIso e₀)
        (shiftU N₀ h₀))
      (iso
        ((shiftFunctor _ (1 : ℤ)).mapIso e₁ ≪≫ (shiftFunctor _ (1 : ℤ)).mapBiprod _ _)
        (Functor.bijective_map_comp_biprod G ε (shiftU N₁ h₁) (shiftV N₂ h₂))).2)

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
