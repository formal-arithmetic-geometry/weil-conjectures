/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.Proper
public import WeilConjectures.SixFunctors.ProEtale.BaseChange.AdicBaseChangeTower
public import WeilConjectures.SixFunctors.ProEtale.BaseChange.TorsionSmoothBaseChange

/-!
# Adic proper base change on the pro-étale site

Fix a Cartesian square of schemes

```
Y --e--> T
|        |
h        g
v        v
X --p--> S
```

with `g` proper. Let `R` be a coefficient ring with an ideal `I` containing a nonzero integer `N`:
the intended case is `R = 𝒪_E`, `I = 𝔪_E` and `N = ℓ` for a finite extension `E` of `ℚ_ℓ`. For an
object `K` of `D(T_proét, R)` write `K_n = K ⊗ᴸ R/Iⁿ` for its reductions.

The completed exchange map `Lp^*_comp Rg_* K ⟶ Rh_* Le^*_comp K` is the derived limit of the
levelwise exchange maps `Ex_{K_n} : p^* Rg_* K_n ⟶ Rh_* e^* K_n`
(`AlgebraicGeometry.ProEtale.adicBaseChangeTowerMap`, see
`WeilConjectures.SixFunctors.ProEtale.BaseChange.AdicBaseChangeTower`). Each `K_n` is killed by
`Nⁿ`, so when the `K_n` are bounded below of étale origin, finite-level proper base change makes
every levelwise exchange map an isomorphism, and derived limits of isomorphisms of towers are
isomorphisms. This is the proper counterpart of
`WeilConjectures.SixFunctors.ProEtale.BaseChange.AdicSmoothBaseChange`.

## Main statements

- `AlgebraicGeometry.ProEtale.isIso_derivedBaseChangeMap_app_of_isProper_of_nsmul_eq_zero`: the
  pro-étale exchange map of a proper morphism is an isomorphism at every complex bounded below of
  étale origin killed by a nonzero integer.
- `AlgebraicGeometry.ProEtale.isIso_adicBaseChangeTowerMap_of_isProper`: the levelwise exchange
  maps are isomorphisms.
- `AlgebraicGeometry.ProEtale.isIso_of_adic_proper_base_change` and
  `AlgebraicGeometry.ProEtale.exists_iso_of_adic_proper_base_change`: adic proper base change.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

/-- A sheaf of `Λ`-modules on the small étale site killed by a positive integer is torsion. -/
lemma Scheme.IsTorsionModuleSheaf.of_nsmul_id_eq_zero {Λ : Type (u + 1)} [CommRing Λ]
    {T : Scheme.{u}} (F : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)) {N : ℕ}
    (hN₀ : N ≠ 0) (hN : N • 𝟙 F = 0) : IsTorsionModuleSheaf F where
  isTorsion_sheafFiber Ω _ _ s x := by
    have : ((pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ)).Additive :=
      (pointSmallEtale s).sheafFiber_additive
    have h : N • 𝟙 ((pointSmallEtale s).sheafFiber.obj F) = 0 := by
      rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hN, Functor.map_zero]
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero hN₀, ?_⟩
    simpa using congrArg (fun φ ↦ φ.hom x) h

namespace ProEtale

variable {S T Y X : Scheme.{u}} {p : X ⟶ S} {g : T ⟶ S} {e : Y ⟶ T} {h : Y ⟶ X}

section Torsion

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The pro-étale exchange map `p^* Rg_* K ⟶ Rh_* e^* K` of a Cartesian square with `g` proper
is an isomorphism at every complex `K` of pro-étale sheaves of `Λ`-modules which is bounded below
of étale origin and killed by a nonzero integer `N`. -/
theorem isIso_derivedBaseChangeMap_app_of_isProper_of_nsmul_eq_zero [IsProper g]
    (sq : IsPullback e h g p) {N : ℕ} (hN₀ : N ≠ 0)
    (K : _root_.DerivedCategory (Sheaf (Scheme.ProEt.topology T) (ModuleCat.{u + 1} Λ)))
    (hK : ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) T K)
    (hNK : N • 𝟙 K = 0) :
    IsIso ((ProEtale.derivedBaseChangeMap (ModuleCat.{u + 1} Λ) sq.toCommSq).app K) := by
  obtain ⟨K', hK', ⟨eK⟩⟩ := hK
  let L : _root_.DerivedCategory.Plus (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
    ⟨K', hK'⟩
  have hK'N : N • 𝟙 K' = 0 := by
    apply (bijective_comparisonUpperStar_mapDerivedCategory_map K' K' hK').1
    dsimp only
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
    rw [← cancel_mono eK.hom, Preadditive.nsmul_comp, Category.id_comp, zero_comp,
      ← Category.comp_id eK.hom, ← Preadditive.comp_nsmul, hNK, Limits.comp_zero]
  have hL : Etale.DerivedCategory.Plus.moduleTorsionHomology Λ T L := fun j ↦
    IsTorsionModuleSheaf.of_nsmul_id_eq_zero _ hN₀ (by
      change N • 𝟙 ((_root_.DerivedCategory.homologyFunctor _ j).obj K') = 0
      rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hK'N, Functor.map_zero])
  have := Etale.isIso_baseChange_of_isProper_of_torsionHomology Λ sq L hL
  refine isIso_derivedBaseChangeMap_app_of_isIso_baseChange_app Λ sq L ?_ K eK
  rwa [Etale.baseChange_eq_derivedBaseChangeMapPlus]

end Torsion

section Integral

variable {R : Type (u + 1)} [CommRing R] {I : Ideal R}

set_option hygiene false in
/-- The derived category `D(T_proét, R)` of pro-étale sheaves of `R`-modules. -/
local notation "𝐃(" T ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.ProEt.topology T) (ModuleCat.{u + 1} R))

/-- The levelwise exchange maps of a Cartesian square with `g` proper are isomorphisms at an
object `K` whose reductions are bounded below of étale origin, when `I` contains a nonzero
integer `N`: each reduction `K_n` is killed by `Nⁿ`, and finite-level proper base change
applies. -/
theorem isIso_adicBaseChangeTowerMap_of_isProper [IsProper g] (sq : IsPullback e h g p) {N : ℕ}
    (hN₀ : N ≠ 0) (hNI : (N : R) ∈ I) (K : 𝐃(T))
    (hK : ∀ n : ℕ, ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} R) T
      ((_root_.DerivedCategory.derivedCompletionDiagram (Scheme.ProEt.topology T) I K).obj
        (op n))) :
    IsIso (adicBaseChangeTowerMap I sq.toCommSq K) :=
  isIso_adicBaseChangeTowerMap_of_forall sq.toCommSq K fun n ↦
    isIso_derivedBaseChangeMap_app_of_isProper_of_nsmul_eq_zero R sq (pow_ne_zero n hN₀) _
      (hK n) (nsmul_id_derivedCompletionDiagram_obj hNI K n)

/-- **Adic proper base change.**

For a Cartesian square with `g` proper, an ideal `I` containing a nonzero integer `N`, and an
object `K` of `D(T_proét, R)` whose reductions `K_n = K ⊗ᴸ R/Iⁿ` are bounded below of étale
origin, every completed exchange map `R lim_n p^* Rg_* K_n ⟶ R lim_n Rh_* e^* K_n`, that is every
morphism `u` completing the morphism of Milnor triangles induced by the levelwise exchange maps,
is an isomorphism. -/
theorem isIso_of_adic_proper_base_change [IsProper g] (sq : IsPullback e h g p) {N : ℕ}
    (hN₀ : N ≠ 0) (hNI : (N : R) ∈ I) (K : 𝐃(T))
    (hK : ∀ n : ℕ, ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} R) T
      ((_root_.DerivedCategory.derivedCompletionDiagram (Scheme.ProEt.topology T) I K).obj
        (op n)))
    {PF : Fan fun n : ℕ ↦
      (_root_.DerivedCategory.derivedCompletionDiagram (Scheme.ProEt.topology T) I K ⋙
        R((g)_*[ModuleCat.{u + 1} R]) ⋙ L((p)^*[ModuleCat.{u + 1} R])).obj (op n)}
    (hPF : IsLimit PF)
    {PG : Fan fun n : ℕ ↦
      (_root_.DerivedCategory.derivedCompletionDiagram (Scheme.ProEt.topology T) I K ⋙
        L((e)^*[ModuleCat.{u + 1} R]) ⋙ R((h)_*[ModuleCat.{u + 1} R])).obj (op n)}
    (hPG : IsLimit PG) {A B : 𝐃(X)} {cA : A ⟶ PF.pt} {δA : PF.pt ⟶ A⟦(1 : ℤ)⟧}
    {cB : B ⟶ PG.pt} {δB : PG.pt ⟶ B⟦(1 : ℤ)⟧}
    (hA : Triangle.mk cA (𝟙 _ - towerShift hPF) δA ∈ distTriang _)
    (hB : Triangle.mk cB (𝟙 _ - towerShift hPG) δB ∈ distTriang _) (u : A ⟶ B)
    (hu₁ : cA ≫ productTowerMap (PF := PF) hPG (adicBaseChangeTowerMap I sq.toCommSq K) =
      u ≫ cB)
    (hu₃ : δA ≫ u⟦(1 : ℤ)⟧' =
      productTowerMap (PF := PF) hPG (adicBaseChangeTowerMap I sq.toCommSq K) ≫ δB) :
    IsIso u :=
  have := isIso_adicBaseChangeTowerMap_of_isProper sq hN₀ hNI K hK
  isIso_of_isIso_adicBaseChangeTowerMap sq.toCommSq K hPF hPG hA hB u hu₁ hu₃

/-- **Adic proper base change**, as an isomorphism.

For a Cartesian square with `g` proper, an ideal `I` containing a nonzero integer `N`, and an
object `K` of `D(T_proét, R)` whose reductions `K_n = K ⊗ᴸ R/Iⁿ` are bounded below of étale
origin: for homotopy limit cones `c₁` of `n ↦ p^* Rg_* K_n` (computing `Lp^*_comp Rg_* K`) and
`c₂` of `n ↦ e^* K_n` (computing `Le^*_comp K`), the derived limit of the levelwise exchange maps
is an isomorphism `Lp^*_comp Rg_* K ≅ Rh_* Le^*_comp K`. -/
theorem exists_iso_of_adic_proper_base_change [IsProper g] (sq : IsPullback e h g p) {N : ℕ}
    (hN₀ : N ≠ 0) (hNI : (N : R) ∈ I) (K : 𝐃(T))
    (hK : ∀ n : ℕ, ProEtale.DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} R) T
      ((_root_.DerivedCategory.derivedCompletionDiagram (Scheme.ProEt.topology T) I K).obj
        (op n)))
    {c₁ : Cone (_root_.DerivedCategory.derivedCompletionDiagram (Scheme.ProEt.topology T) I K ⋙
      R((g)_*[ModuleCat.{u + 1} R]) ⋙ L((p)^*[ModuleCat.{u + 1} R]))}
    (hc₁ : IsHomotopyLimit c₁)
    {c₂ : Cone (_root_.DerivedCategory.derivedCompletionDiagram (Scheme.ProEt.topology T) I K ⋙
      L((e)^*[ModuleCat.{u + 1} R]))} (hc₂ : IsHomotopyLimit c₂) :
    ∃ φ : c₁.pt ≅ R((h)_*[ModuleCat.{u + 1} R]).obj c₂.pt, ∀ n : ℕ,
      φ.hom ≫ R((h)_*[ModuleCat.{u + 1} R]).map (c₂.π.app (op n)) =
        c₁.π.app (op n) ≫ (adicBaseChangeTowerMap I sq.toCommSq K).app (op n) :=
  have := isIso_adicBaseChangeTowerMap_of_isProper sq hN₀ hNI K hK
  exists_iso_of_isIso_adicBaseChangeTowerMap sq.toCommSq K hc₁ hc₂

end Integral

end ProEtale

end AlgebraicGeometry
