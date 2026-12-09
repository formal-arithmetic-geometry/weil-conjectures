/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforwardEvaluation
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.GraphKernelTest
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelTestShriek
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelTransportTest
import WeilConjectures.Tactic.TransportExact

/-!
# The kernel step of the proper pushforward of trace classes, for graph correspondences

Let `f : T ⟶ X` be proper over `s = Spec Ω`, `h' ≫ f = f ≫ h` and `ψ' : Lh'^* M ⟶ M` for
`M ∈ Dctf(T, Λ)`. The kernel class of the graph correspondence `(𝟙, h)` with the pushforward
coefficient `f_* ψ'` on `Rf_* M` is the transport along `f` of the kernel class of `(𝟙, h')` with
coefficient `ψ'`, followed by the kernel exchange
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelClass_graphPushforwardCoeff`).

It is deduced (`CohomologicalCorrespondence.kernelClass_eq_of_kernelShriek`) from two steps:

* *maps into `P`*: the kernel class in shriek form `θ : Rs_! Λ ⟶ K ⊠ 𝔻 K` of `f_* ψ'` is the
  transport along `f` of the one of `ψ'`, followed by the kernel pushforward `ρ_f`
  (`CohomologicalCorrespondence.kernelShriek_graphPushforwardCoeff`);
* *evaluation*: `ρ_f` exchanges the evaluation kernels
  (`CohomologicalCorrespondence.kernelPushforward_comp_evaluationKernel`).

## Implementation details

The kernel class is the `Rs_! ⊣ Rs^!` transpose of its shriek form followed by the evaluation
kernel, and the kernel exchange is the mate of the composition law of the square of the
supports followed by the trace of `f`, so the deduction is an identity between transposes along
two adjunctions related by a mate (`CategoryTheory.Adjunction.eq_comp_map_comp_of_homEquiv`).

The step "maps into `P`" is not yet proved. The intended proof reads both sides through the
Künneth–Verdier pairing `Lp₂^* K ⊗ (K ⊠ 𝔻_X K) ⟶ Rp₁^! K` and the adjunction `Rp₁_! ⊣ Rp₁^!`, which
determines maps into `K ⊠ 𝔻_X K`. The left side becomes `Rp₁_!(Rs_! Λ ⊗ Lp₂^* K) ≅ Lh^* K ⟶ K`,
the coefficient `f_* ψ'`. The right side becomes the transport of the coefficient `ψ'` along `f`,
by the projection formulas for `s` and `f × f`, the base change of `Lp₂^*` along `f × f`, and the
compatibility of the Künneth–Verdier isomorphism with `ρ_f`: the latter is the Künneth map
followed by the Verdier-dual pushforward, which is defined by the trace of `f`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

/-- The transpose of a map through the composition law `α` of a square, along `L₂ ⊣ R₂`, is the
transpose along `L₁ ⊣ R₁` transported along the mate of `α`. -/
private lemma CategoryTheory.Adjunction.homEquiv_map_comp_app_comp_map {𝒜 ℬ 𝒞 𝒟 : Type*}
    [Category 𝒜] [Category ℬ] [Category 𝒞] [Category 𝒟] {L₁ : 𝒜 ⥤ ℬ} {R₁ : ℬ ⥤ 𝒜}
    (adj₁ : L₁ ⊣ R₁) {L₂ : 𝒞 ⥤ 𝒟} {R₂ : 𝒟 ⥤ 𝒞} (adj₂ : L₂ ⊣ R₂) {G : 𝒜 ⥤ 𝒞} {H : ℬ ⥤ 𝒟}
    (α : G ⋙ L₂ ⟶ L₁ ⋙ H) {A : 𝒞} {B : 𝒜} {Y : ℬ} (x : A ⟶ G.obj B) (y : L₁.obj B ⟶ Y) :
    adj₂.homEquiv _ _ (L₂.map x ≫ α.app B ≫ H.map y) =
      x ≫ G.map (adj₁.homEquiv _ _ y) ≫ (mateEquiv adj₁ adj₂ α).app Y := by
  apply (adj₂.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, mateEquiv_counit]
  have hn := α.naturality (adj₁.homEquiv _ _ y)
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, ← H.map_comp]
  simp [Adjunction.homEquiv_unit]

/-- The kernel step, abstractly: if `k = L₂ x ≫ α ≫ H k' ≫ ρ` and `ρ ≫ e = H e' ≫ D`, then the
transpose of `k ≫ e` is `x` followed by `G` of the transpose of `k' ≫ e'` and the mate of `α`
followed by `R₂ D`. -/
private lemma CategoryTheory.Adjunction.eq_comp_map_comp_of_homEquiv {𝒜 ℬ 𝒞 𝒟 : Type*}
    [Category 𝒜] [Category ℬ] [Category 𝒞] [Category 𝒟] {L₁ : 𝒜 ⥤ ℬ} {R₁ : ℬ ⥤ 𝒜}
    (adj₁ : L₁ ⊣ R₁) {L₂ : 𝒞 ⥤ 𝒟} {R₂ : 𝒟 ⥤ 𝒞} (adj₂ : L₂ ⊣ R₂) {G : 𝒜 ⥤ 𝒞} {H : ℬ ⥤ 𝒟}
    (α : G ⋙ L₂ ⟶ L₁ ⋙ H) {A : 𝒞} {B B' : 𝒜} {Y Z : ℬ} {P Q : 𝒟} (x₁ : A ⟶ G.obj B')
    (x₂ : B' ⟶ B) (k : L₂.obj A ⟶ P) (k' : L₁.obj B ⟶ Y) (ρ : H.obj Y ⟶ P) (e : P ⟶ Q)
    (e' : Y ⟶ Z) (D : H.obj Z ⟶ Q) (κ : A ⟶ R₂.obj Q) (κ' : B ⟶ R₁.obj Z)
    (E : G.obj (R₁.obj Z) ⟶ R₂.obj Q) (hκ : κ = adj₂.homEquiv _ _ (k ≫ e))
    (hκ' : κ' = adj₁.homEquiv _ _ (k' ≫ e')) (hE : E = (mateEquiv adj₁ adj₂ α).app Z ≫ R₂.map D)
    (hk : k = L₂.map (x₁ ≫ G.map x₂) ≫ α.app B ≫ H.map k' ≫ ρ) (he : ρ ≫ e = H.map e' ≫ D) :
    κ = x₁ ≫ G.map (x₂ ≫ κ') ≫ E := by
  subst hκ hκ' hE hk
  simp only [Category.assoc, he, ← Functor.map_comp_assoc]
  rw [← Category.assoc (L₂.map _), ← Category.assoc (L₂.map _ ≫ _),
    Adjunction.homEquiv_naturality_right, Category.assoc,
    Adjunction.homEquiv_map_comp_app_comp_map adj₁ adj₂]
  simp only [Functor.map_comp, Category.assoc]

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

section General

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  [HasInvertibleExponent Λ (Spec (.of Ω))]
  {M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  {c : CohomologicalCorrespondence Λ a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)}
  {c' : CohomologicalCorrespondence Λ aT M}
  (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) T M)
  (hfM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
  (g : c'.C ⟶ c.C) [IsProper g]
  (wc : g ≫ c.support = c'.support ≫ prodMap a aT hf)
  [HasCompactification (g ≫ c.support)] [QuasiCompact (g ≫ c.support)]
  [HasCompactification (c'.support ≫ prodMap a aT hf)]
  [QuasiCompact (c'.support ≫ prodMap a aT hf)]

/-- The kernel step from the step "maps into `P`": if the kernel class in shriek form of `c` is
the transport along `g` of the one of `c'` followed by the kernel pushforward, then the kernel
class of `c` is the transport along `g` of the kernel class of `c'` followed by the kernel
exchange. -/
theorem kernelClass_eq_of_kernelShriek {Y : DerivedCategory (Sheaf c'.C.smallEtaleTopology
      (ModuleCat.{u + 1} Λ))}
    (x₁ : 𝟙_ _ ⟶ (R((g)_*[ModuleCat.{u + 1} Λ])).obj Y) (x₂ : Y ⟶ 𝟙_ _)
    (hS : c.kernelShriek hfM =
      (R(c.support)_![ModuleCat.{u + 1} Λ]).map
          (x₁ ≫ (R((g)_*[ModuleCat.{u + 1} Λ])).map x₂) ≫
        (rightDerivedLowerStarLowerShriekSquare Λ wc).app (𝟙_ _) ≫
        (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map (c'.kernelShriek hM) ≫
        kernelPushforward hf M) :
    c.kernelClass hfM =
      x₁ ≫ (R((g)_*[ModuleCat.{u + 1} Λ])).map (x₂ ≫ c'.kernelClass hM) ≫
        c.kernelExchange c' g hf wc := by
  refine CategoryTheory.Adjunction.eq_comp_map_comp_of_homEquiv
    (rightDerivedUpperShriekAdjunction Λ c'.support) (rightDerivedUpperShriekAdjunction Λ c.support)
    (rightDerivedLowerStarLowerShriekSquare Λ wc) x₁ x₂ _ _ _ _ _ _ _ _
    (c.kernelExchange c' g hf wc) (kernelClass_eq_homEquiv c hfM)
    (kernelClass_eq_homEquiv c' hM) ?_ hS (kernelPushforward_comp_evaluationKernel hf M)
  unfold kernelExchange rightDerivedLowerStarUpperShriekExchange
  transport_rfl

end General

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

/-- **Maps into `P`, for graph correspondences**: the kernel class in shriek form
`Rs_! Λ_X ⟶ K' ⊠ 𝔻_X K'` of the pushforward coefficient `f_* ψ'` on `K' = Rf_* M`, along the
support `s = (𝟙, h)`, is the transport along `f` of the kernel class in shriek form of `ψ'`,
followed by the kernel pushforward `ρ_f`:
```
Rs_! Λ_X ⟶ Rs_! Rf_* Λ_T ≅ Rq_* Rs'_! Λ_T --Rq_* θ_ψ'--> Rq_* (M ⊠ 𝔻_T M) --ρ_f--> K' ⊠ 𝔻_X K',
```
with `q = f × f` and the composition law of the square `f ≫ s = s' ≫ q`. -/
theorem kernelShriek_graphPushforwardCoeff :
    (𝔠).kernelShriek hfM =
      (R((𝔠).support)_![ModuleCat.{u + 1} Λ]).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (Z := 𝒯) (Y := 𝒳)
              f).unit.app (𝟙_ _) ≫
            (R(lowerStar (ModuleCat.{u + 1} Λ) (Z := 𝒯) (Y := 𝒳) f)).map
              (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (Z := 𝒯) (Y := 𝒳) f).hom) ≫
        (rightDerivedLowerStarLowerShriekSquare Λ (s := (𝔠).support) (s' := (𝔠').support)
          (g := (f : 𝒯 ⟶ 𝒳)) (q := prodMap a aT hf)
          (support_graph_comp_prodMap hf hh hh' w _ _)).app (𝟙_ _) ≫
        (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map ((𝔠').kernelShriek hM) ≫
        kernelPushforward hf M := by
  have : HasCompactification (pullback.fst aT aT ≫ f) :=
    HasCompactification.of_comp_eq _ (pullback.fst aT aT ≫ f ≫ a) a (Category.assoc _ _ _)
  have : QuasiCompact (pullback.fst aT aT ≫ f) :=
    HasCompactification.quasiCompact_of_locallyOfFiniteType _ a
  refine kernelTest_injective hfM ?_
  have h₁ := kernelTest_kernelShriek (𝔠) hfM
  have h₂ := kernelTestIso_graphPushforwardCoeff hf hh hh' w ψ'
  have h₃ := kernelTest_kernelShriek (𝔠') hM
  have h₄ := kernelTest_map_comp_kernelPushforward hf M ((𝔠').kernelShriek hM)
  refine h₁.trans (h₂.trans ?_)
  refine (congrArg (fun t ↦ _ ≫ kernelTransport hf M t) h₃.symm).trans ?_
  refine (congrArg (fun t ↦ _ ≫ t) h₄.symm).trans ?_
  refine (kernelTest_comp _ _).symm.trans ?_
  simp only [Category.assoc]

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
        (𝔠).kernelExchange 𝔠' f hf (support_graph_comp_prodMap hf hh hh' w _ _) :=
  @kernelClass_eq_of_kernelShriek Λ _ _ Ω _ X T a aT _ _ _ _ _ _ f _ hf _ M 𝔠 𝔠' hM hfM f _
    (support_graph_comp_prodMap hf hh hh' w _ _) _ _ _ _ _
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (Z := 𝒯) (Y := 𝒳) f).unit.app
      (𝟙_ _))
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (Z := 𝒯) (Y := 𝒳) f).hom
    (kernelShriek_graphPushforwardCoeff hf hh hh' w ψ' hM hfM)

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
