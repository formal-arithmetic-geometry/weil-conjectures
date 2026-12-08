/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforwardTransportEvaluation
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforwardTransportTrace

/-!
# The test map of the kernel pushforward

For a proper morphism `f : T ⟶ X` over `s = Spec Ω`, `M ∈ Dctf(T, Λ)` and a morphism
`y : W ⟶ M ⊠ 𝔻_T M`, the test map of `Rq_* y` followed by the kernel pushforward `ρ_f` is the
transport along `f` of the test map of `y`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTest_map_comp_kernelPushforward`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))]

namespace CohomologicalCorrespondence

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  [HasCompactification (pullback.fst aT aT ≫ f)] [QuasiCompact (pullback.fst aT aT ≫ f)]
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- Moving a map through a composition law `Sq : H ⋙ P ≅ G ⋙ F`. -/
lemma _root_.CategoryTheory.Functor.map_comp_map_comp_squareIso_hom {CQ CP CX CT : Type*}
    [Category CQ] [Category CP] [Category CX] [Category CT] (P : CP ⥤ CX) (H : CQ ⥤ CP)
    (G : CQ ⥤ CT) (F : CT ⥤ CX) (Sq : H ⋙ P ≅ G ⋙ F) {A₀ A₁ A₂ : CP} {B₀ B₁ B₂ : CQ} {Y : CT}
    {Z : CX} (x₁ : A₀ ⟶ A₁) (x₂ : A₁ ⟶ A₂) (x₃ : A₂ ⟶ H.obj B₀) (y₁ : B₀ ⟶ B₁) (y₂ : B₁ ⟶ B₂)
    (t : G.obj B₂ ⟶ Y) (e : F.obj Y ⟶ Z) :
    P.map (x₁ ≫ x₂ ≫ x₃ ≫ H.map (y₁ ≫ y₂)) ≫ Sq.hom.app B₂ ≫ F.map t ≫ e =
      P.map x₁ ≫ P.map (x₂ ≫ x₃) ≫ Sq.hom.app B₀ ≫ F.map (G.map y₁ ≫ G.map y₂ ≫ t) ≫ e := by
  sorry

/-- **The test map of the kernel pushforward**: for `y : W ⟶ M ⊠ 𝔻_T M`, the test map of
`ρ_f ∘ Rq_* y` is the transport along `f` of the test map of `y`. -/
theorem kernelTest_map_comp_kernelPushforward
    {W : DerivedCategory (Sheaf (pullback aT aT).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (y : W ⟶ externalProduct (ModuleCat.{u + 1} Λ) aT aT M ((verdierDual Λ aT).obj (op M))) :
    kernelTest a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
        ((R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map y ≫ kernelPushforward hf M) =
      kernelTransport hf M (kernelTest aT M y) := by
  sorry

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
