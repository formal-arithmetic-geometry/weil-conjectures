/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforwardFst
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforwardSnd
public import WeilConjectures.CategoryTheory.Adjunction.KunnethAdjointPushforward
import WeilConjectures.Tactic.TransportExact

/-!
# The exceptional Künneth isomorphism, proper pushforward and the trace

Let `f : T ⟶ X` be a proper morphism of separated `Ω`-schemes of finite type, `q = f × f` and
`M ∈ D(T, Λ)`. The adjoint `Rp₁_!(Lp₁^* K ⊗ Lp₂^* ω_X) ⟶ K` of the exceptional Künneth isomorphism
of `K = Rf_* M`, precomposed with the trace `τ_f : Rf_* ω_T ⟶ ω_X` in the second factor, is the
Künneth map `Π_f`, the composition law of `q ≫ p₁ = p₁ ≫ f` and `Rf_!` of the adjoint of the
exceptional Künneth isomorphism of `M`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.map_trace_comp_kunnethAdjoint`).

## Implementation details

The product `q = f × f` factors as `(𝟙 × f) ≫ (f × 𝟙)` through `T ×_s X`, and the Künneth map
`Π_f` factors accordingly (`prodMapKunnethMap_eq`). The statement is assembled from the first
factor (`kunnethAdjoint_rightDerivedLowerStar`, for `f × 𝟙`), the second factor
(`map_trace_comp_kunnethAdjoint_snd`, for `𝟙 × f` and the trace), the naturality of the Künneth
map of `f × 𝟙`, and the pasting of the composition laws of `R_!` along the factorisation
(`rightDerivedLowerShriekSquareIso_paste`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))]

namespace CohomologicalCorrespondence

/-! ### The assembly -/

section Assembly

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {f : T ⟶ X} [IsProper f]

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] [IsProper f] in
/-- The product `f × f` is `(𝟙 × f) ≫ (f × 𝟙)`. -/
lemma prodMapSnd_mapOverBaseRight :
    prodMapSnd a f ≫ pullback.mapOverBaseRight f a a = prodMap a (f ≫ a) rfl := by
  ext <;> simp

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [IsProper f] in
/-- The Künneth map `Rf_* M ⊠ B ⟶ R(f × 𝟙)_*(M ⊠ B)` is natural in `B`. -/
lemma externalProductRightDerivedLowerStarMap_naturality_right
    (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {B B' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (τ' : B ⟶ B') :
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))).map
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map τ') ≫
      externalProductRightDerivedLowerStarMap (ModuleCat.{u + 1} Λ) a a f M B' =
    externalProductRightDerivedLowerStarMap (ModuleCat.{u + 1} Λ) a a f M B ≫
      (R((pullback.mapOverBaseRight f a a)_*[ModuleCat.{u + 1} Λ])).map
        (((-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]).obj
          ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M)).map
          ((L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).map τ')) := by
  have htbc : ∀ {B B' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (τ : B ⟶ B'),
      ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map τ)).app _ ≫
        tensorBaseChangeMap (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
          (pullback.fst (f ≫ a) a) (pullback.fst a a) f (isPullback_mapOverBaseRight_fst a a f).w
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj B') M =
      tensorBaseChangeMap (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
          (pullback.fst (f ≫ a) a) (pullback.fst a a) f (isPullback_mapOverBaseRight_fst a a f).w
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj B) M ≫
        (R((pullback.mapOverBaseRight f a a)_*[ModuleCat.{u + 1} Λ])).map
          (((-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]).map
            ((L((pullback.mapOverBaseRight f a a)^*[ModuleCat.{u + 1} Λ])).map
              ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map τ))).app _) := by
    intro B B' τ
    have := tensorBaseChangeMap_naturality (ModuleCat.{u + 1} Λ)
      (pullback.mapOverBaseRight f a a) (pullback.fst (f ≫ a) a) (pullback.fst a a) f
      (isPullback_mapOverBaseRight_fst a a f).w
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map τ) (𝟙 M)
    simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] using this
  exact Functor.braiding_comp_baseChange_naturality _ _
    (derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a a)).hom
    (derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) a)).hom _ _ _ _
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
      (pullback.snd a a) (pullback.snd (f ≫ a) a) (by simp)).inv _ _ _ htbc τ'

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [IsProper f] in
/-- The Künneth map `Π_f` of `f × f` factors through `T ×_s X` as the Künneth maps of `f × 𝟙` and
`𝟙 × f`. -/
lemma prodMapKunnethMap_eq
    (M N : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    prodMapKunnethMap (a := a) (f := f) rfl M N =
      externalProductRightDerivedLowerStarMap (ModuleCat.{u + 1} Λ) a a f M
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj N) ≫
        (R((pullback.mapOverBaseRight f a a)_*[ModuleCat.{u + 1} Λ])).map
          (externalProductRightDerivedLowerStarSndMap (ModuleCat.{u + 1} Λ) (f ≫ a) a f M N) ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
          (pullback.mapOverBaseRight f a a) (prodMap a (f ≫ a) rfl)
          prodMapSnd_mapOverBaseRight).hom.app _ := by
  exact externalProductKunnethMap_eq (ModuleCat.{u + 1} Λ) a a f f M N

/-- Pasting of the composition laws of two squares along a factorisation `q = v ≫ u`. -/
lemma rightDerivedLowerShriekSquareIso_paste {Q R P T X : Scheme.{u}} (v : Q ⟶ R) (u : R ⟶ P)
    (p : P ⟶ X) (s : R ⟶ T) (f : T ⟶ X) (hu : u ≫ p = s ≫ f) {q : Q ⟶ P} {r : Q ⟶ T}
    (hq : v ≫ u = q) (hr : v ≫ s = r) (hqr : q ≫ p = r ≫ f)
    [HasCompactification v] [HasCompactification u] [HasCompactification p]
    [HasCompactification s] [HasCompactification f] [HasCompactification q]
    [HasCompactification r] [HasCompactification (v ≫ u)] [HasCompactification (v ≫ s)]
    [HasCompactification (u ≫ p)] [HasCompactification (s ≫ f)] [HasCompactification (q ≫ p)]
    [HasCompactification (r ≫ f)]
    [QuasiCompact v] [QuasiCompact u] [QuasiCompact p] [QuasiCompact s] [QuasiCompact f]
    [QuasiCompact (v ≫ u)] [QuasiCompact (v ≫ s)] [QuasiCompact (u ≫ p)] [QuasiCompact (s ≫ f)]
    [QuasiCompact (q ≫ p)] [QuasiCompact (r ≫ f)]
    (Z : DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(p)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ v u).inv.app Z ≫
        (rightDerivedLowerShriekCongrIso Λ hq).hom.app Z) ≫
      (rightDerivedLowerShriekSquareIso Λ hqr).hom.app Z =
    (rightDerivedLowerShriekSquareIso Λ hu).hom.app ((R(v)_![ModuleCat.{u + 1} Λ]).obj Z) ≫
      (R(f)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ v s).inv.app Z ≫
        (rightDerivedLowerShriekCongrIso Λ hr).hom.app Z) := by
  subst hq hr
  have : HasCompactification (v ≫ s ≫ f) := .of_eq (Category.assoc v s f)
  have : QuasiCompact (v ≫ s ≫ f) := by rw [← Category.assoc]; infer_instance
  have e : v ≫ s ≫ f = (v ≫ s) ≫ f := (Category.assoc v s f).symm
  have i1 := rightDerivedLowerShriekCompIso_congr_assoc_app Λ v u (a'' := p) (a' := s ≫ f)
    (a := (v ≫ s) ≫ f) e hu hqr Z
  have i2 := rightDerivedLowerShriekCompIso_congr_assoc_app Λ v s (a'' := f) (a' := s ≫ f)
    (a := (v ≫ s) ≫ f) e rfl rfl Z
  simp only [rightDerivedLowerShriekSquareIso, rightDerivedLowerShriekCongrIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc]
  simp only [← Iso.app_inv, ← Iso.app_hom] at i1 i2 ⊢
  exact Iso.paste_squares (R(p)_![ModuleCat.{u + 1} Λ]) (R(f)_![ModuleCat.{u + 1} Λ])
    ((rightDerivedLowerShriekCongrIso Λ hqr).app Z)
    ((rightDerivedLowerShriekCompIso Λ (v ≫ u) p).app Z)
    ((rightDerivedLowerShriekCompIso Λ v u).app Z)
    ((rightDerivedLowerShriekCongrIso Λ e).app Z)
    ((rightDerivedLowerShriekCompIso Λ v (s ≫ f)).app Z)
    ((rightDerivedLowerShriekCongrIso Λ hu).app ((R(v)_![ModuleCat.{u + 1} Λ]).obj Z))
    ((rightDerivedLowerShriekCompIso Λ u p).app ((R(v)_![ModuleCat.{u + 1} Λ]).obj Z))
    ((rightDerivedLowerShriekCompIso Λ (v ≫ s) f).app Z)
    ((rightDerivedLowerShriekCompIso Λ v s).app Z)
    ((rightDerivedLowerShriekCompIso Λ s f).app ((R(v)_![ModuleCat.{u + 1} Λ]).obj Z))
    ((rightDerivedLowerShriekCongrIso Λ (rfl : (v ≫ s) ≫ f = _)).app Z)
    ((rightDerivedLowerShriekCongrIso Λ (rfl : s ≫ f = _)).app _) rfl rfl i1 i2

end Assembly

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  [HasCompactification (pullback.fst aT aT ≫ f)] [QuasiCompact (pullback.fst aT aT ≫ f)]
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- **The exceptional Künneth isomorphism and proper pushforward**: the trace `τ_f` in the second
factor followed by the adjoint of the exceptional Künneth isomorphism of `Rf_* M` is the Künneth
map `Π_f`, the composition law of `q ≫ p₁ = p₁ ≫ f` and `Rf_!` of the adjoint of the exceptional
Künneth isomorphism of `M`. -/
theorem map_trace_comp_kunnethAdjoint :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj
            ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf)) ≫
      kunnethAdjoint a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        (prodMapKunnethMap hf M (dualizingComplex Λ aT) ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
            (prodMap a aT hf)).inv.app _) ≫
      (rightDerivedLowerShriekSquareIso Λ (prodMap_fst hf)).hom.app _ ≫
      (R(f)_![ModuleCat.{u + 1} Λ]).map (kunnethAdjoint aT aT M) ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M := by
  subst hf
  have key := Functor.map_trace_assembly _ _ _ _ _ _ _ _ _ _ _
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ (pullback.mapOverBaseRight f a a))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ (prodMapSnd a f))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ (prodMap a (f ≫ a) rfl))
    (rightDerivedLowerShriekSquareIso Λ (pullback.mapOverBaseRight_fst f a a))
    (rightDerivedLowerShriekSquareIso Λ (prodMap_fst rfl))
    (rightDerivedLowerShriekCongrIso Λ prodMapSnd_mapOverBaseRight)
    (rightDerivedLowerShriekCompIso Λ (prodMapSnd a f) (pullback.mapOverBaseRight f a a))
    (rightDerivedLowerStarCompIsoOfComp _ (prodMapSnd a f) (pullback.mapOverBaseRight f a a)
      (prodMap a (f ≫ a) rfl) prodMapSnd_mapOverBaseRight)
    _ _ _ _ _ _ _ _ _ _ _ _
    (kunnethAdjoint_rightDerivedLowerStar M)
    (externalProductRightDerivedLowerStarMap_naturality_right M _)
    (map_trace_comp_kunnethAdjoint_snd M)
    (prodMapKunnethMap_eq M _)
    (rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar_of_eq Λ _ _ _ _ _)
    (rightDerivedLowerShriekSquareIso_paste _ _ _ _ _ _ _ _ _ _)
  transport_exact key

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
