/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ExternalDualityNaturality
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.SupportedClass
import WeilConjectures.Tactic.ExactModProofs
import WeilConjectures.Tactic.ExactByKernel

/-!
# Naturality of the supported classes, finite coefficients

For a cohomological correspondence `c` on `X` and `f : K₁ ⟶ K₂` in `Dctf(X, Λ)` intertwining
coefficient maps `u₁`, `u₂` on `K₁`, `K₂`, the supported classes satisfy
`(𝟙 ⊠ 𝔻 f) ∘ σ_{K₂}(u₂) = (f ⊠ 𝟙) ∘ σ_{K₁}(u₁)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.supportedClass_naturality`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- The abstract form of `curry'_comp_derivedHom_map_app`: curried morphisms `m_i = curry' u_i` of
maps intertwined by `(Lf, Rf)` are dinatural. The internal hom `H` and the curried morphisms are
variables, so that the lemma can be instantiated in the spelling of the derived categories of étale
sheaves. -/
private lemma curry'_comp_map_aux {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]
    [MonoidalClosed 𝒞] (H : 𝒞ᵒᵖ ⥤ 𝒞 ⥤ 𝒞) (hH : H = MonoidalClosed.internalHom)
    {A₁ A₂ B₁ B₂ : 𝒞} (u₁ : A₁ ⟶ B₁) (u₂ : A₂ ⟶ B₂)
    (m₁ : 𝟙_ 𝒞 ⟶ (H.obj (op A₁)).obj B₁) (m₂ : 𝟙_ 𝒞 ⟶ (H.obj (op A₂)).obj B₂)
    (hm₁ : HEq m₁ (MonoidalClosed.curry' u₁)) (hm₂ : HEq m₂ (MonoidalClosed.curry' u₂))
    (Lf : A₁ ⟶ A₂) (Rf : B₁ ⟶ B₂) (hf : Lf ≫ u₂ = u₁ ≫ Rf) :
    m₂ ≫ (H.map Lf.op).app B₂ = m₁ ≫ (H.obj (op A₁)).map Rf := by
  subst hH
  obtain rfl := eq_of_heq hm₁
  obtain rfl := eq_of_heq hm₂
  change MonoidalClosed.curry' u₂ ≫ (MonoidalClosed.pre Lf).app B₂ =
    MonoidalClosed.curry' u₁ ≫ (ihom A₁).map Rf
  rw [MonoidalClosed.curry'_ihom_map, MonoidalClosed.curry', MonoidalClosed.curry',
    MonoidalClosed.curry_pre_app, rightUnitor_naturality_assoc, hf]

omit [Finite Λ] in
/-- Curried morphisms `curry' v_i` of maps intertwined by `(Lf, Rf)` are dinatural. -/
private lemma curry'_comp_derivedHom_map_app {Y : Scheme.{u}}
    {A₁ A₂ B₁ B₂ : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (v₁ : A₁ ⟶ B₁) (v₂ : A₂ ⟶ B₂) (Lf : A₁ ⟶ A₂) (Rf : B₁ ⟶ B₂) (hf : Lf ≫ v₂ = v₁ ≫ Rf) :
    MonoidalClosed.curry' v₂ ≫ (RHom(Y)[ModuleCat.{u + 1} Λ].map Lf.op).app B₂ =
      MonoidalClosed.curry' v₁ ≫ (RHom(Y)[ModuleCat.{u + 1} Λ].obj (op A₁)).map Rf :=
  curry'_comp_map_aux RHom(Y)[ModuleCat.{u + 1} Λ] rfl v₁ v₂ _ _ HEq.rfl HEq.rfl Lf Rf hf

/-- Morphisms `m_i` into an internal hom `H`, dinatural for `(Lf, Rf)`, stay dinatural after
reading through `α_i` and `ρ_i`. -/
private lemma comp_map_app_comp_map_eq {𝒞 : Type*} [Category 𝒞] (H : 𝒞ᵒᵖ ⥤ 𝒞 ⥤ 𝒞)
    {P A₁ A₂ B₁ B₂ A₁' A₂' B₁' B₂' : 𝒞} {m₁ : P ⟶ (H.obj (op A₁)).obj B₁}
    {m₂ : P ⟶ (H.obj (op A₂)).obj B₂} {Lf : A₁ ⟶ A₂} {Rf : B₁ ⟶ B₂}
    (hm : m₂ ≫ (H.map Lf.op).app B₂ = m₁ ≫ (H.obj (op A₁)).map Rf) {α₁ : A₁' ⟶ A₁}
    {α₂ : A₂' ⟶ A₂} {ρ₁ : B₁ ⟶ B₁'} {ρ₂ : B₂ ⟶ B₂'} {Lf' : A₁' ⟶ A₂'} {Rf' : B₁' ⟶ B₂'}
    (hα : Lf' ≫ α₂ = α₁ ≫ Lf) (hρ : Rf ≫ ρ₂ = ρ₁ ≫ Rf') :
    m₂ ≫ (H.map α₂.op).app B₂ ≫ (H.obj (op A₂')).map ρ₂ ≫ (H.map Lf'.op).app B₂' =
      m₁ ≫ (H.map α₁.op).app B₁ ≫ (H.obj (op A₁')).map ρ₁ ≫ (H.obj (op A₁')).map Rf' := by
  have hcomp : (H.map α₂.op).app B₂ ≫ (H.map Lf'.op).app B₂ =
      (H.map Lf.op).app B₂ ≫ (H.map α₁.op).app B₂ := by
    rw [← NatTrans.comp_app, ← H.map_comp, ← op_comp, hα, op_comp, H.map_comp, NatTrans.comp_app]
  rw [(H.map Lf'.op).naturality ρ₂, reassoc_of% hcomp, reassoc_of% hm,
    reassoc_of% ((H.map α₁.op).naturality Rf), ← Functor.map_comp, hρ, Functor.map_comp]

/-- Composites `m_i ≫ a_i ≫ r_i ≫ d_i ≫ R_i` agree if `d_i ≫ R_i = X_i ≫ d` and the composites
`m_i ≫ a_i ≫ r_i ≫ X_i` agree. -/
private lemma comp_comp_comp_comp_eq_of_comp_eq {𝒞 : Type*} [Category 𝒞]
    {P A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ E F : 𝒞} {m₁ : P ⟶ A₁} {m₂ : P ⟶ A₂} {a₁ : A₁ ⟶ B₁}
    {a₂ : A₂ ⟶ B₂} {r₁ : B₁ ⟶ C₁} {r₂ : B₂ ⟶ C₂} {d₁ : C₁ ⟶ D₁} {d₂ : C₂ ⟶ D₂} {d : E ⟶ F}
    {R₁ : D₁ ⟶ F} {R₂ : D₂ ⟶ F} {X₁ : C₁ ⟶ E} {X₂ : C₂ ⟶ E} (hd₁ : d₁ ≫ R₁ = X₁ ≫ d)
    (hd₂ : d₂ ≫ R₂ = X₂ ≫ d) (h : m₂ ≫ a₂ ≫ r₂ ≫ X₂ = m₁ ≫ a₁ ≫ r₁ ≫ X₁) :
    (m₂ ≫ a₂ ≫ r₂ ≫ d₂) ≫ R₂ = (m₁ ≫ a₁ ≫ r₁ ≫ d₁) ≫ R₁ := by
  simp only [Category.assoc, hd₁, hd₂]
  rw [reassoc_of% h]

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a]
  [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The support of `c.withCoeff K' u'` is the support of `c`. -/
private lemma withCoeff_support
    (K' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (u' : (D((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K' ⟶ (R(c.c₁)^![Λ]).obj K') :
    (c.withCoeff K' u').support = c.support :=
  rfl

/-- `supportedClass_naturality` after transposition, for coefficient maps `v₁`, `v₂` with the
scheme and the legs of `c`, with the external duality isomorphism unfolded. -/
private lemma curry'_comp_verdierDualityIso_naturality
    {K₁ K₂ : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (h₁ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₁)
    (h₂ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂) (f : K₁ ⟶ K₂)
    (v₁ : (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K₁ ⟶ (R(c.c₁)^![Λ]).obj K₁)
    (v₂ : (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K₂ ⟶ (R(c.c₁)^![Λ]).obj K₂)
    (hf : (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).map f ≫ v₂ = v₁ ≫ (R(c.c₁)^![Λ]).map f) :
    (MonoidalClosed.curry' v₂ ≫
      (((RHom(c.C)[ModuleCat.{u + 1} Λ]).mapIso
          (eqToIso (by rw [pullback.lift_snd]) :
            (L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂ ≅
              (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K₂).op).app _ ≪≫
        ((RHom(c.C)[ModuleCat.{u + 1} Λ]).obj _).mapIso
          ((rightDerivedUpperShriekIsoOfEq (pullback.lift_fst c.c₁ c.c₂ c.w).symm).app K₂) ≪≫
        derivedHomRightDerivedUpperShriekExternalProductIso Λ a c.support h₂).hom) ≫
        (R(c.support)^![Λ]).map
          (externalProductMap (ModuleCat.{u + 1} Λ) a a (𝟙 K₂) ((verdierDual Λ a).map f.op)) =
      (MonoidalClosed.curry' v₁ ≫
        (((RHom(c.C)[ModuleCat.{u + 1} Λ]).mapIso
            (eqToIso (by rw [pullback.lift_snd]) :
              (L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₁ ≅
                (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K₁).op).app _ ≪≫
          ((RHom(c.C)[ModuleCat.{u + 1} Λ]).obj _).mapIso
            ((rightDerivedUpperShriekIsoOfEq (pullback.lift_fst c.c₁ c.c₂ c.w).symm).app K₁) ≪≫
          derivedHomRightDerivedUpperShriekExternalProductIso Λ a c.support h₁).hom) ≫
        (R(c.support)^![Λ]).map
          (externalProductMap (ModuleCat.{u + 1} Λ) a a f (𝟙 ((verdierDual Λ a).obj (op K₁)))) := by
  have hα : (L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map f ≫
      eqToHom (by rw [pullback.lift_snd]) =
      eqToHom (by rw [pullback.lift_snd]) ≫ (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).map f := by
    rw [Functor.congr_hom (congrArg (fun g ↦ L((g)^*[ModuleCat.{u + 1} Λ]))
      (pullback.lift_snd c.c₁ c.c₂ c.w)) f]
    simp
  have hρ := (rightDerivedUpperShriekIsoOfEq (Λ := Λ)
    (pullback.lift_fst c.c₁ c.c₂ c.w).symm).hom.naturality f
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    derivedHomRightDerivedUpperShriekExternalProductIso_eq]
  refine comp_comp_comp_comp_eq_of_comp_eq
    (d := (derivedHomRightDerivedUpperShriekExternalProductIso₂ Λ a c.support h₂ h₁).hom)
    (X₁ := (RHom(c.C)[ModuleCat.{u + 1} Λ].obj
      (op ((L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₁))).map
        ((R(c.support ≫ pullback.fst a a)^![Λ]).map f))
    (X₂ := (RHom(c.C)[ModuleCat.{u + 1} Λ].map
      ((L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map f).op).app
        ((R(c.support ≫ pullback.fst a a)^![Λ]).obj K₂)) ?_ ?_
    (comp_map_app_comp_map_eq _ (curry'_comp_derivedHom_map_app _ _ _ _ hf) hα hρ)
  -- the goals differ from the statements of the naturality lemmas only by proofs
  · cast_proofs (derivedHomRightDerivedUpperShriekExternalProductIso₂_hom_naturality_left Λ a
      c.support h₁ h₂ h₁ f).symm
  · cast_proofs (derivedHomRightDerivedUpperShriekExternalProductIso₂_hom_naturality_right Λ a
      c.support h₂ h₂ h₁ f).symm

/-- **Naturality of the supported classes**: for `f : K₁ ⟶ K₂` intertwining coefficient maps
`u₁`, `u₂` on `K₁`, `K₂` (`Lc₂^* f ≫ u₂ = u₁ ≫ Rc₁^! f`), the supported classes satisfy
`(𝟙 ⊠ 𝔻 f) ∘ σ_{K₂}(u₂) = (f ⊠ 𝟙) ∘ σ_{K₁}(u₁)` as morphisms `Rs_! Λ_C ⟶ K₂ ⊠ 𝔻 K₁`. -/
theorem supportedClass_naturality
    {K₁ K₂ : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (h₁ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₁)
    (h₂ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂) (f : K₁ ⟶ K₂)
    (u₁ : (D((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K₁ ⟶ (R(c.c₁)^![Λ]).obj K₁)
    (u₂ : (D((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K₂ ⟶ (R(c.c₁)^![Λ]).obj K₂)
    (hf : (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).map f ≫ (c.withCoeff K₂ u₂).coeff =
      (c.withCoeff K₁ u₁).coeff ≫ (R(c.c₁)^![Λ]).map f) :
    (c.withCoeff K₂ u₂).supportedClass h₂ ≫
        externalProductMap (ModuleCat.{u + 1} Λ) a a (𝟙 K₂) ((verdierDual Λ a).map f.op) =
      (c.withCoeff K₁ u₁).supportedClass h₁ ≫
        externalProductMap (ModuleCat.{u + 1} Λ) a a f (𝟙 ((verdierDual Λ a).obj (op K₁))) := by
  rw [supportedClass, supportedClass, ← Adjunction.homEquiv_naturality_right_symm,
    ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  rw [verdierDualityIso, verdierDualityIso, mate, mate]
  dsimp only [withCoeff, coeff, support] at hf ⊢
  exact_by_kernel c.curry'_comp_verdierDualityIso_naturality h₁ h₂ f
    ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) c.c₂).hom.app K₁ ≫ u₁)
    ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) c.c₂).hom.app K₂ ≫ u₂) hf

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
