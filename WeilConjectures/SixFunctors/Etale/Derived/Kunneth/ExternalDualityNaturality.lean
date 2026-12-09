/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ExternalDuality
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierNaturality
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekDerivedHomNaturality
import WeilConjectures.Tactic.ExactModProofs

/-!
# Naturality of external duality for correspondences

Let `X` be a separated `k`-scheme of finite type, `Λ` a finite ring of exponent invertible in `k`
and `c : C ⟶ X ×_k X` a correspondence with legs `c₁ = c ≫ p₁`, `c₂ = c ≫ p₂`. For
`K₁, K₂ ∈ Dctf(X, Λ)` the external duality isomorphism
`RHom(Lc₂^* K₂, Rc₁^! K₁) ≅ Rc^! (K₁ ⊠ 𝔻_X K₂)`
(`AlgebraicGeometry.Etale.derivedHomRightDerivedUpperShriekExternalProductIso₂`, which for
`K₁ = K₂` is `AlgebraicGeometry.Etale.derivedHomRightDerivedUpperShriekExternalProductIso`) is
natural in `K₁` and in `K₂`.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

open _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {k : Type u} [Field k]
  [HasInvertibleExponent Λ (Spec (.of k))] {X C : Scheme.{u}}
  (a : X ⟶ Spec (.of k)) [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a]
  [HasCompactification a] [HasCompactification (pullback.fst a a)]
  (c : C ⟶ pullback a a) [HasCompactification c]
  [HasCompactification (c ≫ pullback.fst a a)] [QuasiCompact (c ≫ pullback.fst a a)]

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of k))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [HasCompactification a] [HasCompactification (pullback.fst a a)]
  [HasCompactification c] [HasCompactification (c ≫ pullback.fst a a)]
  [QuasiCompact (c ≫ pullback.fst a a)] in
/-- The composition isomorphism `L(c ≫ p₂)^* K ≅ Lc^* Lp₂^* K` at an object, with its target
spelled with the instances of the finite coefficient ring (as in
`AlgebraicGeometry.Etale.rightDerivedUpperShriekDerivedHomIso`) rather than those of a general
coefficient category. -/
noncomputable def leftDerivedUpperStarCompSndIso
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((c ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ≅
      (L((c)^*[ModuleCat.{u + 1} Λ])).obj ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K) :=
  (leftDerivedUpperStarComp _ c (pullback.snd a a)).app K

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of k))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [HasCompactification a] [HasCompactification (pullback.fst a a)]
  [HasCompactification c] [HasCompactification (c ≫ pullback.fst a a)]
  [QuasiCompact (c ≫ pullback.fst a a)] in
/-- The composition isomorphism `L(c ≫ p₂)^* ≅ Lc^* Lp₂^*` is natural. -/
lemma leftDerivedUpperStarCompSndIso_inv_naturality
    {K K' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (g : K' ⟶ K) :
    (leftDerivedUpperStarCompSndIso Λ a c K').inv ≫
        (L((c ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map g =
      (L((c)^*[ModuleCat.{u + 1} Λ])).map ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map g) ≫
        (leftDerivedUpperStarCompSndIso Λ a c K).inv :=
  ((leftDerivedUpperStarComp _ c (pullback.snd a a)).inv.naturality g).symm

/-- External duality for correspondences with two coefficient objects: for `K₁, K₂ ∈ Dctf(X, Λ)`
and a correspondence `c : C ⟶ X ×_k X` with legs `c₁ = c ≫ p₁`, `c₂ = c ≫ p₂`,

`RHom(Lc₂^* K₂, Rc₁^! K₁) ≅ Rc^! (K₁ ⊠ 𝔻_X K₂)`,

built as `AlgebraicGeometry.Etale.derivedHomRightDerivedUpperShriekExternalProductIso`. -/
noncomputable def derivedHomRightDerivedUpperShriekExternalProductIso₂
    {K₁ K₂ : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (h₁ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₁)
    (h₂ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂) :
    (RHom(C)[ModuleCat.{u + 1} Λ].obj
          (op ((L((c ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂))).obj
        ((R(c ≫ pullback.fst a a)^![Λ]).obj K₁) ≅
      (R(c)^![Λ]).obj (externalProduct (ModuleCat.{u + 1} Λ) a a K₁
        ((verdierDual Λ a).obj (op K₂))) :=
  ((RHom(C)[ModuleCat.{u + 1} Λ]).mapIso (leftDerivedUpperStarCompSndIso Λ a c K₂).symm.op).app _ ≪≫
    ((RHom(C)[ModuleCat.{u + 1} Λ]).obj _).mapIso
      ((rightDerivedUpperShriekCompIso Λ c (pullback.fst a a)).app K₁) ≪≫
    (rightDerivedUpperShriekDerivedHomIso Λ c
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂)
      ((R(pullback.fst a a)^![Λ]).obj K₁)).symm ≪≫
    (R(c)^![Λ]).mapIso (kunnethVerdierIso Λ a a h₁ h₂).symm

/-- External duality for one coefficient object is the case `K₁ = K₂` of external duality for
two. -/
lemma derivedHomRightDerivedUpperShriekExternalProductIso_eq
    {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    derivedHomRightDerivedUpperShriekExternalProductIso Λ a c hK =
      derivedHomRightDerivedUpperShriekExternalProductIso₂ Λ a c hK hK :=
  rfl


/-- If `u ≫ e'.hom = e.hom ≫ v` for isomorphisms `e`, `e'`, then `v ≫ e'.inv = e.inv ≫ u`. -/
private lemma inv_comp_eq_comp_inv_of_comp_hom_eq {𝒞 : Type*} [Category 𝒞] {A A' B B' : 𝒞}
    {e : A ≅ B} {e' : A' ≅ B'} {u : A ⟶ A'} {v : B ⟶ B'} (h : u ≫ e'.hom = e.hom ≫ v) :
    v ≫ e'.inv = e.inv ≫ u := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

omit [HasCompactification (c ≫ pullback.fst a a)] [QuasiCompact (c ≫ pullback.fst a a)] in
/-- The last two factors of external duality, `RHom(Lc^* Lp₂^* K₂, Rc^! Rp₁^! K₁) ≅
Rc^! RHom(Lp₂^* K₂, Rp₁^! K₁) ≅ Rc^! (K₁ ⊠ 𝔻_X K₂)`, are natural in `K₁`. -/
private lemma derivedHomIso_inv_comp_kunnethVerdierIso_inv_naturality_left
    {K₁ K₁' K₂ : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (h₁ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₁)
    (h₁' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₁')
    (h₂ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂) (f : K₁ ⟶ K₁') :
    (RHom(C)[ModuleCat.{u + 1} Λ].obj (op ((L((c)^*[ModuleCat.{u + 1} Λ])).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂)))).map
        ((R(c)^![Λ]).map ((R(pullback.fst a a)^![Λ]).map f)) ≫
      (rightDerivedUpperShriekDerivedHomIso Λ c
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂)
        ((R(pullback.fst a a)^![Λ]).obj K₁')).inv ≫
      (R(c)^![Λ]).map (kunnethVerdierIso Λ a a h₁' h₂).inv =
    (rightDerivedUpperShriekDerivedHomIso Λ c
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂)
        ((R(pullback.fst a a)^![Λ]).obj K₁)).inv ≫
      (R(c)^![Λ]).map (kunnethVerdierIso Λ a a h₁ h₂).inv ≫
      (R(c)^![Λ]).map
        (externalProductMap (ModuleCat.{u + 1} Λ) a a f (𝟙 ((verdierDual Λ a).obj (op K₂)))) := by
  have hκ := inv_comp_eq_comp_inv_of_comp_hom_eq
    (kunnethVerdierIso_hom_naturality_left Λ a a h₁ h₁' h₂ f)
  have hχ := inv_comp_eq_comp_inv_of_comp_hom_eq
    (rightDerivedUpperShriekDerivedHomIso_hom_naturality_right Λ c
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂) ((R(pullback.fst a a)^![Λ]).map f))
  rw [reassoc_of% hχ, ← Functor.map_comp, hκ, Functor.map_comp]

omit [HasCompactification (c ≫ pullback.fst a a)] [QuasiCompact (c ≫ pullback.fst a a)] in
/-- The last two factors of external duality, `RHom(Lc^* Lp₂^* K₂, Rc^! Rp₁^! K₁) ≅
Rc^! RHom(Lp₂^* K₂, Rp₁^! K₁) ≅ Rc^! (K₁ ⊠ 𝔻_X K₂)`, are natural in `K₂`. -/
private lemma derivedHomIso_inv_comp_kunnethVerdierIso_inv_naturality_right
    {K₁ K₂ K₂' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (h₁ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₁)
    (h₂ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂)
    (h₂' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂') (g : K₂' ⟶ K₂) :
    (RHom(C)[ModuleCat.{u + 1} Λ].map
        ((L((c)^*[ModuleCat.{u + 1} Λ])).map ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map
          g)).op).app ((R(c)^![Λ]).obj ((R(pullback.fst a a)^![Λ]).obj K₁)) ≫
      (rightDerivedUpperShriekDerivedHomIso Λ c
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂')
        ((R(pullback.fst a a)^![Λ]).obj K₁)).inv ≫
      (R(c)^![Λ]).map (kunnethVerdierIso Λ a a h₁ h₂').inv =
    (rightDerivedUpperShriekDerivedHomIso Λ c
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂)
        ((R(pullback.fst a a)^![Λ]).obj K₁)).inv ≫
      (R(c)^![Λ]).map (kunnethVerdierIso Λ a a h₁ h₂).inv ≫
      (R(c)^![Λ]).map
        (externalProductMap (ModuleCat.{u + 1} Λ) a a (𝟙 K₁) ((verdierDual Λ a).map g.op)) := by
  have hκ := inv_comp_eq_comp_inv_of_comp_hom_eq
    (kunnethVerdierIso_hom_naturality_right Λ a a h₁ h₂ h₂' g)
  have hχ := inv_comp_eq_comp_inv_of_comp_hom_eq
    (rightDerivedUpperShriekDerivedHomIso_hom_naturality_left Λ c
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map g) ((R(pullback.fst a a)^![Λ]).obj K₁))
  rw [reassoc_of% hχ, ← Functor.map_comp, hκ, Functor.map_comp]

/-- The unfolded form of
`derivedHomRightDerivedUpperShriekExternalProductIso₂_hom_naturality_right`. -/
private lemma derivedHomRightDerivedUpperShriekExternalProductIso₂_naturality_right_aux
    {K₁ K₂ K₂' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (h₁ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₁)
    (h₂ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂)
    (h₂' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂') (g : K₂' ⟶ K₂) :
    (RHom(C)[ModuleCat.{u + 1} Λ].map
          ((L((c ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map g).op).app
        ((R(c ≫ pullback.fst a a)^![Λ]).obj K₁) ≫
      (RHom(C)[ModuleCat.{u + 1} Λ].map (leftDerivedUpperStarCompSndIso Λ a c K₂').inv.op).app
        ((R(c ≫ pullback.fst a a)^![Λ]).obj K₁) ≫
      (RHom(C)[ModuleCat.{u + 1} Λ].obj (op ((L((c)^*[ModuleCat.{u + 1} Λ])).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂')))).map
        ((rightDerivedUpperShriekCompIso Λ c (pullback.fst a a)).hom.app K₁) ≫
      (rightDerivedUpperShriekDerivedHomIso Λ c
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂')
        ((R(pullback.fst a a)^![Λ]).obj K₁)).inv ≫
      (R(c)^![Λ]).map (kunnethVerdierIso Λ a a h₁ h₂').inv =
    (RHom(C)[ModuleCat.{u + 1} Λ].map (leftDerivedUpperStarCompSndIso Λ a c K₂).inv.op).app
        ((R(c ≫ pullback.fst a a)^![Λ]).obj K₁) ≫
      (RHom(C)[ModuleCat.{u + 1} Λ].obj (op ((L((c)^*[ModuleCat.{u + 1} Λ])).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂)))).map
        ((rightDerivedUpperShriekCompIso Λ c (pullback.fst a a)).hom.app K₁) ≫
      (rightDerivedUpperShriekDerivedHomIso Λ c
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂)
        ((R(pullback.fst a a)^![Λ]).obj K₁)).inv ≫
      (R(c)^![Λ]).map (kunnethVerdierIso Λ a a h₁ h₂).inv ≫
      (R(c)^![Λ]).map
        (externalProductMap (ModuleCat.{u + 1} Λ) a a (𝟙 K₁) ((verdierDual Λ a).map g.op)) := by
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, ← op_comp,
    leftDerivedUpperStarCompSndIso_inv_naturality, op_comp, Functor.map_comp,
    NatTrans.comp_app_assoc, ← NatTrans.naturality_assoc]
  congr 2
  exact derivedHomIso_inv_comp_kunnethVerdierIso_inv_naturality_right Λ a c h₁ h₂ h₂' g

/-- External duality is natural in the first coefficient object. -/
@[reassoc]
lemma derivedHomRightDerivedUpperShriekExternalProductIso₂_hom_naturality_left
    {K₁ K₁' K₂ : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (h₁ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₁)
    (h₁' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₁')
    (h₂ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂) (f : K₁ ⟶ K₁') :
    (RHom(C)[ModuleCat.{u + 1} Λ].obj
          (op ((L((c ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K₂))).map
        ((R(c ≫ pullback.fst a a)^![Λ]).map f) ≫
        (derivedHomRightDerivedUpperShriekExternalProductIso₂ Λ a c h₁' h₂).hom =
      (derivedHomRightDerivedUpperShriekExternalProductIso₂ Λ a c h₁ h₂).hom ≫
        (R(c)^![Λ]).map (externalProductMap (ModuleCat.{u + 1} Λ) a a f
          (𝟙 ((verdierDual Λ a).obj (op K₂)))) := by
  simp only [derivedHomRightDerivedUpperShriekExternalProductIso₂, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom, Category.assoc]
  rw [NatTrans.naturality_assoc, ← Functor.map_comp_assoc, NatTrans.naturality,
    Functor.map_comp_assoc, Functor.comp_map]
  congr 2
  -- the remaining terms differ from the statement of the auxiliary lemma only by proofs
  cast_proofs derivedHomIso_inv_comp_kunnethVerdierIso_inv_naturality_left Λ a c h₁ h₁' h₂ f

/-- External duality is natural in the second coefficient object. -/
@[reassoc]
lemma derivedHomRightDerivedUpperShriekExternalProductIso₂_hom_naturality_right
    {K₁ K₂ K₂' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (h₁ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₁)
    (h₂ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂)
    (h₂' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂') (g : K₂' ⟶ K₂) :
    (RHom(C)[ModuleCat.{u + 1} Λ].map
          ((L((c ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map g).op).app
        ((R(c ≫ pullback.fst a a)^![Λ]).obj K₁) ≫
        (derivedHomRightDerivedUpperShriekExternalProductIso₂ Λ a c h₁ h₂').hom =
      (derivedHomRightDerivedUpperShriekExternalProductIso₂ Λ a c h₁ h₂).hom ≫
        (R(c)^![Λ]).map (externalProductMap (ModuleCat.{u + 1} Λ) a a (𝟙 K₁)
          ((verdierDual Λ a).map g.op)) := by
  simp only [derivedHomRightDerivedUpperShriekExternalProductIso₂, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom, Category.assoc]
  -- the goal differs from the statement of the auxiliary lemma only by proofs
  cast_proofs derivedHomRightDerivedUpperShriekExternalProductIso₂_naturality_right_aux Λ a c
    h₁ h₂ h₂' g

end Etale

end AlgebraicGeometry
