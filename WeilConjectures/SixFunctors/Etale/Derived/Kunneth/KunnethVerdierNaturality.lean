/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ExternalProductMap
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdier
import WeilConjectures.CategoryTheory.Monoidal.Closed.ExternalHomNaturality
import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierUnit
import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.PullbackFstIsoNaturality
import WeilConjectures.Tactic.ExactByKernel
import WeilConjectures.Tactic.HEqCongr

/-!
# Naturality of the Künneth–Verdier isomorphism

For `X`, `Y` separated of finite type over a field `k` and `Λ` finite of invertible exponent, the
Künneth–Verdier isomorphism `κ : M ⊠ 𝔻_Y N ≅ RHom(Lp_Y^* N, Rp_X^! M)`
(`AlgebraicGeometry.Etale.kunnethVerdierIso`) is natural in `M`
(`AlgebraicGeometry.Etale.kunnethVerdierIso_hom_naturality_left`) and in `N`
(`AlgebraicGeometry.Etale.kunnethVerdierIso_hom_naturality_right`).

## Implementation details

The isomorphism `κ` is the transpose of a pairing built from the braiding, the monoidal structure
of `Lp_Y^*`, the evaluation and the inverse of the exceptional Künneth isomorphism
`α : Rp_X^! M ≅ M ⊠ ω_Y` (`CategoryTheory.externalIhomMap_comp_eq_curry`). Naturality in `N` is
then a computation in a monoidal closed category, and naturality in `M` follows from that of `α`
(`AlgebraicGeometry.Etale.externalProductMap_comp_rightDerivedUpperShriekPullbackFstIso_inv`).
As in `WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassTransportPairing`, the
computation is done in abstract lemmas over variables, fed with the factors of `κ` up to `HEq`
and instantiated with `exact_by_kernel`. The `HEq` inputs mix the instances found by instance
search with those inside `derivedHom` (for instance the two braidings of `ModuleCat`), so they
are passed through `heq_congr`, which leaves the kernel only these instance comparisons.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

open _root_.AlgebraicGeometry.Etale.DerivedCategory

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {k : Type u} [Field k]
  [HasInvertibleExponent Λ (Spec (.of k))] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k))
  (b : Y ⟶ Spec (.of k)) [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a]
  [HasCompactification b] [QuasiCompact b] [HasCompactification (pullback.fst a b)]

/-- The abstract form of `kunnethVerdierIso_hom_naturality_left`: if `κ` and `κ'` are the
composites of `M ≅ RHom(𝟙, M)`, the external Hom map, `RHom(𝟙 ⊠ N ≅ Q N, 1)` and `RHom(1, a)`,
and `a` is natural, then so is `κ`.

The internal hom `H` and the dual `D` are variables, and the factors are given up to `HEq`, so
that the lemma can be instantiated in the spelling of the derived categories of étale sheaves
without definitional unfolding. -/
private lemma kunnethVerdier_naturality_left_aux {C₁ C₂ C : Type*} [Category C₁]
    [MonoidalCategory C₁] [MonoidalClosed C₁] [Category C₂] [MonoidalCategory C₂]
    [MonoidalClosed C₂] [Category C] [MonoidalCategory C]
    [hβ : BraidedCategory C] [MonoidalClosed C] (P : C₁ ⥤ C) (Q : C₂ ⥤ C) [P.Monoidal]
    [Q.LaxMonoidal]
    (H : Cᵒᵖ ⥤ C ⥤ C) (hH : H = MonoidalClosed.internalHom) {M M' : C₁} (f : M ⟶ M')
    (N ω D : C₂) (hD : D = (ihom N).obj ω) {B B' : C} (a : P.obj M ⊗ Q.obj ω ⟶ B)
    (a' : P.obj M' ⊗ Q.obj ω ⟶ B') (g : B ⟶ B')
    (e : P.obj M ⊗ Q.obj ω ⟶ P.obj M' ⊗ Q.obj ω) (he : HEq e (P.map f ▷ Q.obj ω))
    (hnat : e ≫ a' = a ≫ g)
    (κ : P.obj M ⊗ Q.obj D ⟶ (H.obj (op (Q.obj N))).obj B)
    (κ' : P.obj M' ⊗ Q.obj D ⟶ (H.obj (op (Q.obj N))).obj B')
    (x₁ : P.obj M ⊗ Q.obj D ⟶ P.obj ((ihom (𝟙_ C₁)).obj M) ⊗ Q.obj D)
    (x₂ : P.obj ((ihom (𝟙_ C₁)).obj M) ⊗ Q.obj D ⟶
      (H.obj (op (P.obj (𝟙_ C₁) ⊗ Q.obj N))).obj (P.obj M ⊗ Q.obj ω))
    (x₃ : (H.obj (op (P.obj (𝟙_ C₁) ⊗ Q.obj N))).obj (P.obj M ⊗ Q.obj ω) ⟶
      (H.obj (op (Q.obj N))).obj (P.obj M ⊗ Q.obj ω))
    (x₄ : (H.obj (op (Q.obj N))).obj (P.obj M ⊗ Q.obj ω) ⟶ (H.obj (op (Q.obj N))).obj B)
    (x₁' : P.obj M' ⊗ Q.obj D ⟶ P.obj ((ihom (𝟙_ C₁)).obj M') ⊗ Q.obj D)
    (x₂' : P.obj ((ihom (𝟙_ C₁)).obj M') ⊗ Q.obj D ⟶
      (H.obj (op (P.obj (𝟙_ C₁) ⊗ Q.obj N))).obj (P.obj M' ⊗ Q.obj ω))
    (x₃' : (H.obj (op (P.obj (𝟙_ C₁) ⊗ Q.obj N))).obj (P.obj M' ⊗ Q.obj ω) ⟶
      (H.obj (op (Q.obj N))).obj (P.obj M' ⊗ Q.obj ω))
    (x₄' : (H.obj (op (Q.obj N))).obj (P.obj M' ⊗ Q.obj ω) ⟶ (H.obj (op (Q.obj N))).obj B')
    (hκ : κ = x₁ ≫ x₂ ≫ x₃ ≫ x₄) (hκ' : κ' = x₁' ≫ x₂' ≫ x₃' ≫ x₄')
    (h₁ : HEq x₁ (P.map (MonoidalClosed.unitNatIso.hom.app M) ▷ Q.obj D))
    (h₂ : HEq x₂ (MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) M N ω))
    (h₃ : HEq x₃ ((H.map (CategoryTheory.unitExternalMap P Q N).op).app (P.obj M ⊗ Q.obj ω)))
    (h₄ : HEq x₄ ((ihom (Q.obj N)).map a))
    (h₁' : HEq x₁' (P.map (MonoidalClosed.unitNatIso.hom.app M') ▷ Q.obj D))
    (h₂' : HEq x₂' (MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) M' N ω))
    (h₃' : HEq x₃' ((H.map (CategoryTheory.unitExternalMap P Q N).op).app (P.obj M' ⊗ Q.obj ω)))
    (h₄' : HEq x₄' ((ihom (Q.obj N)).map a'))
    (l : P.obj M ⊗ Q.obj D ⟶ P.obj M' ⊗ Q.obj D) (hl : HEq l (P.map f ▷ Q.obj D)) :
    l ≫ κ' = κ ≫ (H.obj (op (Q.obj N))).map g := by
  subst hH hD hκ hκ'
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  obtain rfl := eq_of_heq h₁'
  obtain rfl := eq_of_heq h₂'
  obtain rfl := eq_of_heq h₃'
  obtain rfl := eq_of_heq h₄'
  exact externalIhomMap_comp_naturality_left P Q f N ω a a' g hnat

/-- The abstract form of `kunnethVerdierIso_hom_naturality_right`: if `κ` and `κ'` are the
composites of `M ≅ RHom(𝟙, M)`, the external Hom map, `RHom(𝟙 ⊠ N ≅ Q N, 1)` and `RHom(1, a)`,
then `κ` is natural in `N`, contravariantly along `RHom(-, ω)`.

The internal hom `H` and the duals `D`, `D'` are variables, and the factors are given up to
`HEq`, so that the lemma can be instantiated in the spelling of the derived categories of étale
sheaves without definitional unfolding. -/
private lemma kunnethVerdier_naturality_right_aux {C₁ C₂ C : Type*} [Category C₁]
    [MonoidalCategory C₁] [MonoidalClosed C₁] [Category C₂] [MonoidalCategory C₂]
    [MonoidalClosed C₂] [Category C] [MonoidalCategory C]
    [hβ : BraidedCategory C] [MonoidalClosed C] (P : C₁ ⥤ C) (Q : C₂ ⥤ C) [P.Monoidal]
    [Q.LaxMonoidal]
    (H : Cᵒᵖ ⥤ C ⥤ C) (hH : H = MonoidalClosed.internalHom) (H₂ : C₂ᵒᵖ ⥤ C₂ ⥤ C₂)
    (hH₂ : H₂ = MonoidalClosed.internalHom) (M : C₁) {N N' : C₂} (g : N' ⟶ N)
    (ω D D' : C₂) (hD : D = (ihom N).obj ω) (hD' : D' = (ihom N').obj ω) {B : C}
    (a : P.obj M ⊗ Q.obj ω ⟶ B)
    (κ : P.obj M ⊗ Q.obj D ⟶ (H.obj (op (Q.obj N))).obj B)
    (κ' : P.obj M ⊗ Q.obj D' ⟶ (H.obj (op (Q.obj N'))).obj B)
    (x₁ : P.obj M ⊗ Q.obj D ⟶ P.obj ((ihom (𝟙_ C₁)).obj M) ⊗ Q.obj D)
    (x₂ : P.obj ((ihom (𝟙_ C₁)).obj M) ⊗ Q.obj D ⟶
      (H.obj (op (P.obj (𝟙_ C₁) ⊗ Q.obj N))).obj (P.obj M ⊗ Q.obj ω))
    (x₃ : (H.obj (op (P.obj (𝟙_ C₁) ⊗ Q.obj N))).obj (P.obj M ⊗ Q.obj ω) ⟶
      (H.obj (op (Q.obj N))).obj (P.obj M ⊗ Q.obj ω))
    (x₄ : (H.obj (op (Q.obj N))).obj (P.obj M ⊗ Q.obj ω) ⟶ (H.obj (op (Q.obj N))).obj B)
    (x₁' : P.obj M ⊗ Q.obj D' ⟶ P.obj ((ihom (𝟙_ C₁)).obj M) ⊗ Q.obj D')
    (x₂' : P.obj ((ihom (𝟙_ C₁)).obj M) ⊗ Q.obj D' ⟶
      (H.obj (op (P.obj (𝟙_ C₁) ⊗ Q.obj N'))).obj (P.obj M ⊗ Q.obj ω))
    (x₃' : (H.obj (op (P.obj (𝟙_ C₁) ⊗ Q.obj N'))).obj (P.obj M ⊗ Q.obj ω) ⟶
      (H.obj (op (Q.obj N'))).obj (P.obj M ⊗ Q.obj ω))
    (x₄' : (H.obj (op (Q.obj N'))).obj (P.obj M ⊗ Q.obj ω) ⟶ (H.obj (op (Q.obj N'))).obj B)
    (hκ : κ = x₁ ≫ x₂ ≫ x₃ ≫ x₄) (hκ' : κ' = x₁' ≫ x₂' ≫ x₃' ≫ x₄')
    (h₁ : HEq x₁ (P.map (MonoidalClosed.unitNatIso.hom.app M) ▷ Q.obj D))
    (h₂ : HEq x₂ (MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) M N ω))
    (h₃ : HEq x₃ ((H.map (CategoryTheory.unitExternalMap P Q N).op).app (P.obj M ⊗ Q.obj ω)))
    (h₄ : HEq x₄ ((ihom (Q.obj N)).map a))
    (h₁' : HEq x₁' (P.map (MonoidalClosed.unitNatIso.hom.app M) ▷ Q.obj D'))
    (h₂' : HEq x₂' (MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) M N' ω))
    (h₃' : HEq x₃' ((H.map (CategoryTheory.unitExternalMap P Q N').op).app (P.obj M ⊗ Q.obj ω)))
    (h₄' : HEq x₄' ((ihom (Q.obj N')).map a))
    (Dg : D ⟶ D') (hDg : HEq Dg ((H₂.map g.op).app ω))
    (l : P.obj M ⊗ Q.obj D ⟶ P.obj M ⊗ Q.obj D') (hl : l = P.obj M ◁ Q.map Dg) :
    l ≫ κ' = κ ≫ (H.map (Q.map g).op).app B := by
  subst hH hH₂ hD hD' hκ hκ' hl
  obtain rfl := eq_of_heq hDg
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  obtain rfl := eq_of_heq h₁'
  obtain rfl := eq_of_heq h₂'
  obtain rfl := eq_of_heq h₃'
  obtain rfl := eq_of_heq h₄'
  exact externalIhomMap_comp_naturality_right P Q M g ω a

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

/-- The Künneth–Verdier isomorphism as the composite of its four factors. -/
private lemma kunnethVerdierIso_hom_eq
    {M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N) :
    (kunnethVerdierIso Λ a b hM hN).hom =
      (externalProductMapIso (ModuleCat.{u + 1} Λ) a b
        ((derivedHomUnitIso Λ X).app M).symm (Iso.refl ((verdierDual Λ b).obj (op N)))).hom ≫
      (externalHomIso Λ a b (constructibleFiniteTor_unit Λ (X := X)) hN hM
        (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) b
          (constructibleFiniteTor_unit Λ))).hom ≫
      (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).mapIso
        (externalProductUnitLeftIso Λ a b N).symm.op).app
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).hom ≫
      (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).obj
          (op ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N))).mapIso
        (rightDerivedUpperShriekPullbackFstIso Λ a b M).symm).hom := by
  exact_by_kernel Eq.refl (kunnethVerdierIso Λ a b hM hN).hom

omit [HasInvertibleExponent Λ (Spec (.of k))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [QuasiCompact b] [HasCompactification (pullback.fst a b)] in
/-- `externalProductMapIso_derivedHomUnitIso_hom` for the Künneth–Verdier isomorphism. -/
private lemma externalProductMapIso_derivedHomUnitIso_heq
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    HEq (externalProductMapIso (ModuleCat.{u + 1} Λ) a b
        ((derivedHomUnitIso Λ X).app M).symm (Iso.refl ((verdierDual Λ b).obj (op N)))).hom
      ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).map (MonoidalClosed.unitNatIso.hom.app M) ▷
        (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ b).obj (op N))) := by
  exact_by_kernel heq_of_eq (externalProductMapIso_derivedHomUnitIso_hom a b M
    ((verdierDual Λ b).obj (op N)))

omit [HasInvertibleExponent Λ (Spec (.of k))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [QuasiCompact b] [HasCompactification (pullback.fst a b)] in
/-- `derivedHom_map_externalProductUnitLeftIso_hom` for the Künneth–Verdier isomorphism. -/
private lemma derivedHom_map_externalProductUnitLeftIso_heq
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    HEq ((((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).mapIso
        (externalProductUnitLeftIso Λ a b N).symm.op).app
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).hom)
      (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).map
        (CategoryTheory.unitExternalMap (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ]))
          (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])) N).op).app
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))) := by
  exact_by_kernel heq_of_eq (derivedHom_map_externalProductUnitLeftIso_hom a b N
    ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
      (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b)))

omit [IsSeparated a] in
/-- `RHom(1, α⁻¹)` is `ihom` applied to `α⁻¹`. -/
private lemma derivedHom_obj_mapIso_rightDerivedUpperShriekPullbackFstIso_heq
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    HEq (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).obj
        (op ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N))).mapIso
          (rightDerivedUpperShriekPullbackFstIso Λ a b M).symm).hom
      ((ihom ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N)).map
        (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv) := by
  exact_by_kernel HEq.refl (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).obj
    (op ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N))).mapIso
      (rightDerivedUpperShriekPullbackFstIso Λ a b M).symm).hom

omit [HasCompactification (pullback.fst a b)] in
/-- The external Hom isomorphism of the Künneth–Verdier isomorphism is the external
internal-hom map. -/
private lemma externalHomIso_heq
    {M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N) :
    HEq (externalHomIso Λ a b (constructibleFiniteTor_unit Λ (X := X)) hN hM
        (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) b (constructibleFiniteTor_unit Λ))).hom
      (MonoidalClosed.externalIhomMap (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ]))
        (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])) (𝟙_ _) M N (dualizingComplex Λ b)) := by
  exact_by_kernel HEq.refl (externalHomIso Λ a b (constructibleFiniteTor_unit Λ (X := X)) hN hM
    (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) b (constructibleFiniteTor_unit Λ))).hom

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of k))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [HasCompactification b] [QuasiCompact b]
  [HasCompactification (pullback.fst a b)] in
/-- The external product of a morphism with an identity is the whiskering of its pullback. -/
private lemma externalProductMap_id_right_heq {M M' : _root_.DerivedCategory
      (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : M ⟶ M') (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    HEq (externalProductMap (ModuleCat.{u + 1} Λ) a b f (𝟙 K))
      ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).map f ▷
        (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj K) := by
  exact_by_kernel heq_of_eq (externalProductMap_id_right (A := ModuleCat.{u + 1} Λ) a b
    (L := K) f)

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of k))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [HasCompactification b] [QuasiCompact b]
  [HasCompactification (pullback.fst a b)] in
/-- The external product of an identity with a morphism is the whiskering of its pullback. -/
private lemma externalProductMap_id_left_eq
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {K K' : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (g : K ⟶ K') :
    externalProductMap (ModuleCat.{u + 1} Λ) a b (𝟙 M) g =
      (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ◁
        (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).map g := by
  exact_by_kernel externalProductMap_id_left (A := ModuleCat.{u + 1} Λ) a b (K := M) g

omit [HasInvertibleExponent Λ (Spec (.of k))] [QuasiCompact b] in
/-- The Verdier dual of a morphism is `RHom(-, ω)` of it. -/
private lemma verdierDual_map_heq {N N' : _root_.DerivedCategory
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (g : N' ⟶ N) :
    HEq ((verdierDual Λ b).map g.op)
      (((RHom(Y)[ModuleCat.{u + 1} Λ]).map g.op).app (dualizingComplex Λ b)) := by
  exact_by_kernel heq_of_eq (verdierDual_map Λ b g.op)

/-- The Künneth–Verdier isomorphism `κ : M ⊠ 𝔻_Y N ≅ RHom(Lp_Y^* N, Rp_X^! M)` is natural
in `M`. -/
@[reassoc]
lemma kunnethVerdierIso_hom_naturality_left
    {M M' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hM' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M')
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N) (f : M ⟶ M') :
    externalProductMap (ModuleCat.{u + 1} Λ) a b f (𝟙 ((verdierDual Λ b).obj (op N))) ≫
        (kunnethVerdierIso Λ a b hM' hN).hom =
      (kunnethVerdierIso Λ a b hM hN).hom ≫
        (RHom(pullback a b)[ModuleCat.{u + 1} Λ].obj
          (op ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N))).map
            ((R(pullback.fst a b)^![Λ]).map f) := by
  exact_by_kernel kunnethVerdier_naturality_left_aux
    (hβ := _root_.DerivedCategory.braidedCategory' _)
    (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])) (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ]))
    (RHom(pullback a b)[ModuleCat.{u + 1} Λ]) rfl f N (dualizingComplex Λ b)
    ((verdierDual Λ b).obj (op N)) (verdierDual_obj_eq b N)
    (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv
    (rightDerivedUpperShriekPullbackFstIso Λ a b M').inv ((R(pullback.fst a b)^![Λ]).map f)
    (externalProductMap (ModuleCat.{u + 1} Λ) a b f (𝟙 (dualizingComplex Λ b)))
    (externalProductMap_id_right_heq Λ a b f (dualizingComplex Λ b))
    (externalProductMap_comp_rightDerivedUpperShriekPullbackFstIso_inv Λ a b f)
    (kunnethVerdierIso Λ a b hM hN).hom (kunnethVerdierIso Λ a b hM' hN).hom
    _ _ _ _ _ _ _ _ (kunnethVerdierIso_hom_eq Λ a b hM hN) (kunnethVerdierIso_hom_eq Λ a b hM' hN)
    (by
      have := externalProductMapIso_derivedHomUnitIso_heq Λ a b M N
      heq_congr)
    (by
      have := externalHomIso_heq Λ a b hM hN
      heq_congr)
    (by
      have := derivedHom_map_externalProductUnitLeftIso_heq Λ a b M N
      heq_congr)
    (by
      have := derivedHom_obj_mapIso_rightDerivedUpperShriekPullbackFstIso_heq Λ a b M N
      heq_congr)
    (by
      have := externalProductMapIso_derivedHomUnitIso_heq Λ a b M' N
      heq_congr)
    (by
      have := externalHomIso_heq Λ a b hM' hN
      heq_congr)
    (by
      have := derivedHom_map_externalProductUnitLeftIso_heq Λ a b M' N
      heq_congr)
    (by
      have := derivedHom_obj_mapIso_rightDerivedUpperShriekPullbackFstIso_heq Λ a b M' N
      heq_congr)
    (externalProductMap (ModuleCat.{u + 1} Λ) a b f (𝟙 ((verdierDual Λ b).obj (op N))))
    (externalProductMap_id_right_heq Λ a b f ((verdierDual Λ b).obj (op N)))

/-- The Künneth–Verdier isomorphism `κ : M ⊠ 𝔻_Y N ≅ RHom(Lp_Y^* N, Rp_X^! M)` is natural
in `N`. -/
@[reassoc]
lemma kunnethVerdierIso_hom_naturality_right
    {M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {N N' : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N)
    (hN' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N') (g : N' ⟶ N) :
    externalProductMap (ModuleCat.{u + 1} Λ) a b (𝟙 M) ((verdierDual Λ b).map g.op) ≫
        (kunnethVerdierIso Λ a b hM hN').hom =
      (kunnethVerdierIso Λ a b hM hN).hom ≫
        (RHom(pullback a b)[ModuleCat.{u + 1} Λ].map
          ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).map g).op).app
            ((R(pullback.fst a b)^![Λ]).obj M) := by
  exact_by_kernel kunnethVerdier_naturality_right_aux
    (hβ := _root_.DerivedCategory.braidedCategory' _)
    (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])) (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ]))
    (RHom(pullback a b)[ModuleCat.{u + 1} Λ]) rfl (RHom(Y)[ModuleCat.{u + 1} Λ]) rfl M g
    (dualizingComplex Λ b) ((verdierDual Λ b).obj (op N)) ((verdierDual Λ b).obj (op N'))
    (verdierDual_obj_eq b N) (verdierDual_obj_eq b N')
    (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv
    (kunnethVerdierIso Λ a b hM hN).hom (kunnethVerdierIso Λ a b hM hN').hom
    _ _ _ _ _ _ _ _ (kunnethVerdierIso_hom_eq Λ a b hM hN) (kunnethVerdierIso_hom_eq Λ a b hM hN')
    (by
      have := externalProductMapIso_derivedHomUnitIso_heq Λ a b M N
      heq_congr)
    (by
      have := externalHomIso_heq Λ a b hM hN
      heq_congr)
    (by
      have := derivedHom_map_externalProductUnitLeftIso_heq Λ a b M N
      heq_congr)
    (by
      have := derivedHom_obj_mapIso_rightDerivedUpperShriekPullbackFstIso_heq Λ a b M N
      heq_congr)
    (by
      have := externalProductMapIso_derivedHomUnitIso_heq Λ a b M N'
      heq_congr)
    (by
      have := externalHomIso_heq Λ a b hM hN'
      heq_congr)
    (by
      have := derivedHom_map_externalProductUnitLeftIso_heq Λ a b M N'
      heq_congr)
    (by
      have := derivedHom_obj_mapIso_rightDerivedUpperShriekPullbackFstIso_heq Λ a b M N'
      heq_congr)
    ((verdierDual Λ b).map g.op) (verdierDual_map_heq Λ b g)
    (externalProductMap (ModuleCat.{u + 1} Λ) a b (𝟙 M) ((verdierDual Λ b).map g.op))
    (externalProductMap_id_left_eq Λ a b M ((verdierDual Λ b).map g.op))

end Etale

end AlgebraicGeometry
