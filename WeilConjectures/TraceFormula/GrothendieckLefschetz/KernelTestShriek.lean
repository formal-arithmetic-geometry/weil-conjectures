/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelTest
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelHomUncurry
public import WeilConjectures.SixFunctors.Etale.Derived.DerivedTensorBraidingSymmetry
import WeilConjectures.Tactic.ExactModProofs
import WeilConjectures.Tactic.TransportExact

/-!
# The test map of the kernel class in shriek form

Morphisms into `K ⊠ 𝔻_X K`, for `K ∈ Dctf(X, Λ)`, are determined by their test maps
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTest_injective`), since the
Künneth–Verdier isomorphism is the transpose of the pairing
(`AlgebraicGeometry.Etale.whiskerLeft_kunnethVerdierIso_hom_comp_counit`).

Let `c = (C, c₁, c₂, u)` be a cohomological correspondence on `K ∈ Dctf(X, Λ)` with support
`c : C ⟶ P = X ×_s X`. The test map `Rp₁_!(Rc_! Λ_C ⊗ Lp₂^* K) ⟶ K` of the kernel class in shriek
form `Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` is the coefficient `u : Lc₂^* K ⟶ Rc₁^! K`, read through
`Rp₁_!(Rc_! Λ_C ⊗ Lp₂^* K) ≅ Rc₁_! Lc₂^* K` and followed by the counit of `Rc₁_! ⊣ Rc₁^!`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTest_kernelShriek`).

## Implementation details

The statements are deduced from abstract forms over arbitrary categories, adjunctions and
bifunctors (`CategoryTheory.Adjunction.eq_of_homEquiv_symm_comp_map_comp_eq`,
`CategoryTheory.Adjunction.map_homEquiv_symm_comp_counit`,
`CategoryTheory.Adjunction.homEquiv_symm_comp_map_rightAdjointUniq`, ...), instantiated without
definitional unfolding. The objects of `D(C_ét)` appearing in the mate of the coefficient
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.mate_comp_traceClassSourceIso_hom`) are
elaborated with the instances of `KernelHomUncurry`, so the lemmas matching them are stated with
the same local instances; `eqToIso` is kept unfolded as `(eqToIso _).hom` (comparing it with
`eqToHom` makes the unifier reduce casts).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal

open scoped CategoryTheory.Functor

namespace CategoryTheory.Adjunction

section TestMap

variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (T : C ⥤ C ⥤ C)

/-- Transposes along `adj` of pairings `β ≫ T(N, y) ≫ e ≫ g` determine `y`, when
`T(N, κ) ≫ ε = e ≫ g` for an isomorphism `κ` and the counit `ε` of an adjunction `T(N, -) ⊣ G`. -/
lemma eq_of_homEquiv_symm_comp_map_comp_eq {N E B Z : C} {G : C ⥤ C}
    (adjT : T.obj N ⊣ G) {K : D} (κ : E ≅ G.obj (R.obj K)) (e : (T.obj N).obj E ⟶ B)
    (g : B ⟶ R.obj K) (h : (T.obj N).map κ.hom ≫ adjT.counit.app (R.obj K) = e ≫ g)
    (β : (T.obj Z).obj N ≅ (T.obj N).obj Z) {y y' : Z ⟶ E}
    (hy : (adj.homEquiv _ _).symm ((β.hom ≫ (T.obj N).map y ≫ e) ≫ g) =
      (adj.homEquiv _ _).symm ((β.hom ≫ (T.obj N).map y' ≫ e) ≫ g)) : y = y' := by
  have key : ∀ w : Z ⟶ E, (β.hom ≫ (T.obj N).map w ≫ e) ≫ g =
      β.hom ≫ (adjT.homEquiv _ _).symm (w ≫ κ.hom) := by
    intro w
    rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, Category.assoc,
      Category.assoc, h]
  have h1 := (adj.homEquiv _ _).symm.injective hy
  rw [key, key, cancel_epi] at h1
  exact (cancel_mono κ.hom).1 ((adjT.homEquiv _ _).symm.injective h1)

/-- Naturality of transposes of pairings `β ≫ T(N, y) ≫ e ≫ g` in the source of `y`. -/
lemma homEquiv_symm_comp_map_comp {N E B Z Z' : C} {K : D} (z : Z' ⟶ Z) (y : Z ⟶ E)
    (e : (T.obj N).obj E ⟶ B) (g : B ⟶ R.obj K)
    (β : (T.obj Z).obj N ≅ (T.obj N).obj Z) (β' : (T.obj Z').obj N ≅ (T.obj N).obj Z')
    (hβ : (T.map z).app N ≫ β.hom = β'.hom ≫ (T.obj N).map z) :
    (adj.homEquiv _ _).symm ((β'.hom ≫ (T.obj N).map (z ≫ y) ≫ e) ≫ g) =
      L.map ((T.map z).app N) ≫ (adj.homEquiv _ _).symm ((β.hom ≫ (T.obj N).map y ≫ e) ≫ g) := by
  rw [← Adjunction.homEquiv_naturality_left_symm]
  congr 1
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% hβ]

end TestMap

/-- The transpose of a pairing of `θ ≫ κ⁻¹`, when `T(N, κ⁻¹) ≫ e ≫ g` is the counit of an
adjunction `T(N, -) ⊣ G`. -/
lemma homEquiv_symm_comp_map_inv_comp {C D : Type*} [Category C] [Category D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) (T : C ⥤ C ⥤ C) {N E B Z : C} {G : C ⥤ C}
    (adjT : T.obj N ⊣ G) {K : D} (κ : E ≅ G.obj (R.obj K)) (e : (T.obj N).obj E ⟶ B)
    (g : B ⟶ R.obj K) (h : (T.obj N).map κ.inv ≫ e ≫ g = adjT.counit.app (R.obj K))
    (β : (T.obj Z).obj N ≅ (T.obj N).obj Z) (θ : Z ⟶ G.obj (R.obj K)) :
    (adj.homEquiv _ _).symm ((β.hom ≫ (T.obj N).map (θ ≫ κ.inv) ≫ e) ≫ g) =
      (adj.homEquiv _ _).symm (β.hom ≫ (T.obj N).map θ ≫ adjT.counit.app (R.obj K)) := by
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [h]

/-- The uncurried transpose of `e ⟶ [F A, R B] ≅ R [A, B]` along `S ⊣ R`: for an identification
`D : R [A, B] ≅ [F A, R B]` transposed, through a symmetry `b_𝒞`, a projection map `π` and a
symmetry `b_𝒟`, to the evaluation (`hD`), the `S ⊣ R` transpose of the transpose of
`w : F A ⊗ e ⟶ R B`, tensored with `A` and followed by the evaluation, is
`S e ⊗ A ⟶ S (e ⊗ F A) ⟶ S (F A ⊗ e) ⟶ S R B ⟶ B`. -/
lemma map_homEquiv_symm_comp_counit {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {S : 𝒟 ⥤ 𝒞}
    {R : 𝒞 ⥤ 𝒟} (adjS : S ⊣ R) (TC : 𝒞 ⥤ 𝒞 ⥤ 𝒞) (TD : 𝒟 ⥤ 𝒟 ⥤ 𝒟) {A B : 𝒞} {FA e : 𝒟}
    {HA : 𝒞 ⥤ 𝒞} (adjA : TC.obj A ⊣ HA) {HFA : 𝒟 ⥤ 𝒟} (adjFA : TD.obj FA ⊣ HFA)
    (D : R.obj (HA.obj B) ≅ HFA.obj (R.obj B)) (w : (TD.obj FA).obj e ⟶ R.obj B)
    (bC : TC.obj A ⟶ TC.flip.obj A) (bD : TD.flip.obj FA ⟶ TD.obj FA)
    (pm : ∀ Z : 𝒟, (TC.obj (S.obj Z)).obj A ⟶ S.obj ((TD.obj Z).obj FA))
    (pm_nat : ∀ {Z Z' : 𝒟} (g : Z ⟶ Z'),
      (TC.map (S.map g)).app A ≫ pm Z' = pm Z ≫ S.map ((TD.map g).app FA))
    (hD : (TC.obj A).map (S.map D.inv ≫ adjS.counit.app (HA.obj B)) ≫ adjA.counit.app B =
      bC.app _ ≫ pm _ ≫ S.map (bD.app _) ≫ S.map (adjFA.counit.app (R.obj B)) ≫
        adjS.counit.app B)
    (β : (TC.obj (S.obj e)).obj A ≅ (TC.obj A).obj (S.obj e))
    (hβ : β.hom ≫ bC.app (S.obj e) = 𝟙 _) :
    β.hom ≫ (TC.obj A).map ((adjS.homEquiv _ _).symm (adjFA.homEquiv _ _ w ≫ D.inv)) ≫
        adjA.counit.app B =
      pm e ≫ S.map (bD.app e ≫ w) ≫ adjS.counit.app B := by
  have h₁ := bC.naturality (S.map (adjFA.homEquiv _ _ w))
  have h₂ := bD.naturality (adjFA.homEquiv _ _ w)
  rw [Functor.flip_obj_map] at h₁ h₂
  have h₄ : (TD.obj FA).map (adjFA.homEquiv _ _ w) ≫ adjFA.counit.app (R.obj B) = w :=
    (adjFA.homEquiv_counit _ _ _).symm.trans ((adjFA.homEquiv _ _).symm_apply_apply _)
  rw [Functor.map_comp, Category.assoc] at hD
  rw [homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc]
  rw [hD, reassoc_of% h₁, reassoc_of% (pm_nat _), ← S.map_comp_assoc, ← S.map_comp_assoc,
    Category.assoc, reassoc_of% h₂, h₄, reassoc_of% hβ, S.map_comp, Category.assoc]

/-- The transpose along `P ⊣ R_P` of `q ≫ S(u ≫ v ≫ ψ₁ ≫ ψ₂) ≫ ε_S`, where `ψ₂` is the
comparison of right adjoints for a composition isomorphism `e : C ≅ S ⋙ P` and `ψ₁` is
compatible with an isomorphism `C ≅ C'` and the counits. -/
lemma homEquiv_symm_comp_map_rightAdjointUniq {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟]
    [Category ℰ] {S : 𝒟 ⥤ 𝒞} {Rs : 𝒞 ⥤ 𝒟} (adjS : S ⊣ Rs) {P : 𝒞 ⥤ ℰ} {Rp : ℰ ⥤ 𝒞}
    (adjP : P ⊣ Rp) {C : 𝒟 ⥤ ℰ} {Rc : ℰ ⥤ 𝒟} (adjC : C ⊣ Rc) {C' : 𝒟 ⥤ ℰ} {Rc' : ℰ ⥤ 𝒟}
    (adjC' : C' ⊣ Rc') (eC : C ≅ S ⋙ P) (ψ₂ : Rc ≅ Rp ⋙ Rs)
    (hψ₂ : ψ₂ = (adjC.ofNatIsoLeft eC).rightAdjointUniq (adjS.comp adjP))
    (cg : C ≅ C') (ψ₁ : Rc' ≅ Rc) {K : ℰ}
    (hψ₁ : C.map (ψ₁.app K).hom ≫ adjC.counit.app K = (cg.app _).hom ≫ adjC'.counit.app K)
    {X : 𝒞} {Y Y₁ Y₂ Y₃ Y₄ : 𝒟} (Q : X ≅ S.obj Y) (q : X ⟶ S.obj Y) (hQ : Q.hom = q)
    (u₁ : Y ⟶ Y₁) (u₂ : Y₁ ⟶ Y₂) (u₃ : Y₂ ⟶ Y₃) (u₄ : Y₃ ⟶ Y₄) (U₁ : Y ≅ Y₂)
    (hU₁ : U₁.hom = u₁ ≫ u₂) (U₂ : Y₂ ≅ Y₄) (hU₂ : U₂.hom = u₃ ≫ u₄) (v : Y₄ ⟶ Rc'.obj K) :
    (adjP.homEquiv _ _).symm (q ≫ S.map (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ v ≫ (ψ₁.app K).hom ≫
        (ψ₂.app K).hom) ≫ adjS.counit.app (Rp.obj K)) =
      (P.mapIso Q ≪≫ eC.symm.app Y ≪≫ cg.app Y ≪≫ C'.mapIso (U₁ ≪≫ U₂)).hom ≫ C'.map v ≫
        adjC'.counit.app K := by
  have h := rightAdjointUniq_hom_app_counit (adjC.ofNatIsoLeft eC) (adjS.comp adjP) K
  rw [← hψ₂] at h
  simp only [Functor.comp_obj, Functor.comp_map, comp_counit_app, ofNatIsoLeft_counit,
    NatTrans.comp_app, Functor.whiskerLeft_app] at h
  have hn : ∀ {Y Y' : 𝒟} (f : Y ⟶ Y'), P.map (S.map f) ≫ eC.inv.app Y' = eC.inv.app Y ≫ C.map f :=
    fun f ↦ eC.inv.naturality f
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, hQ, hU₁, hU₂] at hψ₁ ⊢
  rw [homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc]
  rw [h, reassoc_of% hn, reassoc_of% hn, reassoc_of% hn, reassoc_of% hn, reassoc_of% hn,
    reassoc_of% hn, hψ₁]
  simp only [cg.hom.naturality_assoc]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))]

section Unit

-- As in `WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelHomUncurry`.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

attribute [local instance] _root_.DerivedCategory.braidedCategory' in
omit [Finite Λ] in
/-- The left unitor of `D(X_ét)` is the inverse symmetry followed by the right unitor. -/
lemma derivedTensorBraiding_inv_app_app_unit_comp_rightUnitor {X : Scheme.{u}}
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) X).inv.app M).app (𝟙_ _) ≫ (ρ_ M).hom =
      (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X M).hom := by
  rw [derivedTensorBraiding_inv_app_app, braiding_tensorUnit_left, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

omit [Finite Λ] in
/-- The composition isomorphism of derived pullbacks for a composite `g₁₂ = g₁ ≫ g₂` is the one
of `g₁ ≫ g₂`, read through `L(g₁ ≫ g₂)^* = L(g₁₂)^*`. -/
lemma leftDerivedUpperStarComp_inv_app_comp_eqToIso_hom {T S R : Scheme.{u}} (g₁ : T ⟶ S)
    (g₂ : S ⟶ R) (g₁₂ : T ⟶ R) (h : g₁₂ = g₁ ≫ g₂)
    (M : DerivedCategory (Sheaf R.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (h' : (L((g₁ ≫ g₂)^*[ModuleCat.{u + 1} Λ])).obj M = (L((g₁₂)^*[ModuleCat.{u + 1} Λ])).obj M) :
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g₁ g₂).app M).inv ≫ (eqToIso h').hom =
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g₁ g₂ g₁₂ h).app M).inv := by
  subst h
  rw [eqToIso_refl, Iso.refl_hom, Category.comp_id]

end Unit

omit [Finite Λ] in
/-- The symmetry of `D(X_ét)` is involutive. -/
lemma derivedTensorBraidingIso_hom_comp_braiding_hom_app_app {X : Scheme.{u}}
    (M N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) X M N).hom ≫
      ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) X).hom.app N).app M = 𝟙 _ :=
  @SymmetricCategory.symmetry _ _ _ (_root_.DerivedCategory.symmetricCategory' _) M N

/-- The counits of the exceptional adjunctions of equal morphisms agree. -/
lemma map_rightDerivedUpperShriekIsoOfEq_comp_counit {X Y : Scheme.{u}} {f f' : X ⟶ Y}
    [HasCompactification f] [HasCompactification f'] (h : f = f') (h' : f' = f)
    (M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(f')_![ModuleCat.{u + 1} Λ]).map (((rightDerivedUpperShriekIsoOfEq (Λ := Λ) h).app M).hom) ≫
        (rightDerivedUpperShriekAdjunction Λ f').counit.app M =
      ((rightDerivedLowerShriekCongrIso Λ h').app _).hom ≫
        (rightDerivedUpperShriekAdjunction Λ f).counit.app M := by
  subst h
  simp only [rightDerivedUpperShriekIsoOfEq, rightDerivedLowerShriekCongrIso, Iso.app_hom,
    Iso.refl_hom, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

set_option hygiene false in
/-- The object `Lp₂^* K` of `D(P)`. -/
local notation "𝔄" => (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K
set_option hygiene false in
/-- The object `Rp₁^! K` of `D(P)`. -/
local notation "𝔅" => (R(pullback.fst a a)^![Λ]).obj K

section Pairing

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

/-- The Künneth–Verdier isomorphism is the transpose of the pairing. -/
lemma whiskerLeft_kunnethVerdierIso_hom_comp_counit_eq
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    𝔄 ◁ (kunnethVerdierIso Λ a a hK hK).hom ≫
      (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄).counit.app 𝔅 =
    kernelEvaluation a K ≫ (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv := by
  unfold kernelEvaluation
  simp only [Category.assoc]
  exact_mod_proofs whiskerLeft_kunnethVerdierIso_hom_comp_counit a a hK hK

/-- The inverse of the Künneth–Verdier isomorphism followed by the pairing is the evaluation. -/
lemma whiskerLeft_kunnethVerdierIso_inv_comp_eq
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    𝔄 ◁ (kunnethVerdierIso Λ a a hK hK).inv ≫ kernelEvaluation a K ≫
      (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv =
    (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄).counit.app 𝔅 := by
  unfold kernelEvaluation
  simp only [Category.assoc]
  exact_mod_proofs whiskerLeft_kunnethVerdierIso_inv_comp_pairing a a hK hK

end Pairing

/-- The test map of `θ ≫ κ⁻¹`, for `θ : Z ⟶ RHom(Lp₂^* K, Rp₁^! K)`, is the transpose of the
symmetry followed by the uncurried `θ`. -/
lemma kernelTest_comp_kunnethVerdierIso_inv
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (θ : Z ⟶ (RHom(pullback a a)[ModuleCat.{u + 1} Λ].obj (op 𝔄)).obj 𝔅) :
    kernelTest a K (θ ≫ (kunnethVerdierIso Λ a a hK hK).inv) =
      ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).homEquiv _ _).symm
        ((derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) Z 𝔄).hom ≫
          ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj 𝔄).map θ ≫
          (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄).counit.app 𝔅) := by
  unfold kernelTest kernelPairing
  transport_exact Adjunction.homEquiv_symm_comp_map_inv_comp
    (rightDerivedUpperShriekAdjunction Λ (pullback.fst a a))
    (-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ])
    (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄)
    (kunnethVerdierIso Λ a a hK hK) (kernelEvaluation a K)
    (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv
    (by transport_exact whiskerLeft_kunnethVerdierIso_inv_comp_eq (a := a) hK)
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) Z 𝔄) θ

variable (c : CohomologicalCorrespondence Λ a K)

/-- Morphisms to `K ⊠ 𝔻_X K` are determined by their test maps, for `K ∈ Dctf(X, Λ)`. -/
lemma kernelTest_injective (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {y y' : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))}
    (h : kernelTest a K y = kernelTest a K y') : y = y' := by
  refine Adjunction.eq_of_homEquiv_symm_comp_map_comp_eq
    (rightDerivedUpperShriekAdjunction Λ (pullback.fst a a))
    (-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ])
    (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄)
    (kunnethVerdierIso Λ a a hK hK) (kernelEvaluation a K)
    (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv
    (by transport_exact whiskerLeft_kunnethVerdierIso_hom_comp_counit_eq (a := a) hK)
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) Z 𝔄) ?_
  transport_exact h

/-- The test map of a composite `z ≫ y` is `Rp₁_!(z ⊗ Lp₂^* K)` followed by the test map of
`y`. -/
lemma kernelTest_comp
    {Z Z' : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (z : Z' ⟶ Z)
    (y : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    kernelTest a K (z ≫ y) =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map z).app _) ≫
        kernelTest a K y := by
  transport_exact Adjunction.homEquiv_symm_comp_map_comp
    (rightDerivedUpperShriekAdjunction Λ (pullback.fst a a))
    (-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]) z y (kernelEvaluation a K)
    (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) Z 𝔄)
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) Z' 𝔄)
    (derivedTensorBraidingIso_hom_naturality_left z _)

/-- The kernel class in shriek form is the `Rc_! ⊣ Rc^!` transpose of the mate followed by
`𝓗_c(K) ≅ Rc^! RHom(Lp₂^* K, Rp₁^! K)`, followed by the inverse of the Künneth–Verdier
isomorphism. -/
lemma kernelShriek_eq (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.kernelShriek hK =
      ((rightDerivedUpperShriekAdjunction Λ c.support).homEquiv _ _).symm
          (c.mate ≫ c.traceClassSourceIso.hom) ≫ (kunnethVerdierIso Λ a a hK hK).inv := by
  rw [kernelShriek, verdierDualityIso_hom_eq, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm]

/-- **The test map of the kernel class**: the test map of the kernel class in shriek form of a
correspondence is the coefficient read through `Rp₁_!(Rc_! Λ_C ⊗ Lp₂^* K) ≅ Rc₁_! Lc₂^* K`,
followed by the counit of `Rc₁_! ⊣ Rc₁^!`. -/
theorem kernelTest_kernelShriek (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    kernelTest a K (c.kernelShriek hK) =
      c.kernelTestIso.hom ≫ (R(c.c₁)_![ModuleCat.{u + 1} Λ]).map c.coeff ≫
        (rightDerivedUpperShriekAdjunction Λ c.c₁).counit.app K := by
  rw [kernelShriek_eq, kernelTest_comp_kunnethVerdierIso_inv, mate_comp_traceClassSourceIso_hom]
  refine (congrArg ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).homEquiv _ _).symm
    (Adjunction.map_homEquiv_symm_comp_counit (rightDerivedUpperShriekAdjunction Λ c.support)
      (-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(c.C)[ModuleCat.{u + 1} Λ])
      (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄)
      (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
        ((L((c.support)^*[ModuleCat.{u + 1} Λ])).obj 𝔄))
      (rightDerivedUpperShriekDerivedHomIso Λ c.support 𝔄 𝔅) _
      ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a a)).hom.app 𝔄)
      ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) c.C).inv.app
        ((L((c.support)^*[ModuleCat.{u + 1} Λ])).obj 𝔄))
      (fun Z ↦ ((projectionMap (ModuleCat.{u + 1} Λ) c.support).app Z).app 𝔄)
      (fun g ↦ by
        transport_exact NatTrans.congr_app
          ((projectionMap (ModuleCat.{u + 1} Λ) c.support).naturality g) 𝔄)
      (derivedTensor_map_map_derivedHomIso_inv_comp_counit (Λ := Λ) c.support 𝔄 𝔅)
      (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) _ 𝔄)
      (derivedTensorBraidingIso_hom_comp_braiding_hom_app_app _ _))).trans ?_
  unfold kernelTestIso
  have h := Adjunction.homEquiv_symm_comp_map_rightAdjointUniq
    (rightDerivedUpperShriekAdjunction Λ c.support)
    (rightDerivedUpperShriekAdjunction Λ (pullback.fst a a))
    (rightDerivedUpperShriekAdjunction Λ (c.support ≫ pullback.fst a a))
    (rightDerivedUpperShriekAdjunction Λ c.c₁)
    (rightDerivedLowerShriekCompIso Λ c.support (pullback.fst a a))
    (rightDerivedUpperShriekCompIso Λ c.support (pullback.fst a a)) rfl
    (rightDerivedLowerShriekCongrIso Λ (pullback.lift_fst c.c₁ c.c₂ c.w))
    (rightDerivedUpperShriekIsoOfEq (Λ := Λ) (pullback.lift_fst c.c₁ c.c₂ c.w).symm)
    (map_rightDerivedUpperShriekIsoOfEq_comp_counit _ _ K)
    (projectionIsoApp Λ c.support (𝟙_ _) 𝔄) _ (projectionIsoApp_hom Λ c.support (𝟙_ _) 𝔄)
    _ _ _ _ (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) _ _)
    (derivedTensorBraiding_inv_app_app_unit_comp_rightUnitor _).symm
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c.support (pullback.snd a a) c.c₂
      (pullback.lift_snd c.c₁ c.c₂ c.w).symm).app K).symm
    (leftDerivedUpperStarComp_inv_app_comp_eqToIso_hom _ _ _ _ K (by rw [pullback.lift_snd])).symm
    c.coeff
  exact h

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
