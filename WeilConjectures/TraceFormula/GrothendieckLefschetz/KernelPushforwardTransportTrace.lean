/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforwardTransportAux
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ProperFactor.KunnethMapAgrees

/-!
# The trace part of the test map of the kernel pushforward

For a proper `f : T ⟶ X` over `s = Spec Ω` and `M ∈ D(T, Λ)` with `K = Rf_* M`, the trace `τ_f`
in the second factor followed by the adjoint `Rp₁_!(Lp₁^* K ⊗ Lp₂^* ω_X) ⟶ K` of the exceptional
Künneth isomorphism is the Künneth map `Π_f`, the composition law of `q ≫ p₁ = p₁ ≫ f` and `Rf_!`
of the adjoint of the exceptional Künneth isomorphism of `M`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.map_trace_comp_kunnethAdjoint`).

The proof factors `q = f × f` as `(f × 𝟙) ∘ (𝟙 × f)` through `T ×_s X`: the Künneth map factors
accordingly (`AlgebraicGeometry.Etale.externalProductKunnethMap_eq`); the first factor is treated by
transposing along `Lf^* ⊣ Rf_*` and compact-support base change
(`CohomologicalCorrespondence.kunnethAdjoint_rightDerivedLowerStar`), the second factor by the
projection formula, compact-support base change and the composition law of the traces
(`CohomologicalCorrespondence.map_trace_comp_kunnethAdjoint_snd`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))]

namespace CohomologicalCorrespondence

/-! ### Abstract lemmas -/

/-- The transpose along `Lf^* ⊣ Rf_*` of a map through a composition law `Rp_! Ru_! ≅ Rf_! Rs_!`,
when the base change `BC : Lf^* Rp_! ⟶ Rs_! Lu^*` is the mate of the composition law. -/
lemma _root_.CategoryTheory.Adjunction.map_comp_squareIso_eq_homEquiv {CP CX CT CR : Type*}
    [Category CP] [Category CX] [Category CT] [Category CR]
    (Fp : CP ⥤ CX) (Fs : CR ⥤ CT) (U U' : CR ⥤ CP) (Lu : CP ⥤ CR) (Lf : CX ⥤ CT) (Rf Rf' : CT ⥤ CX)
    (adju : Lu ⊣ U) (adjf : Lf ⊣ Rf) (σu : U' ≅ U) (σf : Rf' ≅ Rf) (Sq : U' ⋙ Fp ≅ Fs ⋙ Rf')
    (BC : ∀ Y, Lf.obj (Fp.obj Y) ⟶ Fs.obj (Lu.obj Y))
    (hBC : ∀ Y, adjf.unit.app (Fp.obj Y) ≫ Rf.map (BC Y) =
      Fp.map (adju.unit.app Y) ≫ Fp.map (σu.inv.app _) ≫ Sq.hom.app _ ≫ σf.hom.app _)
    {Y : CP} {Z : CR} (π : Y ⟶ U.obj Z) {K' : CT} (t : Fs.obj Z ⟶ K') :
    Fp.map (π ≫ σu.inv.app Z) ≫ Sq.hom.app Z ≫ Rf'.map t ≫ σf.hom.app K' =
      adjf.homEquiv _ _ (BC Y ≫ Fs.map ((adju.homEquiv _ _).symm π) ≫ t) := by
  sorry

/-- Abstract form of the naturality of the adjoint of the exceptional Künneth isomorphism. -/
lemma _root_.CategoryTheory.Functor.map_braiding_comp_projection_naturality {CP CX : Type*}
    [Category CP] [Category CX] (P : CP ⥤ CX) (L₁ : CX ⥤ CP) (TP : CP ⥤ CP ⥤ CP)
    (TX : CX ⥤ CX ⥤ CX) (βP : TP.flip ⟶ TP) (A : CP)
    (PF : ∀ N, (TX.obj (P.obj A)).obj N ≅ P.obj ((TP.obj A).obj (L₁.obj N)))
    (hPF : ∀ {N N' : CX} (φ : N ⟶ N'),
      P.map ((TP.obj A).map (L₁.map φ)) ≫ (PF N').inv = (PF N).inv ≫ (TX.obj (P.obj A)).map φ)
    {U : CX} (t : P.obj A ⟶ U) (lam : ∀ N, (TX.obj U).obj N ⟶ N)
    (hlam : ∀ {N N' : CX} (φ : N ⟶ N'), (TX.obj U).map φ ≫ lam N' = lam N ≫ φ)
    {N N' : CX} (φ : N ⟶ N') :
    P.map ((TP.map (L₁.map φ)).app A) ≫
        (P.map ((βP.app A).app (L₁.obj N')) ≫ (PF N').inv ≫ (TX.map t).app N' ≫ lam N') =
      (P.map ((βP.app A).app (L₁.obj N)) ≫ (PF N).inv ≫ (TX.map t).app N ≫ lam N) ≫ φ := by
  sorry

/-- Abstract form of the base change of the adjoint of the exceptional Künneth isomorphism along
a morphism in the first factor. -/
lemma _root_.CategoryTheory.Functor.map_braiding_comp_projection_baseChange
    {CP CX CT CR : Type*} [Category CP] [Category CX] [Category CT] [Category CR]
    (P : CP ⥤ CX) (S : CR ⥤ CT) (Lf : CX ⥤ CT) (Lu : CP ⥤ CR) (L₁ : CX ⥤ CP) (L₁' : CT ⥤ CR)
    (TP : CP ⥤ CP ⥤ CP) (TX : CX ⥤ CX ⥤ CX) (TT : CT ⥤ CT ⥤ CT) (TR : CR ⥤ CR ⥤ CR)
    (βP : TP.flip ⟶ TP) (βR : TR.flip ⟶ TR)
    (δu : ∀ X Y : CP, Lu.obj ((TP.obj X).obj Y) ⟶ (TR.obj (Lu.obj X)).obj (Lu.obj Y))
    (δf : ∀ X Y : CX, Lf.obj ((TX.obj X).obj Y) ⟶ (TT.obj (Lf.obj X)).obj (Lf.obj Y))
    (BC : ∀ Y : CP, Lf.obj (P.obj Y) ≅ S.obj (Lu.obj Y))
    (A : CP) (A' : CR) (K : CX) (κ : Lu.obj (L₁.obj K) ⟶ L₁'.obj (Lf.obj K))
    (c : Lu.obj A ⟶ A')
    (PFp : (TX.obj (P.obj A)).obj K ≅ P.obj ((TP.obj A).obj (L₁.obj K)))
    (PFs₁ : (TT.obj (S.obj (Lu.obj A))).obj (Lf.obj K) ≅
      S.obj ((TR.obj (Lu.obj A)).obj (L₁'.obj (Lf.obj K))))
    (PFs₂ : (TT.obj (S.obj A')).obj (Lf.obj K) ≅ S.obj ((TR.obj A').obj (L₁'.obj (Lf.obj K))))
    {UX : CX} {UT : CT} (tX : P.obj A ⟶ UX) (tR : S.obj A' ⟶ UT) (η : Lf.obj UX ⟶ UT)
    (lamX : (TX.obj UX).obj K ⟶ K) (lamT : (TT.obj UT).obj (Lf.obj K) ⟶ Lf.obj K)
    (h₁ : Lf.map PFp.hom ≫ (BC _).hom ≫ S.map (δu A (L₁.obj K)) ≫
        S.map ((TR.obj (Lu.obj A)).map κ) =
      δf (P.obj A) K ≫ (TT.map (BC A).hom).app (Lf.obj K) ≫ PFs₁.hom)
    (h₂ : (BC A).inv ≫ Lf.map tX ≫ η = S.map c ≫ tR)
    (hβ : Lu.map ((βP.app A).app (L₁.obj K)) ≫ δu A (L₁.obj K) =
      δu (L₁.obj K) A ≫ (βR.app (Lu.obj A)).app (Lu.obj (L₁.obj K)))
    (hBC : Lf.map (P.map ((βP.app A).app (L₁.obj K))) ≫ (BC _).hom =
      (BC _).hom ≫ S.map (Lu.map ((βP.app A).app (L₁.obj K))))
    (hPFs : S.map ((TR.map c).app (L₁'.obj (Lf.obj K))) ≫ PFs₂.inv =
      PFs₁.inv ≫ (TT.map (S.map c)).app (Lf.obj K))
    (hδf : Lf.map ((TX.map tX).app K) ≫ δf UX K =
      δf (P.obj A) K ≫ (TT.map (Lf.map tX)).app (Lf.obj K))
    (hlam : δf UX K ≫ (TT.map η).app (Lf.obj K) ≫ lamT = Lf.map lamX) :
    Lf.map (P.map ((βP.app A).app (L₁.obj K)) ≫ PFp.inv ≫ (TX.map tX).app K ≫ lamX) =
      (BC _).hom ≫ S.map (δu (L₁.obj K) A ≫ (TR.map κ).app (Lu.obj A) ≫
          (TR.obj (L₁'.obj (Lf.obj K))).map c) ≫
        S.map ((βR.app A').app (L₁'.obj (Lf.obj K))) ≫ PFs₂.inv ≫ (TT.map tR).app (Lf.obj K) ≫
          lamT := by
  sorry

/-! ### The adjoint of the exceptional Künneth isomorphism -/

section Adjoint

variable {X Y : Scheme.{u}} (a : X ⟶ Spec (.of Ω)) (b : Y ⟶ Spec (.of Ω)) [LocallyOfFiniteType a]
  [QuasiCompact a] [HasCompactification b] [QuasiCompact b]
  [HasCompactification (pullback.fst a b)]

/-- The adjoint of the exceptional Künneth isomorphism, explicitly: the symmetry, the inverse of
the projection formula, the inverse of base change, the counit of `Rb_! ⊣ Rb^!` and the unitor. -/
lemma kunnethAdjoint_eq (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    kunnethAdjoint a b K =
      (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).map
          (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a b)).inv.app
            ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).app
            ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
        (projectionIsoApp Λ (pullback.fst a b) _ K).inv ≫
        ((-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a b).flip
            (dualizingComplex Λ b)).inv ≫
          (L((a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ b).counit.app (𝟙_ _)) ≫
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).hom)).app K ≫
        (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X K).hom :=
  sorry

/-- The adjoint of the exceptional Künneth isomorphism is natural. -/
lemma kunnethAdjoint_naturality
    {N N' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (φ : N ⟶ N') :
    (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).map
        (((-⊗ᴸ-(pullback a b)[ModuleCat.{u + 1} Λ]).map
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).map φ)).app _) ≫
      kunnethAdjoint a b N' = kunnethAdjoint a b N ≫ φ := by
  sorry

end Adjoint

/-- The tensor comparison of a derived pullback commutes with the inverse symmetry of `⊗ᴸ`. -/
lemma leftDerivedUpperStar_map_derivedTensorBraiding_inv_comp {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (A B : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((g)^*[ModuleCat.{u + 1} Λ])).map
        (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) Y).inv.app A).app B) ≫
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g).app A).app B =
    ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g).app B).app A ≫
      ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) Z).inv.app
        ((L((g)^*[ModuleCat.{u + 1} Λ])).obj A)).app ((L((g)^*[ModuleCat.{u + 1} Λ])).obj B) := by
  sorry

/-! ### The first factor -/

section FirstFactor

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {f : T ⟶ X} [IsProper f]

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] in
/-- The product `f × 𝟙 : T ×_s X ⟶ X ×_s X` of a proper morphism is proper. -/
instance isProper_mapOverBaseRight : IsProper (pullback.mapOverBaseRight f a a) :=
  MorphismProperty.of_isPullback (isPullback_mapOverBaseRight_fst a a f).flip inferInstance

instance hasCompactification_mapOverBaseRight_fst :
    HasCompactification (pullback.mapOverBaseRight f a a ≫ pullback.fst a a) :=
  HasCompactification.of_comp_eq _ (pullback.fst (f ≫ a) a ≫ (f ≫ a)) a
    (by simp)

instance quasiCompact_mapOverBaseRight_fst :
    QuasiCompact (pullback.mapOverBaseRight f a a ≫ pullback.fst a a) :=
  HasCompactification.quasiCompact_of_locallyOfFiniteType _ a

instance hasCompactification_fst_comp :
    HasCompactification (pullback.fst (f ≫ a) a ≫ f) :=
  HasCompactification.of_comp_eq _ (pullback.fst (f ≫ a) a ≫ (f ≫ a)) a (by simp)

instance quasiCompact_fst_comp : QuasiCompact (pullback.fst (f ≫ a) a ≫ f) :=
  HasCompactification.quasiCompact_of_locallyOfFiniteType _ a

/-- The base change of the dualizing traces along `f` in the first factor. -/
lemma rightDerivedLowerShriekBaseChangeIso_inv_comp_unitIso :
    (rightDerivedLowerShriekBaseChangeIso Λ (isPullback_mapOverBaseRight_fst a a f)
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a))).inv ≫
      (L((f)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a a).flip
            (dualizingComplex Λ a)).inv ≫
          (L((a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ≫
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).hom) ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom =
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
          (pullback.snd a a) (pullback.snd (f ≫ a) a) (by simp)).inv.app (dualizingComplex Λ a)) ≫
      (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) a).flip
        (dualizingComplex Λ a)).inv ≫
      (L((f ≫ a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom := by
  sorry

end FirstFactor

section Naturality

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {f : T ⟶ X}
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The Künneth map `Rf_* M ⊠ B ⟶ R(f × 𝟙)_*(M ⊠ B)` is natural in `B`. -/
lemma externalProductRightDerivedLowerStarMap_naturality_right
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
  sorry

end Naturality

section FirstFactorMain

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {f : T ⟶ X} [IsProper f]

/-- **Base change of the adjoint of the exceptional Künneth isomorphism** along `f` in the first
factor. -/
theorem leftDerivedUpperStar_map_kunnethAdjoint
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((f)^*[ModuleCat.{u + 1} Λ])).map (kunnethAdjoint a a K) =
      (rightDerivedLowerShriekBaseChangeIso Λ (isPullback_mapOverBaseRight_fst a a f) _).hom ≫
        (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
          (((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ)
              (pullback.mapOverBaseRight f a a)).app _).app _ ≫
            ((-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]).map
              (derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ)
                (isPullback_mapOverBaseRight_fst a a f).toCommSq K)).app _ ≫
            ((-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]).obj _).map
              ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
                (pullback.snd a a) (pullback.snd (f ≫ a) a) (by simp)).inv.app
                  (dualizingComplex Λ a))) ≫
        kunnethAdjoint (f ≫ a) a ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K) := by
  sorry

variable (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- **The first factor**: the adjoint of the exceptional Künneth isomorphism of `Rf_* M` is the
Künneth map `Rf_* M ⊠ ω_X ⟶ R(f × 𝟙)_*(M ⊠ ω_X)`, the composition law of
`(f × 𝟙) ≫ p₁ = p₁ ≫ f` and `Rf_!` of the adjoint of the exceptional Künneth isomorphism of `M`
on `T ×_s X`. -/
theorem kunnethAdjoint_rightDerivedLowerStar :
    kunnethAdjoint a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (externalProductRightDerivedLowerStarMap (ModuleCat.{u + 1} Λ) a a f M
              (dualizingComplex Λ a) ≫
            (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
              (pullback.mapOverBaseRight f a a)).inv.app _) ≫
        (rightDerivedLowerShriekSquareIso Λ (pullback.mapOverBaseRight_fst f a a)).hom.app _ ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map (kunnethAdjoint (f ≫ a) a M) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M := by
  sorry

end FirstFactorMain

section SecondFactor

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {f : T ⟶ X} [IsProper f]

variable (a f) in
/-- The product `𝟙 × f : T ×_s T ⟶ T ×_s X` over `s = Spec Ω`. -/
noncomputable abbrev prodMapSnd : pullback (f ≫ a) (f ≫ a) ⟶ pullback (f ≫ a) a :=
  pullback.map (f ≫ a) (f ≫ a) (f ≫ a) a (𝟙 T) f (𝟙 (Spec (.of Ω))) (by simp) (by simp)

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] in
/-- The product `𝟙 × f : T ×_s T ⟶ T ×_s X` of a proper morphism is proper. -/
instance isProper_prodMapSnd : IsProper (prodMapSnd a f) :=
  MorphismProperty.of_isPullback (isPullback_map_id_snd (f ≫ a) a f).flip inferInstance

omit [IsProper f] in
lemma prodMapSnd_fst : prodMapSnd a f ≫ pullback.fst (f ≫ a) a = pullback.fst (f ≫ a) (f ≫ a) := by
  sorry

instance hasCompactification_prodMapSnd_fst :
    HasCompactification (prodMapSnd a f ≫ pullback.fst (f ≫ a) a) :=
  HasCompactification.of_comp_eq _ (pullback.fst (f ≫ a) (f ≫ a) ≫ (f ≫ a)) (f ≫ a) (by simp)

instance quasiCompact_prodMapSnd_fst : QuasiCompact (prodMapSnd a f ≫ pullback.fst (f ≫ a) a) :=
  HasCompactification.quasiCompact_of_locallyOfFiniteType _ (f ≫ a)

variable (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- **The second factor**: on `T ×_s X`, the trace `τ_f` in the second factor followed by the
adjoint of the exceptional Künneth isomorphism of `M` is the Künneth map
`M ⊠ Rf_* ω_T ⟶ R(𝟙 × f)_*(M ⊠ ω_T)`, the composition law of `(𝟙 × f) ≫ p₁ = p₁` and the adjoint
of the exceptional Künneth isomorphism of `M` on `T ×_s T`. -/
theorem map_trace_comp_kunnethAdjoint_snd :
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        (((-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]).obj _).map
          ((L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).map
            (dualizingComplexTrace Λ f a rfl))) ≫
      kunnethAdjoint (f ≫ a) a M =
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        (externalProductRightDerivedLowerStarSndMap (ModuleCat.{u + 1} Λ) (f ≫ a) a f M
            (dualizingComplex Λ (f ≫ a)) ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
            (prodMapSnd a f)).inv.app _) ≫
      ((rightDerivedLowerShriekCompIso Λ (prodMapSnd a f) (pullback.fst (f ≫ a) a)).inv.app _ ≫
        (rightDerivedLowerShriekCongrIso Λ (prodMapSnd_fst (a := a) (f := f))).hom.app _) ≫
      kunnethAdjoint (f ≫ a) (f ≫ a) M := by
  sorry

end SecondFactor

/-! ### Assembly -/

/-- Pasting of the composition laws of two squares along a factorisation `q = v ≫ u`. -/
lemma rightDerivedLowerShriekSquareIso_paste {Q R P T X : Scheme.{u}} (v : Q ⟶ R) (u : R ⟶ P)
    (p : P ⟶ X) (s : R ⟶ T) (f : T ⟶ X) (hu : u ≫ p = s ≫ f) {q : Q ⟶ P} {r : Q ⟶ T}
    (hq : v ≫ u = q) (hr : v ≫ s = r) (hqr : q ≫ p = r ≫ f)
    [HasCompactification v] [HasCompactification u] [HasCompactification p]
    [HasCompactification s] [HasCompactification f] [HasCompactification q]
    [HasCompactification r] [HasCompactification (v ≫ u)] [HasCompactification (v ≫ s)]
    [HasCompactification (u ≫ p)] [HasCompactification (s ≫ f)] [HasCompactification (q ≫ p)]
    [HasCompactification (r ≫ f)] [HasCompactification (v ≫ s ≫ f)]
    [HasCompactification ((v ≫ u) ≫ p)] [HasCompactification ((v ≫ s) ≫ f)]
    [QuasiCompact v] [QuasiCompact u] [QuasiCompact p] [QuasiCompact s] [QuasiCompact f]
    [QuasiCompact (v ≫ u)] [QuasiCompact (v ≫ s)] [QuasiCompact (u ≫ p)] [QuasiCompact (s ≫ f)]
    [QuasiCompact (q ≫ p)] [QuasiCompact (r ≫ f)] [QuasiCompact (v ≫ s ≫ f)]
    [QuasiCompact ((v ≫ u) ≫ p)] [QuasiCompact ((v ≫ s) ≫ f)]
    (Z : DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(p)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ v u).inv.app Z ≫
        (rightDerivedLowerShriekCongrIso Λ hq).hom.app Z) ≫
      (rightDerivedLowerShriekSquareIso Λ hqr).hom.app Z =
    (rightDerivedLowerShriekSquareIso Λ hu).hom.app ((R(v)_![ModuleCat.{u + 1} Λ]).obj Z) ≫
      (R(f)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ v s).inv.app Z ≫
        (rightDerivedLowerShriekCongrIso Λ hr).hom.app Z) := by
  sorry

/-- Abstract form of the assembly of the trace part. -/
lemma _root_.CategoryTheory.Functor.map_trace_assembly {CP CR CQ CX CT : Type*} [Category CP]
    [Category CR] [Category CQ] [Category CX] [Category CT] (Fp : CP ⥤ CX) (Us Uu : CR ⥤ CP)
    (Fs : CR ⥤ CT) (Ff : CT ⥤ CX) (Vs Vu : CQ ⥤ CR) (Fr : CQ ⥤ CT) (Qs Qu : CQ ⥤ CP)
    (σu : Us ≅ Uu) (σv : Vs ≅ Vu) (σq : Qs ≅ Qu) (Squ : Us ⋙ Fp ≅ Fs ⋙ Ff)
    (Sqq : Qs ⋙ Fp ≅ Fr ⋙ Ff) {ZQ : CQ} {AR AR' : CR} {AP AP' : CP} {M : CT} {K : CX}
    (cvs : Fs.obj (Vs.obj ZQ) ⟶ Fr.obj ZQ) (cvu : Uu.obj (Vu.obj ZQ) ⟶ Qu.obj ZQ)
    (cvu' : Us.obj (Vs.obj ZQ) ⟶ Qs.obj ZQ)
    (g : AP' ⟶ AP) (g' : AR' ⟶ AR) (πu : AP ⟶ Uu.obj AR) (πu' : AP' ⟶ Uu.obj AR')
    (πv : AR' ⟶ Vu.obj ZQ) (πq : AP' ⟶ Qu.obj ZQ) (tR : Fs.obj AR ⟶ M) (tT : Fr.obj ZQ ⟶ M)
    (σf : Ff.obj M ⟶ K) (kX : Fp.obj AP ⟶ K)
    (hEX1 : kX = Fp.map (πu ≫ σu.inv.app AR) ≫ Squ.hom.app AR ≫ Ff.map tR ≫ σf)
    (hnat : g ≫ πu = πu' ≫ Uu.map g')
    (hEX2 : Fs.map g' ≫ tR = Fs.map (πv ≫ σv.inv.app ZQ) ≫ cvs ≫ tT)
    (hπ : πq = πu' ≫ Uu.map πv ≫ cvu)
    (hσ : cvu ≫ σq.inv.app ZQ = Uu.map (σv.inv.app ZQ) ≫ σu.inv.app (Vs.obj ZQ) ≫ cvu')
    (hcube : Fp.map cvu' ≫ Sqq.hom.app ZQ = Squ.hom.app (Vs.obj ZQ) ≫ Ff.map cvs) :
    Fp.map g ≫ kX = Fp.map (πq ≫ σq.inv.app ZQ) ≫ Sqq.hom.app ZQ ≫ Ff.map tT ≫ σf := by
  sorry

section Assembly

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {f : T ⟶ X} [IsProper f]
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
  {aT : T ⟶ Spec (.of Ω)} [IsSeparated aT] [LocallyOfFiniteType aT] [QuasiCompact aT]
  (hf : f ≫ a = aT) [HasCompactification (pullback.fst aT aT ≫ f)]
  [QuasiCompact (pullback.fst aT aT ≫ f)]

/-- **The trace part**: the trace `τ_f` in the second factor followed by the adjoint of the
exceptional Künneth isomorphism of `Rf_* M` is the Künneth map `Π_f`, the composition law of
`q ≫ p₁ = p₁ ≫ f` and `Rf_!` of the adjoint of the exceptional Künneth isomorphism of `M`. -/
theorem map_trace_comp_kunnethAdjoint :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf)) ≫
      kunnethAdjoint a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        (prodMapKunnethMap hf M (dualizingComplex Λ aT) ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
            (prodMap a aT hf)).inv.app _) ≫
      (rightDerivedLowerShriekSquareIso Λ (prodMap_fst hf)).hom.app _ ≫
      (R(f)_![ModuleCat.{u + 1} Λ]).map (kunnethAdjoint aT aT M) ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M := by
  sorry

end Assembly

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
