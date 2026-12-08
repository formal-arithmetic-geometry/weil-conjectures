/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforward

/-!
# The test map of the kernel pushforward: the splitting into the evaluation and the trace parts

The test map of a kernel `y : Z ⟶ K ⊠ 𝔻_X K` is the pairing
`Z ⊗ Lp₂^* K ⟶ Lp₁^* K ⊗ Lp₂^* ω_X` (`CohomologicalCorrespondence.kernelPairing`) followed by the
adjoint `Rp₁_!(Lp₁^* K ⊗ Lp₂^* ω_X) ⟶ K` of the exceptional Künneth isomorphism
(`CohomologicalCorrespondence.kunnethAdjoint`). The transport of test maps along `f` is natural
in the kernel (`CohomologicalCorrespondence.kernelTransport_comp`).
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

section Adjoint

variable {X Y : Scheme.{u}} (a : X ⟶ Spec (.of Ω)) (b : Y ⟶ Spec (.of Ω)) [LocallyOfFiniteType a]
  [QuasiCompact a] [HasCompactification b] [QuasiCompact b]
  [HasCompactification (pullback.fst a b)]
  (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The *adjoint of the exceptional Künneth isomorphism* `Rp₁_!(Lp₁^* K ⊗ Lp₂^* ω_Y) ⟶ K` on
`X ×_s Y`: the `Rp₁_! ⊣ Rp₁^!` transpose of the inverse of `Rp₁^! K ≅ K ⊠ ω_Y`. -/
noncomputable def kunnethAdjoint :
    (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).obj
        (externalProduct (ModuleCat.{u + 1} Λ) a b K (dualizingComplex Λ b)) ⟶ K :=
  ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a b)).homEquiv _ _).symm
    (rightDerivedUpperShriekPullbackFstIso Λ a b K).inv

end Adjoint

section Test

variable {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω)) [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The *evaluation pairing* `Lp₂^* K ⊗ (Lp₁^* K ⊗ Lp₂^* 𝔻_X K) ⟶ Lp₁^* K ⊗ Lp₂^* ω_X` of the
Künneth–Verdier pairing. -/
noncomputable def kernelEvaluation :
    (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K))) ⟶
      (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
        (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) :=
  (α_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
      ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((verdierDual Λ a).obj (op K)))).inv ≫
    (β_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ▷
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K)) ≫
    (α_ ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
          ((verdierDual Λ a).obj (op K)))).hom ≫
    (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁
      μ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])) K ((verdierDual Λ a).obj (op K)) ≫
    (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K)

/-- The *pairing* `Z ⊗ Lp₂^* K ⟶ Lp₁^* K ⊗ Lp₂^* ω_X` of a kernel `y : Z ⟶ K ⊠ 𝔻_X K`: the
symmetry, `Lp₂^* K ⊗ y` and the evaluation pairing. -/
noncomputable def kernelPairing
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (y : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj Z).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K) ⟶
      (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
        (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) :=
  (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) Z
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ≫
    (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁
      (y : Z ⟶ (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
        (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K))) ≫
    kernelEvaluation a K

/-- The test map of a kernel is its pairing followed by the adjoint of the exceptional Künneth
isomorphism. -/
lemma kernelTest_eq_kernelPairing
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (y : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    kernelTest a K y =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map (kernelPairing a K y) ≫
        kunnethAdjoint a a K := by
  sorry

end Test

section Pushforward

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The pairing part of the kernel pushforward before the trace:
`(K ⊠ Rf_* 𝔻_T M) ⊗ Lp₂^* K ⟶ Lp₁^* K ⊗ Lp₂^*(K ⊗ Rf_* 𝔻_T M) ⟶ Lp₁^* K ⊗ Lp₂^* Rf_* ω_T`, the
symmetries, the multiplication of `Lp₂^*`, the cup product of `f` and `Rf_*` of the evaluation. -/
noncomputable def kernelPushforwardEvaluation :
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj
        (externalProduct (ModuleCat.{u + 1} Λ) a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M))))).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) ⟶
      (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ⊗
        (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ aT)) :=
  (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) _ _).hom ≫
    (α_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M))))).inv ≫
    (β_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))).hom ▷
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M))) ≫
    (α_ ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M))))).hom ≫
    (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
      μ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])) ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M))) ≫
    (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map
        (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M
            ((verdierDual Λ aT).obj (op M)) ≫
          (R((f)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ aT M))

variable [HasCompactification (pullback.fst aT aT ≫ f)] [QuasiCompact (pullback.fst aT aT ≫ f)]

/-- Naturality in the kernel of a transport through a composition law and a projection map. -/
lemma _root_.CategoryTheory.Functor.map_comp_squareIso_naturality {CQ CP CX CT : Type*}
    [Category CQ] [Category CP] [Category CX] [Category CT]
    (P : CP ⥤ CX) (H Hs : CQ ⥤ CP) (G : CQ ⥤ CT) (F : CT ⥤ CX) (Sq : H ⋙ P ≅ G ⋙ F) (σ : H ≅ Hs)
    (TQ : CQ ⥤ CQ ⥤ CQ) (TP : CP ⥤ CP ⥤ CP) (L : CP) {L' L'' : CQ} (c : L' ⟶ L'')
    (PF : ∀ W, (TP.obj (H.obj W)).obj L ⟶ H.obj ((TQ.obj W).obj L'))
    (hPF : ∀ {W W' : CQ} (z : W' ⟶ W),
      (TP.map (H.map z)).app L ≫ PF W = PF W' ≫ H.map ((TQ.map z).app L'))
    {W W' : CQ} (z : W' ⟶ W) {Y : CT} {Z : CX} (t : G.obj ((TQ.obj W).obj L'') ⟶ Y)
    (e : F.obj Y ⟶ Z) :
    P.map ((TP.map (σ.inv.app W')).app L ≫ PF W') ≫ Sq.hom.app ((TQ.obj W').obj L') ≫
        F.map (G.map ((TQ.obj W').map c) ≫ G.map ((TQ.map z).app L'') ≫ t) ≫ e =
      P.map ((TP.map (Hs.map z)).app L) ≫
        P.map ((TP.map (σ.inv.app W)).app L ≫ PF W) ≫ Sq.hom.app ((TQ.obj W).obj L') ≫
          F.map (G.map ((TQ.obj W).map c) ≫ t) ≫ e := by
  sorry

/-- The transport of test maps is natural in the kernel. -/
lemma kernelTransport_comp
    {W W' : DerivedCategory (Sheaf (pullback aT aT).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (z : W' ⟶ W)
    (t : (R(pullback.fst aT aT)_![ModuleCat.{u + 1} Λ]).obj
        (((-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ]).obj W).obj
          ((L((pullback.snd aT aT)^*[ModuleCat.{u + 1} Λ])).obj M)) ⟶ M) :
    kernelTransport hf M ((R(pullback.fst aT aT)_![ModuleCat.{u + 1} Λ]).map
        (((-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ]).map z).app _) ≫ t) =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map
            ((R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map z)).app _) ≫
        kernelTransport hf M t := by
  sorry

end Pushforward

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
