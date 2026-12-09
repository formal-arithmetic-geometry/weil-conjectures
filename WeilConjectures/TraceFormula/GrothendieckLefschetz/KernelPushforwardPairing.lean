/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.PairingTransport
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforwardEvaluation
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelTestShriek
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelTransport
import WeilConjectures.Tactic.ExactModProofs
import WeilConjectures.Tactic.TransportExact
import WeilConjectures.Tactic.TransportModProofs

/-!
# The pairing of the kernel pushforward

Let `f : T ⟶ X` be a proper morphism of separated `Ω`-schemes of finite type, `q = f × f` and
`M ∈ D(T, Λ)`. This file compares the pairings `Z ⊗ Lp₂^* K ⟶ Lp₁^* K ⊗ Lp₂^* ω` of kernels on
`X ×_s X` and on `T ×_s T`:

* `AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPairing_comp`: the pairing of a
  composite `z ≫ y` is `z ⊗ Lp₂^* K` followed by the pairing of `y`;
* `AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPairing_verdierDualPushforwardMap`:
  the pairing of `1 ⊠ χ_f` is the *pushforward pairing*
  `(Rf_* M ⊠ Rf_* 𝔻_T M) ⊗ Lp₂^* Rf_* M ⟶ Lp₁^* Rf_* M ⊗ Lp₂^* Rf_* ω_T`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPushforwardEvaluation`), built from
  the cup product of `f` and the evaluation of `M`, followed by the trace `τ_f`;
* `CohomologicalCorrespondence.kernelPushforwardEvaluation_comp_prodMapKunnethMap`: the pushforward
  pairing followed by the Künneth map `Π_f` is `Π_f ⊗ 1`, the projection map of
  `Rq_*` and `Rq_*` of the base change morphism and the pairing of the identity of `M ⊠ 𝔻_T M`.

## Implementation details

The statements are deduced from the abstract forms of
`WeilConjectures.CategoryTheory.Monoidal.PairingTransport`. Their hypotheses are left as goals
and closed by `exact_mod_proofs` or `transport_exact`: the lemmas closing them are elaborated in
other files, with other proofs of the instances `HasSheafify` and `IsGrothendieckAbelian` of the
categories of sheaves, and the kernel is slow to identify these proofs inside large terms.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

omit [Finite Λ] in
/-- The symmetry `σ_{M,N} : M ⊗ᴸ N ≅ N ⊗ᴸ M` of the derived tensor product is the braiding. -/
lemma derivedTensorBraidingIso_hom_eq {X : Scheme.{u}}
    (M N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) X M N).hom = (β_ M N).hom := by
  rw [← derivedTensorBraiding_inv_app_app]
  exact (Iso.comp_hom_eq_id (((derivedTensorBraiding _ X).app N).app M)).1
    (derivedTensorBraidingIso_hom_comp_braiding_hom_app_app M N)

/-- The projection isomorphism of a proper morphism `p`, read through `Rp_! ≅ Rp_*`, is the
projection map of `Rp_*`. -/
lemma projectionIsoApp_hom_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_app
    {Y Z : Scheme.{u}} (p : Y ⟶ Z) [IsProper p]
    (V : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (L : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (projectionIsoApp Λ p V L).hom ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) p).hom.app _ =
      ((-⊗ᴸ-(Z)[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) p).hom.app
            V)).app L ≫
        ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) p).app V).app L := by
  rw [projectionIsoApp_hom]
  cast_proofs projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar
    (ModuleCat.{u + 1} Λ) p V L

omit [Finite Λ] in
/-- Naturality of the base change morphism `Lh^* Lf'^* Rg_* N ⟶ Le^* N` in `N`. -/
@[reassoc]
lemma tensorBaseChangeCounitApp_naturality {X' S' T' Y' : Scheme.{u}} (h : Y' ⟶ X')
    (e : Y' ⟶ T') (f' : X' ⟶ S') (g : T' ⟶ S') (w : h ≫ f' = e ≫ g)
    {N N' : DerivedCategory (Sheaf T'.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (φ : N ⟶ N') :
    (L((h)^*[ModuleCat.{u + 1} Λ])).map ((L((f')^*[ModuleCat.{u + 1} Λ])).map
        ((R((g)_*[ModuleCat.{u + 1} Λ])).map φ)) ≫
        tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) h e f' g w N' =
      tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) h e f' g w N ≫
        (L((e)^*[ModuleCat.{u + 1} Λ])).map φ := by
  have h₁ := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) h f').inv.naturality
    ((R((g)_*[ModuleCat.{u + 1} Λ])).map φ)
  have h₂ := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) e g (h ≫ f') w).hom.naturality
    ((R((g)_*[ModuleCat.{u + 1} Λ])).map φ)
  have h₃ := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).counit.naturality φ
  simp only [Functor.comp_map, Functor.id_map] at h₁ h₂ h₃
  rw [tensorBaseChangeCounitApp, tensorBaseChangeCounitApp, reassoc_of% h₁, reassoc_of% h₂,
    ← Functor.map_comp, h₃, Functor.map_comp]
  simp only [Category.assoc]

namespace CohomologicalCorrespondence

section Pairing

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- The pairing of a composite `z ≫ y` is `z ⊗ Lp₂^* K` followed by the pairing of `y`. -/
lemma kernelPairing_comp
    {Z Z' : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (z : Z' ⟶ Z)
    (y : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    kernelPairing a K (z ≫ y) =
      ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map z).app _ ≫ kernelPairing a K y := by
  rw [kernelPairing, kernelPairing, derivedTensorBraidingIso_hom_naturality_left_assoc]
  congr 1
  exact (whiskerLeft_comp_assoc _ _ _ _).trans rfl

end Pairing

section Pushforward

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The *pushforward pairing*
`(Rf_* M ⊠ Rf_* 𝔻_T M) ⊗ Lp₂^* Rf_* M ⟶ Lp₁^* Rf_* M ⊗ Lp₂^* Rf_* ω_T`: the symmetries, the
multiplication of `Lp₂^*`, the cup product of `f` and `Rf_*` of the evaluation of `M`. -/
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

/-- The evaluation of `Rf_* M` precomposed with `χ_f` is the cup product of `f`, the evaluation of
`M` and the trace `τ_f`. -/
lemma whiskerLeft_verdierDualPushforwardMap_comp_verdierDualEvaluation :
    (R((f)_*[ModuleCat.{u + 1} Λ])).obj M ◁ verdierDualPushforwardMap hf M ≫
        verdierDualEvaluation Λ a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
      (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M ((verdierDual Λ aT).obj (op M)) ≫
        (R((f)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ aT M)) ≫
        dualizingComplexTrace Λ f a hf := by
  have h := map_homEquiv_comp_verdierDualEvaluation (a := a) ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
    (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M ((verdierDual Λ aT).obj (op M)) ≫
        (R((f)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ aT M) ≫
        dualizingComplexTrace Λ f a hf)
  have e : verdierDualPushforwardMap hf M =
      (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)).homEquiv
        ((R((f)_*[ModuleCat Λ])).obj ((verdierDual Λ aT).obj (op M))) (dualizingComplex Λ a)
      (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M ((verdierDual Λ aT).obj (op M)) ≫
        (R((f)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ aT M) ≫
        dualizingComplexTrace Λ f a hf) := by
    transport_mod_proofs verdierDualPushforwardMap.eq_1 hf M
  rw [← e] at h
  rw [Category.assoc]
  exact h

/-- The pairing of `1 ⊠ χ_f` is the pushforward pairing followed by the trace `τ_f`. -/
theorem kernelPairing_verdierDualPushforwardMap :
    kernelPairing a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
        (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualPushforwardMap hf M))) =
      kernelPushforwardEvaluation (a := a) M ≫
        (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf) :=
    by
  have h := Functor.pairing_whiskerLeft_map_eq (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ]))
    ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    (verdierDualPushforwardMap hf M) _ _ _
    (whiskerLeft_verdierDualPushforwardMap_comp_verdierDualEvaluation hf M)
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) _ _).hom
    (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualPushforwardMap hf M))) rfl
  unfold kernelPairing kernelEvaluation kernelPushforwardEvaluation
  exact_mod_proofs h

omit [Finite Λ] [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT]
  [LocallyOfFiniteType aT] [QuasiCompact aT] [IsProper f] in
/-- The base change morphism of the second factor is compatible with the cup product of `f`. -/
lemma map_μ_comp_map_cupProduct_comp_tensorBaseChangeCounitApp
    (N N' : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((prodMap a aT hf)^*[ModuleCat.{u + 1} Λ])).map
        (μ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])) ((R((f)_*[ModuleCat.{u + 1} Λ])).obj N)
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj N') ≫
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map
            (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f N N')) ≫
        tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd aT aT)
          (pullback.snd a a) f (prodMap_snd hf) (N ⊗ N') =
      δ (L((prodMap a aT hf)^*[ModuleCat.{u + 1} Λ])) _ _ ≫
        (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd aT aT)
          (pullback.snd a a) f (prodMap_snd hf) N ⊗ₘ
          tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd aT aT)
            (pullback.snd a a) f (prodMap_snd hf) N') ≫
        μ (L((pullback.snd aT aT)^*[ModuleCat.{u + 1} Λ])) N N' :=
  Functor.map_μ_comp_map_cup_comp_baseChange _ _ _ _ _
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd a a))
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.snd aT aT) f _ (prodMap_snd hf))
    (fun X Y ↦ leftDerivedUpperStarTensorComparison_comp (ModuleCat.{u + 1} Λ) _ _ _ rfl X Y)
    (fun X Y ↦ leftDerivedUpperStarTensorComparison_comp (ModuleCat.{u + 1} Λ) _ _ _
      (prodMap_snd hf) X Y) _
    (Adjunction.map_rightAdjointCupProduct_comp_counit _ _ N N')

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] [IsProper f] in
/-- **The evaluation part**: the pushforward pairing followed by the Künneth map `Π_f` is
`Π_f ⊗ 1`, the projection map of `Rq_*` and `Rq_*` of the base change morphism of the second
factor and the pairing of the identity of `M ⊠ 𝔻_T M`. -/
theorem kernelPushforwardEvaluation_comp_prodMapKunnethMap :
    kernelPushforwardEvaluation (a := a) M ≫ prodMapKunnethMap hf M (dualizingComplex Λ aT) =
      ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map
          (prodMapKunnethMap hf M ((verdierDual Λ aT).obj (op M)))).app _ ≫
        ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) (prodMap a aT hf)).app
          _).app _ ≫
        (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map
          (((-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ]).obj _).map
              (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf)
                (pullback.snd aT aT) (pullback.snd a a) f (prodMap_snd hf) M) ≫
            kernelPairing aT M (𝟙 _)) := by
  have h := Adjunction.pairing_comp_kunneth (L((prodMap a aT hf)^*[ModuleCat.{u + 1} Λ]))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMap a aT hf))
    (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ]))
    (L((pullback.snd aT aT)^*[ModuleCat.{u + 1} Λ])) (R((f)_*[ModuleCat.{u + 1} Λ]))
    ?hβ
    (verdierDualEvaluation Λ aT M)
    ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    ((L((pullback.fst aT aT)^*[ModuleCat.{u + 1} Λ])).obj M)
    (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.fst aT aT)
      (pullback.fst a a) f (prodMap_fst hf) M)
    (fun N ↦ tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf)
      (pullback.snd aT aT) (pullback.snd a a) f (prodMap_snd hf) N)
    ?ht₂
    (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M ((verdierDual Λ aT).obj (op M)))
    ?hcup
    (prodMapKunnethMap hf M ((verdierDual Λ aT).obj (op M))) ?hPk
    (prodMapKunnethMap hf M (dualizingComplex Λ aT)) ?hPkω
    (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) (prodMap a aT hf)).app _).app _)
    ?hpm
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) _ _).hom ?hb
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback aT aT) _ _).hom ?hb'
    (𝟙 (externalProduct (ModuleCat.{u + 1} Λ) aT aT M ((verdierDual Λ aT).obj (op M)))) ?hy
  case hβ =>
    intro A B
    exact_mod_proofs
      leftDerivedUpperStar_map_braiding_hom_δ (ModuleCat.{u + 1} Λ) (prodMap a aT hf) A B
  case ht₂ =>
    exact_mod_proofs tensorBaseChangeCounitApp_naturality (Λ := Λ) _ _ _ _ (prodMap_snd hf) _
  case hcup => exact_mod_proofs map_μ_comp_map_cupProduct_comp_tensorBaseChangeCounitApp hf M _
  case hPk => transport_exact (homEquiv_symm_kunnethMapOfSquares (A := ModuleCat.{u + 1} Λ)
      (prodMap a aT hf) (pullback.fst aT aT) (pullback.snd aT aT) (pullback.fst a a)
      (pullback.snd a a) f f (by simp) (by simp) M ((verdierDual Λ aT).obj (op M)))
  case hPkω => transport_exact (homEquiv_symm_kunnethMapOfSquares (A := ModuleCat.{u + 1} Λ)
      (prodMap a aT hf) (pullback.fst aT aT) (pullback.snd aT aT) (pullback.fst a a)
      (pullback.snd a a) f f (by simp) (by simp) M (dualizingComplex Λ aT))
  case hpm => transport_exact (homEquiv_symm_rightDerivedLowerStarProjectionMap
      (A := ModuleCat.{u + 1} Λ) (p := prodMap a aT hf)
      ((L((pullback.fst aT aT)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
        (L((pullback.snd aT aT)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M)))
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)))
  case hb => transport_exact (derivedTensorBraidingIso_hom_eq
      ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ⊗
        (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M))))
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)))
  case hb' => transport_exact (derivedTensorBraidingIso_hom_eq
      ((L((pullback.fst aT aT)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
        (L((pullback.snd aT aT)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M)))
      ((L((pullback.snd aT aT)^*[ModuleCat.{u + 1} Λ])).obj M))
  case hy => rfl
  unfold kernelPushforwardEvaluation kernelPairing kernelEvaluation
  transport_exact h

end Pushforward

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
