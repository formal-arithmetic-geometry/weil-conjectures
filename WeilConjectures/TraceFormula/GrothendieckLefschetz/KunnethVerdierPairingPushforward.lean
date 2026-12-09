/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethVerdierPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.VerdierDualEvaluation
public import WeilConjectures.CategoryTheory.PairingPushforwardCoherence
import WeilConjectures.Tactic.HEqCongr

/-!
# The Künneth–Verdier pairings and proper pushforward to the point
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal

open scoped CategoryTheory.Functor
namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

set_option hygiene false in
local notation "𝔰" => Spec (CommRingCat.of Ω)

variable (a K) in
set_option hygiene false in
local notation "Rι" => rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a

variable (a K) in
/-- **The exceptional Künneth isomorphism and proper pushforward to the point**: the Künneth map
`Ra_* K ⊠ Ra_* ω_X ⟶ R(a × a)_* (K ⊠ ω_X)`, followed by `R(a × a)_*` of the inverse of the
exceptional Künneth isomorphism `Rp₁^! K ≅ K ⊠ ω_X` and the exceptional pushforward map, is
`Ra_* K ≅ Ra_! K` on the first factor and the trace `τ_a : Ra_* ω_X ⟶ ω_s` on the second,
followed by
the inverse of the exceptional Künneth isomorphism of the point.

Not yet proved. Plan: transpose along `Rπ₁_! ⊣ Rπ₁^!`; compute the transposes of both exceptional
Künneth isomorphisms (inverse projection map, inverse compact-support base change, counit;
`map_rightDerivedUpperShriekPullbackFstIso_inv_comp_counit` in the scratch work); cancel the
projection map of `π₁` using `rightDerivedLowerShriekCompIso_projectionCompCompatible` for
`q ≫ π₁ = p₁ ≫ a`; the remaining identities are the compatibility of the base change maps of the
cube `(a × a, a, a)` (via `unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app_of_isProper`),
of the traces and of the projection formula of `a` at the unit. -/
theorem kunnethMapOfSquares_comp_map_inv_comp_exceptionalPushforwardMap :
    kunnethMapOfSquares (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.fst a a)
        (pullback.snd a a) (pullback.fst (𝟙 𝔰) (𝟙 𝔰)) (pullback.snd (𝟙 𝔰) (𝟙 𝔰)) a a
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) K (dualizingComplex Λ a) ≫
      (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map
        (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv ≫
      exceptionalPushforwardMap a K =
    (L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map ((Rι).inv.app K) ▷ _ ≫
      _ ◁ (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a)) ≫
      (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰)
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).inv := by
  sorry

set_option hygiene false in
/-- The point pairing before the Verdier evaluation. -/
local notation "𝔤₁" =>
  (α_ ((L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
        ((L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
        ((L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
          ((verdierDual Λ (𝟙 𝔰)).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))).inv ≫
    (β_ ((L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
        ((L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))).hom ▷
      (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
        ((verdierDual Λ (𝟙 𝔰)).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
    (α_ ((L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
        ((L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
        ((L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
          ((verdierDual Λ (𝟙 𝔰)).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))).hom ≫
    (L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
      μ (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ]))
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
        ((verdierDual Λ (𝟙 𝔰)).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
    (L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map ((Rι).hom.app K) ▷ _ ≫
    _ ◁ (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map
      (((derivedTensor (ModuleCat.{u + 1} Λ) _).map ((Rι).hom.app K)).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj _).map (verdierDualExchangeMap a K) ≫
        rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a K ((verdierDual Λ a).obj (op K)) ≫
        (R((a)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K))

omit [Finite Λ] in
/-- The transpose of the Künneth map of squares. -/
lemma homEquiv_symm_kunnethMapOfSquares_eq {W P X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    (h : W ⟶ P) (q₁ : W ⟶ X₁) (q₂ : W ⟶ X₂) (π₁ : P ⟶ Y₁) (π₂ : P ⟶ Y₂) (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (w₁ : h ≫ π₁ = q₁ ≫ f₁) (w₂ : h ≫ π₂ = q₂ ≫ f₂)
    (M₁ : DerivedCategory (Sheaf X₁.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (M₂ : DerivedCategory (Sheaf X₂.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).homEquiv _ _).symm
        (kunnethMapOfSquares (ModuleCat.{u + 1} Λ) h q₁ q₂ π₁ π₂ f₁ f₂ w₁ w₂ M₁ M₂) =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) h).app _).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) W).map
          (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) h q₁ π₁ f₁ w₁ M₁)).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) W).obj _).map
          (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) h q₂ π₂ f₂ w₂ M₂) := by
  rw [kunnethMapOfSquares, Equiv.symm_apply_apply]

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K) in
theorem homEquiv_symm_kunnethPushforwardMap :
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a)).homEquiv
        _ _).symm (kunnethPushforwardMap a K) =
      (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).map
        (((derivedTensor (ModuleCat.{u + 1} Λ) _).map
          ((L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map ((Rι).hom.app K))).app _) ≫
      (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).map
        (((derivedTensor (ModuleCat.{u + 1} Λ) _).obj _).map
          ((L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map
            (verdierDualExchangeMap a K))) ≫
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) (prodMapStructure a)).app
          _).app _ ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).map
        (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.fst a a)
          (pullback.fst (𝟙 𝔰) (𝟙 𝔰)) a (pullback.lift_fst _ _ _) K)).app _ ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).obj _).map
        (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.snd a a)
          (pullback.snd (𝟙 𝔰) (𝟙 𝔰)) a (pullback.lift_snd _ _ _)
          ((verdierDual Λ a).obj (op K))) := by
  rewrite [kunnethPushforwardMap]
  refine (Adjunction.homEquiv_symm_comp_eq _ _ _ _ (Adjunction.homEquiv_symm_comp_eq _ _ _ _
    (homEquiv_symm_kunnethMapOfSquares_eq _ _ _ _ _ _ _ _ _ _ _))).trans ?_
  heq_congr

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K) in
omit [Finite Λ] in
theorem sndBaseChangeCounit_eq :
    sndBaseChangeCounit a K =
      (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).map
        ((L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map ((Rι).hom.app K)) ≫
      tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.snd a a)
        (pullback.snd (𝟙 𝔰) (𝟙 𝔰)) a (pullback.lift_snd _ _ _) K := by
  rewrite [sndBaseChangeCounit]
  heq_congr


omit [Finite Λ] in
/-- Naturality of the tensor comparison of `Lg^*` in the first variable, in the form of
`CategoryTheory.MonoidalCategory.pairing_comp_eq`. -/
lemma leftDerivedUpperStarTensorComparison_app_app_naturality_left
    {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    {K K' : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (f : K ⟶ K')
    (M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((g)^*[ModuleCat.{u + 1} Λ])).map (((derivedTensor (ModuleCat.{u + 1} Λ) Y).map f).app M) ≫
        ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g).app K').app M =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g).app K).app M ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) Z).map
          ((L((g)^*[ModuleCat.{u + 1} Λ])).map f)).app _ :=
  leftDerivedUpperStarTensorIso_hom_naturality_left g f M

omit [Finite Λ] in
/-- Naturality of the tensor comparison of `Lg^*` in the second variable. -/
lemma leftDerivedUpperStarTensorComparison_app_app_naturality_right
    {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {M M' : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (f : M ⟶ M') :
    (L((g)^*[ModuleCat.{u + 1} Λ])).map (((derivedTensor (ModuleCat.{u + 1} Λ) Y).obj K).map f) ≫
        ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g).app K).app M' =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g).app K).app M ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj _).map
          ((L((g)^*[ModuleCat.{u + 1} Λ])).map f) :=
  leftDerivedUpperStarTensorIso_hom_naturality_right g K f

omit [Finite Λ] in
/-- The comparison of `Lg^*` is braided. -/
lemma leftDerivedUpperStar_map_braiding_hom_comp_tensorComparison_app_app
    {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (K M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((g)^*[ModuleCat.{u + 1} Λ])).map (β_ K M).hom ≫
        ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g).app M).app K =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g).app K).app M ≫
        (β_ ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) ((L((g)^*[ModuleCat.{u + 1} Λ])).obj M)).hom :=
  leftDerivedUpperStar_map_braiding_hom_δ _ g K M

omit [Finite Λ] in
/-- `μ ≫ δ = 𝟙` for `Lg^*`. -/
lemma leftDerivedUpperStar_μ_comp_tensorComparison {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (K M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    μ (L((g)^*[ModuleCat.{u + 1} Λ])) K M ≫
        ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g).app K).app M = 𝟙 _ :=
  Functor.Monoidal.μ_δ (L((g)^*[ModuleCat.{u + 1} Λ])) K M

omit [Finite Λ] in
/-- `δ ≫ μ = 𝟙` for `Lg^*`. -/
lemma leftDerivedUpperStar_tensorComparison_comp_μ {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (K M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g).app K).app M ≫
        μ (L((g)^*[ModuleCat.{u + 1} Λ])) K M = 𝟙 _ :=
  Functor.Monoidal.δ_μ (L((g)^*[ModuleCat.{u + 1} Λ])) K M

omit [Finite Λ] in
/-- The transpose of the cup product of the direct image. -/
lemma map_cupProduct_comp_counit {X Y : Scheme.{u}} (a : X ⟶ Y)
    (A B : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((a)^*[ModuleCat.{u + 1} Λ])).map
        (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a A B) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app (A ⊗ B) =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) a).app _).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app A)).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj A).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app B) :=
  Adjunction.map_rightAdjointCupProduct_comp_counit _ _ A B

omit [Finite Λ] in
/-- The base change counit is the composite of the composition isomorphisms and the counit. -/
lemma tensorBaseChangeCounitApp_eq_comp_inv_app_comp_hom_app
    {Y X' S' T : Scheme.{u}} (h : Y ⟶ X') (e : Y ⟶ T)
    (f' : X' ⟶ S') (g : T ⟶ S') (w : h ≫ f' = e ≫ g)
    (F : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) h e f' g w F =
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) h f').inv.app _ ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) e g (h ≫ f') w).hom.app _ ≫
        (L((e)^*[ModuleCat.{u + 1} Λ])).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).counit.app F) := by
  rw [tensorBaseChangeCounitApp]

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K) in
/-- The base change counit is monoidal, read on the evaluation. -/
theorem tensorComparison_comp_sndBaseChangeCounit_eq :
    ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) (prodMapStructure a)).app
        ((L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))).app
        ((L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).obj
          ((verdierDual Λ (𝟙 𝔰)).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))) ≫
      sndBaseChangeCounit a K ▷ _ ≫
      _ ◁ ((L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).map
          ((L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map
            (verdierDualExchangeMap a K)) ≫
        tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.snd a a)
          (pullback.snd (𝟙 𝔰) (𝟙 𝔰)) a (pullback.lift_snd _ _ _)
          ((verdierDual Λ a).obj (op K))) ≫
      μ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])) K ((verdierDual Λ a).obj (op K)) ≫
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K) =
    (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).map
        (μ (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ]))
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
          ((verdierDual Λ (𝟙 𝔰)).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))) ≫
      (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).map
        ((L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map
          (((derivedTensor (ModuleCat.{u + 1} Λ) _).map ((Rι).hom.app K)).app _ ≫
            ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj _).map (verdierDualExchangeMap a K) ≫
            rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a K
              ((verdierDual Λ a).obj (op K)) ≫
            (R((a)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K))) ≫
      tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.snd a a)
        (pullback.snd (𝟙 𝔰) (𝟙 𝔰)) a (pullback.lift_snd _ _ _) (dualizingComplex Λ a) :=
  MonoidalCategory.tensorComparison_comp_baseChangeCounit_eq
    (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ]))
    (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])) (L((a)^*[ModuleCat.{u + 1} Λ]))
    (R((a)_*[ModuleCat.{u + 1} Λ])) (derivedUpperStarLowerStarAdjunction _ a)
    (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ]))
    (L((prodMapStructure a ≫ pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ]))
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison _ (prodMapStructure a)).app X).app Y)
    (leftDerivedUpperStarTensorComparison_app_app_naturality_left _)
    (leftDerivedUpperStarTensorComparison_app_app_naturality_right _)
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison _ (pullback.snd (𝟙 𝔰) (𝟙 𝔰))).app X).app Y)
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison _ a).app X).app Y)
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison _ (pullback.snd a a)).app X).app Y)
    (leftDerivedUpperStarTensorComparison_app_app_naturality_left _)
    (leftDerivedUpperStarTensorComparison_app_app_naturality_right _)
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison _
      (prodMapStructure a ≫ pullback.snd (𝟙 𝔰) (𝟙 𝔰))).app X).app Y)
    (fun X Y ↦ μ (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])) X Y)
    (leftDerivedUpperStar_μ_comp_tensorComparison _)
    (fun f Y ↦ Functor.LaxMonoidal.μ_natural_left _ f Y)
    (fun X _ _ g ↦ Functor.LaxMonoidal.μ_natural_right _ X g)
    (fun X Y ↦ μ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])) X Y)
    (leftDerivedUpperStar_tensorComparison_comp_μ _)
    (leftDerivedUpperStarComp _ (prodMapStructure a) (pullback.snd (𝟙 𝔰) (𝟙 𝔰)))
    (leftDerivedUpperStarTensorComparison_comp_derivedTensor _ _ _ _ _)
    (leftDerivedUpperStarComp _ (pullback.snd a a) a _ (pullback.lift_snd _ _ _))
    (leftDerivedUpperStarTensorComparison_comp_derivedTensor _ _ _ _ _)
    (fun K L ↦ rightDerivedLowerStarCupProduct _ a K L) (map_cupProduct_comp_counit a)
    (fun M ↦ tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMapStructure a)
      (pullback.snd a a) (pullback.snd (𝟙 𝔰) (𝟙 𝔰)) a (pullback.lift_snd _ _ _) M)
    (tensorBaseChangeCounitApp_eq_comp_inv_app_comp_hom_app _ _ _ _ _)
    ((Rι).hom.app K) (verdierDualExchangeMap a K) (verdierDualEvaluation Λ a K) _
    (sndBaseChangeCounit_eq a K)

variable (a K) in
/-- The Künneth–Verdier pairing of `X`, read through the transpose of the Künneth map to the point
and the base change counit, is `L(a × a)^*` of the point pairing before the Verdier evaluation,
followed by the transposed Künneth map at `(K, ω_X)` and the exceptional Künneth isomorphism. -/
theorem kunnethVerdierPairing_eq_map_comp_homEquiv_symm_kunnethMapOfSquares :
    ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) (prodMapStructure a)).app
            _).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).map
            (sndBaseChangeCounit a K)).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).obj _).map
            (((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
              (prodMapStructure a)).homEquiv _ _).symm (kunnethPushforwardMap a K)) ≫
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
            (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K) ≫
          (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv =
      (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).map (𝔤₁) ≫
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (prodMapStructure a)).homEquiv _ _).symm
          (kunnethMapOfSquares (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.fst a a)
            (pullback.snd a a) (pullback.fst (𝟙 𝔰) (𝟙 𝔰)) (pullback.snd (𝟙 𝔰) (𝟙 𝔰)) a a
            (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) K (dualizingComplex Λ a)) ≫
        (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv :=
  MonoidalCategory.pairing_comp_eq (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ]))
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison _ (prodMapStructure a)).app X).app Y)
    (leftDerivedUpperStarTensorComparison_app_app_naturality_left _)
    (leftDerivedUpperStarTensorComparison_app_app_naturality_right _)
    (leftDerivedUpperStarTensorComparison_associativity _ _)
    (leftDerivedUpperStar_map_braiding_hom_comp_tensorComparison_app_app _)
    (sndBaseChangeCounit a K) _ _ _ _ _ (homEquiv_symm_kunnethPushforwardMap a K) _ _ _ _ _ _
    (homEquiv_symm_kunnethMapOfSquares_eq _ _ _ _ _ _ _ _ _ _ _)
    (tensorComparison_comp_sndBaseChangeCounit_eq a K) _

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K) in
/-- `Ra_! K ≅ Ra_* K` pulled back along `π₁`, followed by its inverse. -/
private theorem map_rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_inv_app :
    (L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map ((Rι).hom.app K) ≫
    (L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map ((Rι).inv.app K) = 𝟙 _ :=
  ((L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).mapIso ((Rι).app K)).hom_inv_id

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K) in
/-- Verdier duality for `a` defined by the trace, pulled back along `π₂`. -/
private theorem map_verdierDualEvaluation_rightDerivedLowerShriek :
    (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map
      (((derivedTensor (ModuleCat.{u + 1} Λ) _).map ((Rι).hom.app K)).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj _).map (verdierDualExchangeMap a K) ≫
        rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) a K ((verdierDual Λ a).obj (op K)) ≫
        (R((a)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K)) ≫
      (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a)) =
    (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map
            (verdierDualEvaluation Λ (𝟙 𝔰) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) := by
  rw [← CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg _ (verdierDualEvaluation_rightDerivedLowerShriek (a := a) (K := K))

variable (a K) in
/-- The point pairing before the evaluation, followed by `Ra_* K ≅ Ra_! K`, the trace and the
exceptional Künneth isomorphism of the point, is the Künneth–Verdier pairing of the point. -/
theorem pointPairing_comp_trace_comp_rightDerivedUpperShriekPullbackFstIso_inv :
    𝔤₁ ≫
      ((L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map ((Rι).inv.app K) ▷ _ ≫
      _ ◁ (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a)) ≫
      (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰)
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).inv) =
        (α_ ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
              (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))).inv ≫
          (β_ ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
              ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
            ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
              ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))).hom ▷
            (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
              ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
                (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
          (α_ ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
              ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
            ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
              ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
            ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
              ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
                (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))).hom ≫
          (L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
              ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
            μ (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ]))
              ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
              ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
          (L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
              ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
            (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).map
              (verdierDualEvaluation Λ (𝟙 (Spec (.of Ω))) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) ≫
          (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).inv := by
  apply MonoidalCategory.comp_whiskerRight_whiskerLeft_eq
  · exact map_rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_inv_app a K
  · exact map_verdierDualEvaluation_rightDerivedLowerShriek a K

variable (a K) in
/-- **The Künneth–Verdier pairings and proper pushforward to the point**: the Künneth–Verdier
pairing `Lp₂^* K ⊗ (K ⊠ 𝔻_X K) ⟶ Rp₁^! K` of `X`, read through the transpose
`L(a × a)^* (Ra_! K ⊠ 𝔻_s Ra_! K) ⟶ K ⊠ 𝔻_X K` of the Künneth map to the point and the base
change counit `L(a × a)^* Lπ₂^* Ra_! K ⟶ Lp₂^* K`, transposed along
`L(a × a)^* ⊣ R(a × a)_*` and followed by the exceptional pushforward map
`R(a × a)_* Rp₁^! K ⟶ Rπ₁^! Ra_! K`, is the Künneth–Verdier pairing of the point for `Ra_! K`. -/
theorem homEquiv_kunnethVerdierPairing_comp_exceptionalPushforwardMap :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a)).homEquiv _ _
        (((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) (prodMapStructure a)).app
            _).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).map
            (sndBaseChangeCounit a K)).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).obj _).map
            (((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
              (prodMapStructure a)).homEquiv _ _).symm (kunnethPushforwardMap a K)) ≫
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
            (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K) ≫
          (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv) ≫
        exceptionalPushforwardMap a K =
      (α_ ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
        ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
        ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
          ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
            (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))).inv ≫
        (β_ ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))).hom ▷
          (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
              (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
        (α_ ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
              (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))).hom ≫
        (L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
          μ (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ]))
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
            ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
        (L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
          (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).map
            (verdierDualEvaluation Λ (𝟙 (Spec (.of Ω))) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) ≫
        (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).inv := by
  exact Adjunction.homEquiv_comp_eq_of_eq _ _ _ _ _ _ _ _
    (kunnethVerdierPairing_eq_map_comp_homEquiv_symm_kunnethMapOfSquares a K)
    (kunnethMapOfSquares_comp_map_inv_comp_exceptionalPushforwardMap a K)
    (pointPairing_comp_trace_comp_rightDerivedUpperShriekPullbackFstIso_inv a K)


variable (a K) in
/-- **The Künneth–Verdier isomorphism and proper pushforward to the point**: the Künneth map to
the point, followed by `R(a × a)_*` of the Künneth–Verdier isomorphism
`K ⊠ 𝔻_X K ≅ RHom(Lp₂^* K, Rp₁^! K)` of `X` and the pushforward map of internal homs, is the
Künneth–Verdier isomorphism of the point for `Ra_! K`. -/
theorem kunnethPushforwardMap_comp_derivedHomPushforwardMap
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    kunnethPushforwardMap a K ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map (kunnethVerdierIso Λ a a hK hK).hom ≫
        derivedHomPushforwardMap a K =
      (kunnethVerdierIso Λ (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))
        (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK)
        (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK)).hom := by
  rw [derivedHomPushforwardMap]
  exact Adjunction.comp_map_comp_homEquiv_pushforwardPairing _ _ _ _
    (fun X _ _ f ↦ leftDerivedUpperStarTensorIso_hom_naturality_right _ X f) _ _ _ _ _ _ _ _ _
    (whiskerLeft_kunnethVerdierIso_hom_comp_counit a a hK hK)
    (whiskerLeft_kunnethVerdierIso_hom_comp_counit _ _ _ _)
    (homEquiv_kunnethVerdierPairing_comp_exceptionalPushforwardMap a K)

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
