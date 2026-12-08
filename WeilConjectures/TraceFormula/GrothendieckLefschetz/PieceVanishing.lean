/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClass

/-!
# Vanishing of the corner terms of the open–closed decomposition at a rational point

Let `Ω` be a field, `Λ` a finite ring of exponent invertible in `Ω`, `X` a separated `Ω`-scheme of
finite type, `j : U ⟶ X` a quasi-compact open immersion and `x : Spec Ω ⟶ X` a closed point not in
the image of `j`. For `B` on `U` and `A` on the point, the pieces `K' = j_! B` and `K'' = Rx_* A`
have disjoint supports. This file states the vanishing of the corner morphism groups on `X ×_Ω X`
used by the additivity of trace classes along the open–closed triangle
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_eq_add_of_distTriang`):

* no morphism of degree `-1` from the class `R(𝟙, h)_! Λ_X` of the graph of an endomorphism `h`
  fixing `x` to `Rx_* A ⊠ 𝔻_X (j_! B)`
  (`AlgebraicGeometry.Etale.eq_zero_of_lowerShriek_graph_closedPiece`);
* no morphism of degree `-1` from `j_! B ⊠ 𝔻_X K` or from `K ⊠ 𝔻_X (Rx_* A)` to
  `Rx_* A' ⊠ 𝔻_X (j_! B')` (`AlgebraicGeometry.Etale.eq_zero_of_openPiece_closedPiece`,
  `AlgebraicGeometry.Etale.eq_zero_of_closedPiece_closedPiece`);
* no morphism of degree `1` from `j_! B ⊠ 𝔻_X (Rx_* A)` to `RΔ_* ω_X`
  (`AlgebraicGeometry.Etale.eq_zero_of_openPiece_shift_diagonal`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated

open scoped CategoryTheory.Functor

namespace CategoryTheory

/-- Shifting a vanishing statement: no nonzero morphism `T ⟶ Z⟦-1⟧` if there is no nonzero
morphism `T⟦1⟧ ⟶ Z`. -/
lemma eq_zero_of_shift_neg_one {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasShift 𝒞 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] {T Z : 𝒞}
    (h : ∀ ψ : T⟦(1 : ℤ)⟧ ⟶ Z, ψ = 0) (φ : T ⟶ Z⟦(-1 : ℤ)⟧) : φ = 0 := by
  apply (shiftFunctor 𝒞 (1 : ℤ)).map_injective
  rw [Functor.map_zero]
  have := h ((shiftFunctor 𝒞 (1 : ℤ)).map φ ≫ (shiftFunctorCompIsoId 𝒞 (-1 : ℤ) 1
    (neg_add_cancel 1)).hom.app Z)
  rwa [Preadditive.IsIso.comp_right_eq_zero] at this

end CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ]

/-! ### Generalities -/

section General

/-- The derived internal hom out of a zero object vanishes: `RHom(0, M) = 0`. -/
lemma isZero_derivedHom_obj_obj_of_isZero {Y : Scheme.{u}}
    {K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (hK : IsZero K)
    (M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsZero ((RHom(Y)[ModuleCat.{u + 1} Λ].obj (op K)).obj M) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((derivedTensorHomAdjunction _ K).homEquiv _ _).symm.injective
  exact (isZero_derivedTensor_obj_obj_of_isZero_left hK _).eq_of_src _ _

/-- No nonzero morphism `M ⟶ Rx_* A` if `Lx^* M = 0`. -/
lemma eq_zero_of_isZero_leftDerivedUpperStar {P Y : Scheme.{u}} (x : P ⟶ Y)
    {M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hM : IsZero ((L((x)^*[ModuleCat.{u + 1} Λ])).obj M))
    {A : DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : M ⟶ (R((x)_*[ModuleCat.{u + 1} Λ])).obj A) : ψ = 0 :=
  ((derivedUpperStarLowerStarAdjunction _ x).homEquiv _ _).symm.injective (hM.eq_of_src _ _)

/-- The pullback of `j_! B` along a morphism with image disjoint from that of the open immersion
`j` vanishes. -/
lemma isZero_leftDerivedUpperStar_openImmersionLowerShriek {P Y V : Scheme.{u}} (j : V ⟶ Y)
    [IsOpenImmersion j] (x : P ⟶ Y) (hjx : Disjoint (Set.range j.base) (Set.range x.base))
    (B : DerivedCategory (Sheaf V.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsZero ((L((x)^*[ModuleCat.{u + 1} Λ])).obj ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B)) :=
  (isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _ j x
    hjx.symm _).of_iso ((leftDerivedUpperStarIsoMapDerivedCategory _ x).app _)

/-- Shifting the last argument of `Lx^* Rf_! (N ⊗ -)` preserves vanishing. -/
lemma isZero_leftDerivedUpperStar_lowerShriek_tensor_shift {P Y Z : Scheme.{u}} [Finite Λ]
    (f : Y ⟶ Z) [HasCompactification f] (x : P ⟶ Z)
    (N : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {T : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (h : IsZero ((L((x)^*[ModuleCat.{u + 1} Λ])).obj ((R(f)_![ModuleCat.{u + 1} Λ]).obj
      (((derivedTensor (ModuleCat.{u + 1} Λ) Y).obj N).obj T)))) :
    IsZero ((L((x)^*[ModuleCat.{u + 1} Λ])).obj ((R(f)_![ModuleCat.{u + 1} Λ]).obj
      (((derivedTensor (ModuleCat.{u + 1} Λ) Y).obj N).obj (T⟦(1 : ℤ)⟧)))) :=
  ((shiftFunctor _ (1 : ℤ)).map_isZero h).of_iso
    ((L((x)^*[ModuleCat.{u + 1} Λ])).mapIso
        ((R(f)_![ModuleCat.{u + 1} Λ]).mapIso
          ((((derivedTensor (ModuleCat.{u + 1} Λ) Y).obj N).commShiftIso (1 : ℤ)).app T) ≪≫
          ((R(f)_![ModuleCat.{u + 1} Λ]).commShiftIso (1 : ℤ)).app _) ≪≫
      ((L((x)^*[ModuleCat.{u + 1} Λ])).commShiftIso (1 : ℤ)).app _)

/-- `Lx^* Rf_! (W ⊗ Lf^* M) = 0` if `Lx^* M = 0`: the projection formula for `f` and the
monoidality of `Lx^*`. -/
lemma isZero_leftDerivedUpperStar_lowerShriek_tensor {P Y Z : Scheme.{u}} [Finite Λ]
    (f : Y ⟶ Z) [HasCompactification f] (x : P ⟶ Z)
    (W : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {M : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hM : IsZero ((L((x)^*[ModuleCat.{u + 1} Λ])).obj M)) :
    IsZero ((L((x)^*[ModuleCat.{u + 1} Λ])).obj ((R(f)_![ModuleCat.{u + 1} Λ]).obj
      (((derivedTensor (ModuleCat.{u + 1} Λ) Y).obj W).obj
        ((L((f)^*[ModuleCat.{u + 1} Λ])).obj M)))) := by
  have := isIso_projectionMap_of_finite Λ f
  exact (isZero_derivedTensor_obj_obj_of_isZero_right _ hM).of_iso
    ((L((x)^*[ModuleCat.{u + 1} Λ])).mapIso
        (asIso (((projectionMap (ModuleCat.{u + 1} Λ) f).app W).app M)).symm ≪≫
      leftDerivedUpperStarTensorIso _ x _ _)

/-- For a quasi-compact open immersion `j` and a finite ring `Λ`, the extension by zero `j_! B`
of `B ∈ Dctf(U, Λ)` lies in `Dctf(X, Λ)`. -/
theorem constructibleFiniteTor_openImmersionLowerShriek [Finite Λ] {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {B : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hB : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B) :
    constructibleFiniteTor (ModuleCat.{u + 1} Λ) X
      ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B) := by
  obtain ⟨a, b, h⟩ := (exists_constructibleTorAmplitudeIn_iff_constructibleFiniteTor _).2 hB
  exact (exists_constructibleTorAmplitudeIn_iff_constructibleFiniteTor _).1
    ⟨a, b, constructibleTorAmplitudeIn_mapDerivedCategory_openImmersionLowerShriek Λ j a b h⟩

/-- The restriction to `U` of the Verdier dual of `Rx_* A` vanishes when the images of `j` and
`x` are disjoint: `Lj^* RHom(Rx_* A, ω) ≅ RHom(Lj^* Rx_* A, Lj^* ω)` and `Lj^* Rx_* A = 0`. -/
lemma isZero_leftDerivedUpperStar_verdierDual_lowerStar [Finite Λ] {X U P S : Scheme.{u}}
    (a : X ⟶ S) [HasCompactification a] (j : U ⟶ X) [IsOpenImmersion j] (x : P ⟶ X)
    [IsClosedImmersion x] [HasCompactification x]
    (hjx : Disjoint (Set.range j.base) (Set.range x.base))
    (A : DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsZero ((L((j)^*[ModuleCat.{u + 1} Λ])).obj
      ((verdierDual Λ a).obj (op ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A)))) := by
  let := leftDerivedUpperStarMonoidal (ModuleCat.{u + 1} Λ) j
  have := isIso_ihomComparison_leftDerivedUpperStar_of_etale Λ j
    ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A)
  exact (isZero_derivedHom_obj_obj_of_isZero
    (isZero_leftDerivedUpperStar_obj_rightDerivedLowerStar_obj x j hjx.symm A) _).of_iso
    (asIso ((Functor.LaxMonoidal.ihomComparison (L((j)^*[ModuleCat.{u + 1} Λ]))
      ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A)).app _))

/-- The tensor product of the open piece with the dual of the closed piece vanishes:
`j_! B ⊗ 𝔻_X (Rx_* A) = 0`, by the projection formula for `j_!` and
`AlgebraicGeometry.Etale.isZero_leftDerivedUpperStar_verdierDual_lowerStar`. -/
lemma isZero_openImmersionLowerShriek_tensor_verdierDual_lowerStar [Finite Λ]
    {X U P S : Scheme.{u}} (a : X ⟶ S) [HasCompactification a] (j : U ⟶ X) [IsOpenImmersion j]
    (x : P ⟶ X) [IsClosedImmersion x] [HasCompactification x]
    (hjx : Disjoint (Set.range j.base) (Set.range x.base))
    (B : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (A : DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsZero (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj
      ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B)).obj
        ((verdierDual Λ a).obj (op ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A)))) :=
  ((D((j)_!open[ModuleCat.{u + 1} Λ])).map_isZero (isZero_derivedTensor_obj_obj_of_isZero_right _
    (isZero_leftDerivedUpperStar_verdierDual_lowerStar a j x hjx A))).of_iso
    (((derivedOpenImmersionLowerShriekProjectionIso (ModuleCat.{u + 1} Λ) j).app B).app _).symm

end General

section Corners

variable [Finite Λ] {Ω : Type u} [Field Ω] [HasInvertibleExponent Λ (Spec (.of Ω))]
  {X U : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {j : U ⟶ X} [IsOpenImmersion j] [QuasiCompact j] {x : Spec (.of Ω) ⟶ X}
  [IsClosedImmersion x]

/-- No nonzero morphism `T ⟶ L ⊠ 𝔻_X N` if there is no nonzero morphism
`Rp₁_! (Lp₂^* N ⊗ T) ⟶ L`: the Künneth–Verdier isomorphism `L ⊠ 𝔻_X N ≅ RHom(Lp₂^* N, Rp₁^! L)`,
the tensor–hom adjunction and the adjunction `Rp₁_! ⊣ Rp₁^!`. -/
lemma eq_zero_of_externalProduct_verdierDual
    {T : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {L N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hL : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X L)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X N)
    (h : ∀ ψ : (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).obj
        (((derivedTensor (ModuleCat.{u + 1} Λ) _).obj
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj N)).obj T) ⟶ L, ψ = 0)
    (φ : T ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a L ((verdierDual Λ a).obj (op N))) :
    φ = 0 := by
  let e : (T ⟶ (RHom(pullback a a)[ModuleCat.{u + 1} Λ].obj
        (op ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj N))).obj
          ((R(pullback.fst a a)^![Λ]).obj L)) ≃
      ((R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).obj
        (((derivedTensor (ModuleCat.{u + 1} Λ) _).obj
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj N)).obj T) ⟶ L) :=
    ((derivedTensorHomAdjunction _ _).homEquiv _ _).symm.trans
      ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).homEquiv _ _).symm
  have key : φ ≫ (kunnethVerdierIso Λ a a hL hN).hom = 0 :=
    e.injective ((h _).trans (h _).symm)
  rwa [Preadditive.IsIso.comp_right_eq_zero] at key

/-- There is no morphism of degree `-1` from `T` to `Rx_* A ⊠ 𝔻_X N` as soon as
`Lx^* Rp₁_! (Lp₂^* N ⊗ T) = 0`. -/
lemma eq_zero_of_isZero_leftDerivedUpperStar_lowerShriek_tensor
    {A : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {T : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hA : constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ A)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X N)
    (hT : IsZero ((L((x)^*[ModuleCat.{u + 1} Λ])).obj
      ((R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).obj
        (((derivedTensor (ModuleCat.{u + 1} Λ) _).obj
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj N)).obj T))))
    (φ : T ⟶ (externalProduct (ModuleCat.{u + 1} Λ) a a ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A)
        ((verdierDual Λ a).obj (op N)))⟦(-1 : ℤ)⟧) :
    φ = 0 :=
  eq_zero_of_shift_neg_one (fun _ ↦ eq_zero_of_externalProduct_verdierDual
    (constructibleFiniteTor_rightDerivedLowerStar_of_isClosedImmersion Λ a x hA) hN
    (fun _ ↦ eq_zero_of_isZero_leftDerivedUpperStar x
      (isZero_leftDerivedUpperStar_lowerShriek_tensor_shift _ x _ hT) _) _) φ

/-- There is no morphism of degree `-1` from the class `R(𝟙, h)_! Λ_X` of the graph of an
endomorphism `h` fixing `x` to `Rx_* A ⊠ 𝔻_X (j_! B)`. -/
theorem eq_zero_of_lowerShriek_graph_closedPiece (hjx : Disjoint (Set.range j.base)
      (Set.range x.base)) {h : X ⟶ X} (w : 𝟙 X ≫ a = h ≫ a)
    [HasCompactification (pullback.lift (𝟙 X) h w)] (hx : x ≫ h = x)
    {A : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {B : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hA : constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ A)
    (hB : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B)
    (φ : (R(pullback.lift (𝟙 X) h w)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ _) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A)
        ((verdierDual Λ a).obj (op ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B))))⟦(-1 : ℤ)⟧) :
    φ = 0 := by
  refine eq_zero_of_isZero_leftDerivedUpperStar_lowerShriek_tensor hA
    (constructibleFiniteTor_openImmersionLowerShriek j hB) ?_ φ
  have := isIso_projectionMap_of_finite Λ (pullback.lift (𝟙 X) h w)
  refine (isZero_leftDerivedUpperStar_openImmersionLowerShriek j x hjx B).of_iso
    ((L((x)^*[ModuleCat.{u + 1} Λ])).mapIso
      ((R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).mapIso
        (derivedTensorBraidingIso _ _ _ _ ≪≫
          asIso (((projectionMap (ModuleCat.{u + 1} Λ) (pullback.lift (𝟙 X) h w)).app
            (𝟙_ _)).app _) ≪≫
          (R(pullback.lift (𝟙 X) h w)_![ModuleCat.{u + 1} Λ]).mapIso
            (derivedTensorLeftUnitor _ _ _ ≪≫
              ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.lift (𝟙 X) h w)
                (pullback.snd a a) h (pullback.lift_snd _ _ _).symm).app _).symm)) ≪≫
        (rightDerivedLowerShriekCompIsoApp Λ (pullback.lift (𝟙 X) h w) (pullback.fst a a)
          (𝟙 X) (pullback.lift_fst _ _ _) _).symm ≪≫
        (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X).app _) ≪≫
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) x h x hx.symm).app _).symm)

/-- There is no morphism of degree `-1` from `j_! B ⊠ 𝔻_X K` to `Rx_* A ⊠ 𝔻_X (j_! B')`. -/
theorem eq_zero_of_openPiece_closedPiece (hjx : Disjoint (Set.range j.base) (Set.range x.base))
    {A : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {B B' : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hA : constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ A)
    (_hB : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B)
    (hB' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B')
    (_hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    (φ : externalProduct (ModuleCat.{u + 1} Λ) a a ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B)
        ((verdierDual Λ a).obj (op K)) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A)
        ((verdierDual Λ a).obj (op ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B'))))⟦(-1 : ℤ)⟧) :
    φ = 0 :=
  eq_zero_of_isZero_leftDerivedUpperStar_lowerShriek_tensor hA
    (constructibleFiniteTor_openImmersionLowerShriek j hB')
    ((isZero_leftDerivedUpperStar_lowerShriek_tensor (pullback.fst a a) x _
      (isZero_leftDerivedUpperStar_openImmersionLowerShriek j x hjx B)).of_iso
      ((L((x)^*[ModuleCat.{u + 1} Λ])).mapIso ((R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).mapIso
        (((derivedTensor (ModuleCat.{u + 1} Λ) _).obj _).mapIso
            (derivedTensorBraidingIso _ _ _ _) ≪≫
          (derivedTensorAssociator _ _ _ _ _).symm)))) φ

/-- There is no morphism of degree `-1` from `K ⊠ 𝔻_X (Rx_* A)` to `Rx_* A' ⊠ 𝔻_X (j_! B)`. -/
theorem eq_zero_of_closedPiece_closedPiece (hjx : Disjoint (Set.range j.base) (Set.range x.base))
    {A A' : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {B : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (_hA : constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ A)
    (hA' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ A')
    (hB : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B)
    (_hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    (φ : externalProduct (ModuleCat.{u + 1} Λ) a a K
        ((verdierDual Λ a).obj (op ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A))) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A')
        ((verdierDual Λ a).obj (op ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B))))⟦(-1 : ℤ)⟧) :
    φ = 0 :=
  eq_zero_of_isZero_leftDerivedUpperStar_lowerShriek_tensor hA'
    (constructibleFiniteTor_openImmersionLowerShriek j hB)
    ((L((x)^*[ModuleCat.{u + 1} Λ])).map_isZero
      ((R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map_isZero
        ((isZero_derivedTensor_obj_obj_of_isZero_right _
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map_isZero
            (isZero_openImmersionLowerShriek_tensor_verdierDual_lowerStar a j x hjx B A))).of_iso
          ((derivedTensorAssociator _ _ _ _ _).symm ≪≫
            ((derivedTensor (ModuleCat.{u + 1} Λ) _).mapIso
              (derivedTensorBraidingIso _ _ _ _)).app _ ≪≫
            derivedTensorAssociator _ _ _ _ _ ≪≫
            ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj _).mapIso
              (leftDerivedUpperStarTensorIso _ (pullback.snd a a) _ _).symm)))) φ

omit [HasInvertibleExponent Λ (Spec (.of Ω))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [QuasiCompact j] in
/-- The corner `j_! B ⊠ 𝔻_X (Rx_* A)`, supported on `U ×_s {x}`, has no morphism of degree `1`
to `RΔ_* ω_X`. -/
theorem eq_zero_of_openPiece_shift_diagonal [HasCompactification a]
    (hjx : Disjoint (Set.range j.base) (Set.range x.base))
    {A : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {B : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (_hA : constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ A)
    (_hB : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B)
    (φ : (externalProduct (ModuleCat.{u + 1} Λ) a a ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B)
        ((verdierDual Λ a).obj (op ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A))))⟦(1 : ℤ)⟧ ⟶
      (R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) :
    φ = 0 :=
  eq_zero_of_isZero_leftDerivedUpperStar (pullback.diagonal a)
    (((shiftFunctor _ (1 : ℤ)).map_isZero
      ((isZero_openImmersionLowerShriek_tensor_verdierDual_lowerStar a j x hjx B A).of_iso
        (diagonalUpperStarExternalProductIso a _ _))).of_iso
      (((L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).commShiftIso (1 : ℤ)).app _)) φ

end Corners

end AlgebraicGeometry.Etale
