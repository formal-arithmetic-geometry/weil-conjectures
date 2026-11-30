/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.NestedSectionForgetSupports

/-!
# Nested sections and the composition isomorphisms of the dualizing complexes

Let `g : Q ⟶ B` be smooth of relative dimension `e` with a closed section `t`, `f : P ⟶ Q` smooth
of relative dimension `d`, `x : B ⟶ P` a closed section of `f ≫ g`, and let `j : P_t ⟶ P`,
`f_t : P_t ⟶ B` be the base change of `f` along `t`, with induced section `x' : B ⟶ P_t`. This
file proves that the isomorphism `Rx^! ω_{f ≫ g} ≅ Λ_B` is the product of those of `x'` and of
`t`, through `ω_{f ≫ g} ≅ Lf^* ω_g ⊗ᴸ ω_f`.

## Main statements

- `AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_comp`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance] DerivedCategory.braidedCategory'

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ]
  {B Q P Pt : Scheme.{u}} (d e : ℕ)
  (g : Q ⟶ B) [SmoothOfRelativeDimension e g] [HasCompactification g] [QuasiCompact g]
  (t : B ⟶ Q) [IsClosedImmersion t] (ht : t ≫ g = 𝟙 B)
  (f : P ⟶ Q) [SmoothOfRelativeDimension d f] [HasCompactification f] [QuasiCompact f]
  [HasCompactification (f ≫ g)] [SmoothOfRelativeDimension (d + e) (f ≫ g)]
  [QuasiCompact (f ≫ g)]
  (x : B ⟶ P) [IsClosedImmersion x] (hx : x ≫ f ≫ g = 𝟙 B)
  (j : Pt ⟶ P) (ft : Pt ⟶ B) (sq : IsPullback j ft f t) [IsClosedImmersion j]
  [SmoothOfRelativeDimension d ft] [HasCompactification ft] [QuasiCompact ft]
  (x' : B ⟶ Pt) [IsClosedImmersion x'] (hx' : x' ≫ ft = 𝟙 B) (hx'j : x' ≫ j = x)
  [HasInvertibleExponent Λ P] [HasInvertibleExponent Λ Pt] [HasInvertibleExponent Λ Q]
  [QuasiSeparatedSpace Q]

omit [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] [HasInvertibleExponent Λ P]
  [HasInvertibleExponent Λ Pt] [HasInvertibleExponent Λ Q] [QuasiSeparatedSpace Q] in
/-- The coherence of the composition isomorphisms of the compactly supported direct images around
the nested sections `x = x' ≫ j` of `f ≫ g`, `x'` of `f_t` and `t` of `g`. -/
lemma rightDerivedLowerShriekCompIsoOfEq_nestedSections [HasCompactification (j ≫ f)]
    (U : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIsoOfEq Λ x (f ≫ g) (𝟙 B) hx).hom.app U ≫
      (R(f ≫ g)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekCompIsoOfEq Λ x' j x hx'j).hom.app U) ≫
      (rightDerivedLowerShriekCompIso Λ f g).hom.app
        ((R(j)_![ModuleCat.{u + 1} Λ]).obj ((R(x')_![ModuleCat.{u + 1} Λ]).obj U)) ≫
      (R(g)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekCompIsoOfEq Λ j f (j ≫ f) rfl).inv.app
          ((R(x')_![ModuleCat.{u + 1} Λ]).obj U)) ≫
      (R(g)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekCompIsoOfEq Λ ft t (j ≫ f) sq.w.symm).hom.app
          ((R(x')_![ModuleCat.{u + 1} Λ]).obj U)) ≫
      (rightDerivedLowerShriekCompIsoOfEq Λ t g (𝟙 B) ht).inv.app
        ((R(ft)_![ModuleCat.{u + 1} Λ]).obj ((R(x')_![ModuleCat.{u + 1} Λ]).obj U)) ≫
      (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B).hom.app
        ((R(ft)_![ModuleCat.{u + 1} Λ]).obj ((R(x')_![ModuleCat.{u + 1} Λ]).obj U)) ≫
      (rightDerivedLowerShriekCompIsoOfEq Λ x' ft (𝟙 B) hx').inv.app U = 𝟙 _ := by
  have : HasCompactification (j ≫ f ≫ g) := HasCompactification.of_isClosedImmersion j (f ≫ g)
  have hm : x' ≫ j ≫ f ≫ g = 𝟙 B := by rw [reassoc_of% hx'j, hx]
  have hm' : ft ≫ 𝟙 B = j ≫ f ≫ g := by
    rw [Category.comp_id, ← Category.assoc, sq.w, Category.assoc, ht, Category.comp_id]
  have ha := rightDerivedLowerShriekCompIsoOfEq_assoc_hom_app (Λ := Λ) x' j (f ≫ g)
    (j ≫ f ≫ g) (𝟙 B) x hm rfl hx'j hx U
  have hb := rightDerivedLowerShriekCompIsoOfEq_assoc_hom_app (Λ := Λ) j f g (f ≫ g)
    (j ≫ f ≫ g) (j ≫ f) rfl rfl rfl (Category.assoc _ _ _)
    ((R(x')_![ModuleCat.{u + 1} Λ]).obj U)
  have hc := rightDerivedLowerShriekCompIsoOfEq_assoc_hom_app (Λ := Λ) ft t g (𝟙 B)
    (j ≫ f ≫ g) (j ≫ f) hm' ht sq.w.symm (Category.assoc _ _ _)
    ((R(x')_![ModuleCat.{u + 1} Λ]).obj U)
  have hd := rightDerivedLowerShriekCompIsoOfEq_assoc_hom_app (Λ := Λ) x' ft (𝟙 B)
    (j ≫ f ≫ g) (𝟙 B) (𝟙 B) hm hm' hx' (Category.comp_id _) U
  have hcc (K : DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
      (rightDerivedLowerShriekCompIso Λ f g).hom.app K =
        (rightDerivedLowerShriekCompIsoOfEq Λ f g (f ≫ g) rfl).hom.app K := by
    rw [rightDerivedLowerShriekCompIsoOfEq_hom_app_eq, rightDerivedLowerShriekCongrIso_refl,
      Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  have hu := rightDerivedLowerShriekCompIsoOfEq_id_right_hom_app (Λ := Λ) (𝟙 B) U
  have hi := (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B).hom.naturality
    (X := (R(𝟙 B)_![ModuleCat.{u + 1} Λ]).obj U)
    (Y := (R(ft)_![ModuleCat.{u + 1} Λ]).obj ((R(x')_![ModuleCat.{u + 1} Λ]).obj U))
    ((rightDerivedLowerShriekCompIsoOfEq Λ x' ft (𝟙 B) hx').hom.app U)
  rw [reassoc_of% ha, hcc, ← reassoc_of% hb, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% hc, Iso.hom_inv_id_app_assoc,
    ← reassoc_of% hd]
  rw [reassoc_of% hi, Iso.hom_inv_id_app, Category.comp_id]
  exact hu

omit [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] [SmoothOfRelativeDimension d ft]
  [HasInvertibleExponent Λ Pt] [HasInvertibleExponent Λ Q] in
/-- **Nested sections and the composition isomorphisms.** The isomorphism `Rx^! ω_{f ≫ g} ≅ Λ_B`
of the section `x` of `f ≫ g`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`) is the product
of that of the section `x'` of `f_t` and of the base change along `f` of that of `t`, through
`ω_{f ≫ g} ≅ Lf^* ω_g ⊗ᴸ ω_f`
(`AlgebraicGeometry.Etale.dualizingComplexCompTensorIso`). -/
theorem rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_comp :
    (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (f ≫ g) x hx).inv =
      ((rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ ft x' hx').inv ≫
        (R(x')^![Λ]).map (dualizingComplexBaseChangeIsoOfSmooth Λ sq d).inv ≫
        (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
          (exceptionalBaseChangeClass Λ t f j ft sq
            (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g t ht).inv)
          (dualizingComplex Λ f)) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _) ≫
        (R(x)^![Λ]).map (dualizingComplexCompTensorIso Λ d g f).hom := by
  have : HasCompactification (j ≫ f) := HasCompactification.of_isClosedImmersion j f
  have hC := classTensorMap_exceptionalBaseChangeClass Λ d t f j ft sq (j ≫ f) rfl sq.w.symm
    (dualizingComplex Λ g) (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g t ht).inv
  have S1 : (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (f ≫ g) x hx).inv =
      (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ ft x' hx').inv ≫
        (R(x')^![Λ]).map ((R(ft)^![Λ]).map
          (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g t ht).inv ≫
          (rightDerivedUpperShriekIsoCompOfEq ft t (j ≫ f) sq.w.symm).inv.app
            (dualizingComplex Λ g) ≫
          (rightDerivedUpperShriekIsoCompOfEq j f (j ≫ f) rfl).hom.app (dualizingComplex Λ g) ≫
          (R(j)^![Λ]).map ((rightDerivedUpperShriekCompIsoOfLowerShriek Λ f g
            (rightDerivedLowerShriekCompIso Λ f g)).hom.app (𝟙_ _))) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app (dualizingComplex Λ (f ≫ g)) := by
    set_option maxRecDepth 4000 in
    refine Adjunction.conjugateIsoEquiv_inv_eq_of_nestedSections
      (rightDerivedUpperShriekAdjunction Λ x) (rightDerivedUpperShriekAdjunction Λ (f ≫ g))
      (rightDerivedUpperShriekAdjunction Λ x') (rightDerivedUpperShriekAdjunction Λ ft)
      (rightDerivedUpperShriekAdjunction Λ t) (rightDerivedUpperShriekAdjunction Λ g)
      (rightDerivedUpperShriekAdjunction Λ j) (rightDerivedUpperShriekAdjunction Λ f)
      (rightDerivedUpperShriekAdjunction Λ (j ≫ f)) (rightDerivedUpperShriekAdjunction Λ (𝟙 B))
      (rightDerivedLowerShriekCompIsoOfEq Λ x (f ≫ g) (𝟙 B) hx)
      (rightDerivedLowerShriekCompIsoOfEq Λ x' ft (𝟙 B) hx')
      (rightDerivedLowerShriekCompIsoOfEq Λ t g (𝟙 B) ht)
      (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B)
      (rightDerivedLowerShriekCompIsoOfEq Λ ft t (j ≫ f) sq.w.symm)
      (rightDerivedLowerShriekCompIsoOfEq Λ j f (j ≫ f) rfl)
      (rightDerivedLowerShriekCompIso Λ f g)
      (rightDerivedLowerShriekCompIsoOfEq Λ x' j x hx'j)
      (rightDerivedLowerShriekCompIsoOfEq_nestedSections Λ g t ht f x hx j ft sq x' hx' hx'j)
      (𝟙_ _)
  have hn := (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.naturality
    (dualizingComplexCompTensorIso Λ d g f).hom
  dsimp only [Functor.comp_map] at hn
  rw [S1, Category.assoc, Category.assoc, Category.assoc, ← hn, dualizingComplexCompTensorIso,
    Iso.trans_hom, Iso.trans_hom, asIso_hom, Iso.app_hom]
  simp only [Functor.map_comp, Category.assoc]
  have hC' := congrArg (R(x')^![Λ]).map hC
  simp only [Functor.map_comp] at hC'
  rw [reassoc_of% hC']

end AlgebraicGeometry.Etale
