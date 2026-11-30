/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SectionInvariantComp
public import WeilConjectures.CategoryTheory.Adjunction.MateCompConjugate
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoExchangeCompatible

/-!
# Restriction of nested products

Let `x' : Z ⟶ Z₁` and `j : Z₁ ⟶ X` be closed immersions with `x = x' ≫ j`. A class
`c : Λ_{Z₁} ⟶ Rj^! M` and a class `c' : Λ_Z ⟶ Rx'^! Lj^* N` give the *nested product*

`Λ_Z ⟶ Rx'^! Lj^* N ⟶ Rx'^! Rj^!(M ⊗ᴸ N) ≅ Rx^!(M ⊗ᴸ N)`,

through the class tensor map `Lj^* N ⟶ Rj^!(M ⊗ᴸ N)` of `c` (`CategoryTheory.classTensorMap`) and
the composition isomorphism of `R^!`. This file shows that nested products are compatible with
base change along any `e : U ⟶ X`: the exceptional base change of a nested product is the nested
product of the base changes.

## Main statements

- `AlgebraicGeometry.Etale.rightDerivedUpperShriekBaseChangeMap_paste_vert`: the exceptional
  base change of a composite.
- `AlgebraicGeometry.Etale.leftDerivedUpperStar_map_classTensorMap_comp_baseChange`: base change
  of nested products.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance] DerivedCategory.braidedCategory'

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

section Composition

variable {X Y Z X' Y' Z' : Scheme.{u}} {a : X ⟶ Y} {b : Y ⟶ Z} {s : X ⟶ Z} (w : a ≫ b = s)
  {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'} {s' : X' ⟶ Z'} (w' : a' ≫ b' = s')
  {vX : X' ⟶ X} {vY : Y' ⟶ Y} {vZ : Z' ⟶ Z}
  (sqa : IsPullback vX a' a vY) (sqb : IsPullback vY b' b vZ) (sqs : IsPullback vX s' s vZ)
  [HasCompactification a] [HasCompactification b] [HasCompactification s]
  [HasCompactification a'] [HasCompactification b'] [HasCompactification s']
  [QuasiCompact a] [QuasiCompact s] [QuasiCompact s'] [QuasiCompact a'] [QuasiCompact b']

-- the base change maps are unfolded to mates (deep, fast)
set_option maxRecDepth 20000 in
/-- **The exceptional base change of a composite.** For stacked cartesian squares of `a`, `b` and
of `s = a ≫ b`, the exceptional base change of `s` is, through the composition isomorphisms
`Rs^! ≅ Rb^! ⋙ Ra^!` (`AlgebraicGeometry.Etale.rightDerivedUpperShriekIsoCompOfEq`), that of `b`
followed by that of `a`. -/
theorem rightDerivedUpperShriekBaseChangeMap_paste_vert
    (K : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((vX)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) a b s w).inv.app K) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ sqs).app K =
      (rightDerivedUpperShriekBaseChangeMap Λ sqa).app ((R(b)^![Λ]).obj K) ≫
        (R(a')^![Λ]).map ((rightDerivedUpperShriekBaseChangeMap Λ sqb).app K) ≫
        (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) a' b' s' w').inv.app
          ((L((vZ)^*[ModuleCat.{u + 1} Λ])).obj K) := by
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sqa
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sqb
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sqs
  subst w w'
  have hEx := exchangeCompCompatible_of_eq (Λ := Λ) rfl rfl sqa sqb sqs sqs
    (exchangeCompCompatible_of_paste_vert (Λ := Λ) _ _ _)
  have h := Adjunction.mateEquiv_inv_comp_conjugate (rightDerivedUpperShriekAdjunction Λ a)
    (rightDerivedUpperShriekAdjunction Λ b) (rightDerivedUpperShriekAdjunction Λ _)
    (rightDerivedUpperShriekAdjunction Λ a') (rightDerivedUpperShriekAdjunction Λ b')
    (rightDerivedUpperShriekAdjunction Λ _) _ _ _ _ _ hEx K
  have e₁ := Adjunction.conjugateIsoEquiv_comp_hom_eq_rightAdjointUniq_inv
    (rightDerivedUpperShriekAdjunction Λ a) (rightDerivedUpperShriekAdjunction Λ b)
    (rightDerivedUpperShriekAdjunction Λ _) (rightDerivedLowerShriekCompIsoOfEq Λ a b _ rfl)
  have e₂ := Adjunction.conjugateIsoEquiv_comp_hom_eq_rightAdjointUniq_inv
    (rightDerivedUpperShriekAdjunction Λ a') (rightDerivedUpperShriekAdjunction Λ b')
    (rightDerivedUpperShriekAdjunction Λ _) (rightDerivedLowerShriekCompIsoOfEq Λ a' b' _ rfl)
  have hC : ((conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ a).comp
      (rightDerivedUpperShriekAdjunction Λ b)) (rightDerivedUpperShriekAdjunction Λ (a ≫ b)))
        (rightDerivedLowerShriekCompIsoOfEq Λ a b _ rfl)).inv =
      (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) a b _ rfl).hom :=
    congrArg Iso.inv (Iso.ext e₁ : _ = (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) a b _ rfl).symm)
  have hC' : ((conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ a').comp
      (rightDerivedUpperShriekAdjunction Λ b')) (rightDerivedUpperShriekAdjunction Λ (a' ≫ b')))
        (rightDerivedLowerShriekCompIsoOfEq Λ a' b' _ rfl)).inv =
      (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) a' b' _ rfl).hom :=
    congrArg Iso.inv
      (Iso.ext e₂ : _ = (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) a' b' _ rfl).symm)
  rw [hC, hC'] at h
  have h' : (L((vX)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) a b _ rfl).hom.app K) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ sqa).app ((R(b)^![Λ]).obj K) ≫
        (R(a')^![Λ]).map ((rightDerivedUpperShriekBaseChangeMap Λ sqb).app K) =
      (rightDerivedUpperShriekBaseChangeMap Λ sqs).app K ≫
        (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) a' b' _ rfl).hom.app
          ((L((vZ)^*[ModuleCat.{u + 1} Λ])).obj K) := h
  rw [← cancel_mono ((rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) a' b' _ rfl).hom.app _),
    Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app, ← h',
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [Category.comp_id]

end Composition

set_option hygiene false in
/-- The derived category `D(X_ét, Λ)` of étale sheaves of `Λ`-modules on `X`. -/
local notation "𝐃(" X ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))

section TensorMap

variable {V B : Scheme.{u}} (s : B ⟶ V) [HasCompactification s]

/-- The tensor map `Rs^! M ⊗ᴸ Ls^* N ⟶ Rs^!(M ⊗ᴸ N)` is natural in `M`. -/
lemma rightDerivedUpperShriekTensorMap_whiskerRight_naturality {M M' : 𝐃(V)} (k : M ⟶ M')
    (N : 𝐃(V)) :
    (R(s)^![Λ]).map k ▷ (L((s)^*[ModuleCat.{u + 1} Λ])).obj N ≫
        rightDerivedUpperShriekTensorMap s M' N =
      rightDerivedUpperShriekTensorMap s M N ≫ (R(s)^![Λ]).map (k ▷ N) :=
  @Adjunction.projectionTensorMap_naturality_left _ _ _ _ _ _ _ _ _
    (rightDerivedUpperShriekAdjunction Λ s) _ (fun _ _ ↦ inferInstance)
    (projectionMap_app_app_naturality_left s) _ _ k N

/-- The tensor map `Rs^! M ⊗ᴸ Ls^* N ⟶ Rs^!(M ⊗ᴸ N)` is natural in `N`. -/
lemma rightDerivedUpperShriekTensorMap_whiskerLeft_naturality (M : 𝐃(V)) {N N' : 𝐃(V)}
    (g : N ⟶ N') :
    (R(s)^![Λ]).obj M ◁ (L((s)^*[ModuleCat.{u + 1} Λ])).map g ≫
        rightDerivedUpperShriekTensorMap s M N' =
      rightDerivedUpperShriekTensorMap s M N ≫ (R(s)^![Λ]).map (M ◁ g) :=
  @Adjunction.projectionTensorMap_naturality_right _ _ _ _ _ _ _ _ _
    (rightDerivedUpperShriekAdjunction Λ s) _ (fun _ _ ↦ inferInstance)
    (projectionMap_app_app_naturality_right s) M _ _ g

end TensorMap

section Pullback

omit [Finite Λ] in
/-- The tensor comparison of `Lh^*` at `𝟙 ⊗ K` is the left unitor, through
`Lh^* Λ ≅ Λ`. -/
lemma leftDerivedUpperStar_map_leftUnitor_inv_comp_tensorIso_hom {X Y : Scheme.{u}} (h : X ⟶ Y)
    (K : 𝐃(Y)) :
    (L((h)^*[ModuleCat.{u + 1} Λ])).map (λ_ K).inv ≫
        (leftDerivedUpperStarTensorIso _ h (𝟙_ _) K).hom =
      (λ_ _).inv ≫ (leftDerivedUpperStarConstantComplexIso Λ h).inv ▷ _ := by
  let := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ) h
  have := isIso_leftDerivedUpperStarOplaxMonoidal_η (ModuleCat.{u + 1} Λ) h
  have h₁ := Functor.OplaxMonoidal.left_unitality (L((h)^*[ModuleCat.{u + 1} Λ])) K
  have h₂ : Functor.OplaxMonoidal.η (L((h)^*[ModuleCat.{u + 1} Λ])) ≫
      (leftDerivedUpperStarConstantComplexIso Λ h).inv = 𝟙 _ :=
    (leftDerivedUpperStarConstantComplexIso Λ h).hom_inv_id
  rw [h₁]
  dsimp only [constantComplex] at h₂ ⊢
  simp only [Category.assoc, ← comp_whiskerRight, h₂, id_whiskerRight, Category.comp_id]
  rfl

end Pullback

section NestedCup

variable {X Z₁ Z U Z₁U ZU : Scheme.{u}} {j : Z₁ ⟶ X} {x' : Z ⟶ Z₁} {x : Z ⟶ X}
  (hx'j : x' ≫ j = x) {e : U ⟶ X} {jU : Z₁U ⟶ U} {eP : Z₁U ⟶ Z₁} (hP : IsPullback eP jU j e)
  {x'U : ZU ⟶ Z₁U} {eB : ZU ⟶ Z} (hB : IsPullback eB x'U x' eP) {xU : ZU ⟶ U}
  (hxU : x'U ≫ jU = xU) (hBx : IsPullback eB xU x e)
  [HasCompactification j] [HasCompactification x'] [HasCompactification x]
  [HasCompactification jU] [HasCompactification x'U] [HasCompactification xU]
  [QuasiCompact x'] [QuasiCompact x] [QuasiCompact jU] [QuasiCompact x'U] [QuasiCompact xU]

-- the identification `M ⊗ N = ((derivedTensor _ _).obj M).obj N` is deep
set_option maxRecDepth 20000 in
/-- **Base change of nested products.** For closed immersions `x' : Z ⟶ Z₁`, `j : Z₁ ⟶ X` with
`x = x' ≫ j`, a class `c : Λ_{Z₁} ⟶ Rj^! M` and `c' : Λ_Z ⟶ Rx'^! Lj^* N`, the product
`Λ_Z ⟶ Rx'^! Lj^* N ⟶ Rx'^! Rj^!(M ⊗ N) ≅ Rx^!(M ⊗ N)` (through the class tensor map
`CategoryTheory.classTensorMap` of `c`) is compatible with the base change along `e : U ⟶ X`:
pulled back along `eB` and followed by the exceptional base change map, it is the product of the
base changes of `c'` and `c`. -/
theorem leftDerivedUpperStar_map_classTensorMap_comp_baseChange {M N : 𝐃(X)} {M' N' : 𝐃(U)}
    (vM : (L((e)^*[ModuleCat.{u + 1} Λ])).obj M ≅ M')
    (vN : (L((e)^*[ModuleCat.{u + 1} Λ])).obj N ≅ N')
    (c : constantComplex Λ Z₁ ⟶ (R(j)^![Λ]).obj M)
    (c' : constantComplex Λ Z ⟶ (R(x')^![Λ]).obj ((L((j)^*[ModuleCat.{u + 1} Λ])).obj N)) :
    (leftDerivedUpperStarConstantComplexIso Λ eB).inv ≫
        (L((eB)^*[ModuleCat.{u + 1} Λ])).map (c' ≫
          (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N) c N) ≫
          (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) x' j x hx'j).inv.app (M ⊗ N)) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ hBx).app (M ⊗ N) ≫
        (R(xU)^![Λ]).map ((leftDerivedUpperStarTensorIso _ e M N).hom ≫ vM.hom ▷ _ ≫
          M' ◁ vN.hom) =
      ((leftDerivedUpperStarConstantComplexIso Λ eB).inv ≫
          (L((eB)^*[ModuleCat.{u + 1} Λ])).map c' ≫
          (rightDerivedUpperShriekBaseChangeMap Λ hB).app _ ≫
          (R(x'U)^![Λ]).map (((derivedSquareUpperStarIso _ hP.toCommSq).symm.app N).hom ≫
            (L((jU)^*[ModuleCat.{u + 1} Λ])).map vN.hom)) ≫
        (R(x'U)^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap jU M N)
          ((leftDerivedUpperStarConstantComplexIso Λ eP).inv ≫
            (L((eP)^*[ModuleCat.{u + 1} Λ])).map c ≫
            (rightDerivedUpperShriekBaseChangeMap Λ hP).app M ≫ (R(jU)^![Λ]).map vM.hom) N') ≫
        (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) x'U jU xU hxU).inv.app (M' ⊗ N') := by
  have hcomp := rightDerivedUpperShriekBaseChangeMap_paste_vert hx'j hxU
    hB hP hBx (M ⊗ N)
  have hnat := (rightDerivedUpperShriekBaseChangeMap Λ hB).naturality
    (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N) c N)
  have hbc := classTensorMap_baseChange
    (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
    (fun M N ↦ rightDerivedUpperShriekTensorMap jU M N)
    (fun M ↦ (rightDerivedUpperShriekBaseChangeMap Λ hP).app M)
    (fun X Y ↦ (leftDerivedUpperStarTensorIso _ eP X Y).hom)
    (fun X Y ↦ (leftDerivedUpperStarTensorIso _ e X Y).hom)
    (fun N ↦ (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) hP.toCommSq).symm.app N)
    (leftDerivedUpperStarConstantComplexIso Λ eP).inv
    (fun M N ↦ rightDerivedUpperShriekTensorMap_baseChange hP M N)
    (fun X ↦ leftDerivedUpperStar_map_leftUnitor_inv_comp_tensorIso_hom eP X)
    (fun k Y ↦ leftDerivedUpperStarTensorIso_hom_naturality_left eP k Y) c N
  have hCU := (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) x'U jU xU hxU).inv.naturality
    ((leftDerivedUpperStarTensorIso _ e M N).hom ≫ vM.hom ▷ _ ≫ M' ◁ vN.hom)
  have hcore : (L((eP)^*[ModuleCat.{u + 1} Λ])).map
        (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N) c N) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ hP).app (M ⊗ N) ≫
        (R(jU)^![Λ]).map ((leftDerivedUpperStarTensorIso _ e M N).hom ≫ vM.hom ▷ _ ≫
          M' ◁ vN.hom) =
      ((derivedSquareUpperStarIso _ hP.toCommSq).symm.app N).hom ≫
        (L((jU)^*[ModuleCat.{u + 1} Λ])).map vN.hom ≫
        classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap jU M N)
          ((leftDerivedUpperStarConstantComplexIso Λ eP).inv ≫
            (L((eP)^*[ModuleCat.{u + 1} Λ])).map c ≫
            (rightDerivedUpperShriekBaseChangeMap Λ hP).app M ≫ (R(jU)^![Λ]).map vM.hom) N' := by
    have hc := classTensorMap_comp_map _
      (rightDerivedUpperShriekTensorMap_whiskerRight_naturality jU)
      ((leftDerivedUpperStarConstantComplexIso Λ eP).inv ≫
        (L((eP)^*[ModuleCat.{u + 1} Λ])).map c ≫ (rightDerivedUpperShriekBaseChangeMap Λ hP).app M)
      vM.hom ((L((e)^*[ModuleCat.{u + 1} Λ])).obj N)
    simp only [Category.assoc] at hc
    rw [classTensorMap_naturality_right _
        (rightDerivedUpperShriekTensorMap_whiskerLeft_naturality jU), hc,
      Functor.map_comp, Functor.map_comp, reassoc_of% hbc]
    simp only [Category.assoc]
  have hCU' : (R(x'U)^![Λ]).map ((R(jU)^![Λ]).map
        ((leftDerivedUpperStarTensorIso _ e M N).hom ≫ vM.hom ▷ _ ≫ M' ◁ vN.hom)) ≫
        (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) x'U jU xU hxU).inv.app (M' ⊗ N') =
      (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) x'U jU xU hxU).inv.app
          ((L((e)^*[ModuleCat.{u + 1} Λ])).obj (M ⊗ N)) ≫
        (R(xU)^![Λ]).map ((leftDerivedUpperStarTensorIso _ e M N).hom ≫ vM.hom ▷ _ ≫
          M' ◁ vN.hom) := hCU
  simp only [Functor.comp_map] at hnat
  simp only [(L((eB)^*[ModuleCat.{u + 1} Λ])).map_comp, Category.assoc]
  rw [reassoc_of% hcomp, ← hCU', reassoc_of% hnat]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hcore]
  rw [← Category.assoc (((derivedSquareUpperStarIso _ hP.toCommSq).symm.app N).hom),
    Functor.map_comp_assoc]

end NestedCup

end AlgebraicGeometry.Etale
