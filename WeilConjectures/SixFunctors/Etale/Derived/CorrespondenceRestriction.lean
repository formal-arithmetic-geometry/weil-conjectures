/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.FrobeniusCorrespondenceOperator

/-!
# Restriction of cohomological correspondences along equivariant morphisms

Let `G : Y ⟶ X` be a morphism of schemes and let `h : X ⟶ X`, `h' : Y ⟶ Y` be endomorphisms with
`G ≫ h = h' ≫ G`. A morphism `ψ : Lh^* K ⟶ K` of `D(X_ét)` restricts to the morphism
```
ψ_{|Y} : Lh'^* LG^* K ≅ L(G ≫ h)^* K ≅ LG^* Lh^* K --LG^* ψ--> LG^* K
```
of `D(Y_ét)` (`AlgebraicGeometry.Etale.upperStarRestrict`).

## Main results

- `AlgebraicGeometry.Etale.weilDatumIterate_upperStarRestrict`: the iterates of `ψ_{|Y}` are the
  restrictions of the iterates of `ψ`.
- `AlgebraicGeometry.Etale.frobeniusStalkMap_upperStarRestrict`: the stalk of `ψ_{|Y}` at a
  point `ȳ` fixed by `h'` is the stalk of `ψ` at `ȳ ≫ G`, under `L(ȳ ≫ G)^* ≅ Lȳ^* LG^*`.

## Implementation details

The isomorphism `Lh'^* LG^* K ≅ LG^* Lh^* K` does not depend on the morphism representing the
common composite `G ≫ h = h' ≫ G` (`AlgebraicGeometry.Etale.upperStarRestrict_eq`); the proofs
choose the representative that makes the associativity of the composition isomorphisms
(`AlgebraicGeometry.Etale.leftDerivedUpperStarComp_assoc'_app`) apply.
-/

@[expose] public section

universe u' u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open ProEtale (iterateHom iterateHom_succ)

/-- A morphism `G` with `G ≫ h = h' ≫ G` satisfies `G ≫ h^m = h'^m ≫ G` for the iterates. -/
lemma comp_iterateHom_eq_iterateHom_comp {X Y : Scheme.{u}} {h : X ⟶ X} {h' : Y ⟶ Y}
    {G : Y ⟶ X} (hG : G ≫ h = h' ≫ G) (m : ℕ) :
    G ≫ iterateHom h m = iterateHom h' m ≫ G := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterateHom_succ, iterateHom_succ, reassoc_of% hG, ih, Category.assoc]

section Restrict

variable {A : Type u'} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]
  {X Y : Scheme.{u}} {h : X ⟶ X} {h' : Y ⟶ Y} (G : Y ⟶ X)
  {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)}

/-- The *restriction* `ψ_{|Y}` of a morphism `ψ : Lh^* K ⟶ K` along a morphism `G : Y ⟶ X` with
`G ≫ h = h' ≫ G`: the composite
`Lh'^* LG^* K ≅ L(G ≫ h)^* K ≅ LG^* Lh^* K --LG^* ψ--> LG^* K`. -/
noncomputable def upperStarRestrict (hG : G ≫ h = h' ≫ G) (ψ : L((h)^*[A]).obj K ⟶ K) :
    L((h')^*[A]).obj (L((G)^*[A]).obj K) ⟶ L((G)^*[A]).obj K :=
  (leftDerivedUpperStarComp A h' G (G ≫ h) hG).inv.app K ≫
    (leftDerivedUpperStarComp A G h).hom.app K ≫ L((G)^*[A]).map ψ

/-- The restriction `ψ_{|Y}` may be computed through any morphism `c` representing the composite
`G ≫ h = h' ≫ G`. -/
lemma upperStarRestrict_eq (hG : G ≫ h = h' ≫ G) (ψ : L((h)^*[A]).obj K ⟶ K) (c : Y ⟶ X)
    (hc : c = G ≫ h) (hc' : c = h' ≫ G) :
    upperStarRestrict G hG ψ =
      (leftDerivedUpperStarComp A h' G c hc').inv.app K ≫
        (leftDerivedUpperStarComp A G h c hc).hom.app K ≫ L((G)^*[A]).map ψ := by
  subst hc
  rfl

/-- The restriction of the identification `L(𝟙 X)^* K ≅ K` is the identification
`L(𝟙 Y)^* LG^* K ≅ LG^* K`. -/
lemma upperStarRestrict_leftDerivedUpperStarId (hG : G ≫ 𝟙 X = 𝟙 Y ≫ G) :
    upperStarRestrict G hG ((leftDerivedUpperStarId A X).hom.app K) =
      (leftDerivedUpperStarId A Y).hom.app (L((G)^*[A]).obj K) := by
  rw [upperStarRestrict_eq G hG _ G (Category.comp_id G).symm (Category.id_comp G).symm,
    leftDerivedUpperStarComp_id_right_hom_app, Category.comp_id,
    ← cancel_epi ((leftDerivedUpperStarComp A (𝟙 Y) G G (Category.id_comp G).symm).hom.app K),
    Iso.hom_inv_id_app, leftDerivedUpperStarComp_id_left_hom_app]

/-- The restriction of the iterate `ψ_m : L(h^m)^* K ⟶ K` along `G` is the iterate of the
restriction `ψ_{|Y}`. -/
theorem weilDatumIterate_upperStarRestrict (hG : G ≫ h = h' ≫ G) (ψ : L((h)^*[A]).obj K ⟶ K)
    (m : ℕ) :
    weilDatumIterate (upperStarRestrict G hG ψ) m =
      upperStarRestrict G (comp_iterateHom_eq_iterateHom_comp hG m) (weilDatumIterate ψ m) := by
  induction m with
  | zero =>
    exact (upperStarRestrict_leftDerivedUpperStarId G _).symm
  | succ m ih =>
    have hT1 : G ≫ iterateHom h (m + 1) = (G ≫ h) ≫ iterateHom h m := by
      rw [iterateHom_succ, Category.assoc]
    have hT3 : G ≫ iterateHom h (m + 1) = iterateHom h' (m + 1) ≫ G :=
      comp_iterateHom_eq_iterateHom_comp hG (m + 1)
    have s1 := leftDerivedUpperStarComp_assoc'_app A G h (iterateHom h m) (G ≫ h)
      (iterateHom h (m + 1)) _ rfl (iterateHom_succ h m) hT1 K
    have s2 := leftDerivedUpperStarComp_assoc'_app A h' G (iterateHom h m) (G ≫ h)
      (G ≫ iterateHom h m) _ hG rfl hT1 K
    have s3 := leftDerivedUpperStarComp_assoc'_app A h' (iterateHom h' m) G
      (iterateHom h' (m + 1)) (G ≫ iterateHom h m) _ (iterateHom_succ h' m)
      (comp_iterateHom_eq_iterateHom_comp hG m) hT3 K
    have key :
        (leftDerivedUpperStarComp A h' (iterateHom h' m) _ (iterateHom_succ h' m)).hom.app
            (L((G)^*[A]).obj K) ≫
          L((h')^*[A]).map ((leftDerivedUpperStarComp A (iterateHom h' m) G (G ≫ iterateHom h m)
            (comp_iterateHom_eq_iterateHom_comp hG m)).inv.app K) ≫
          L((h')^*[A]).map ((leftDerivedUpperStarComp A G (iterateHom h m)).hom.app K) ≫
          (leftDerivedUpperStarComp A h' G (G ≫ h) hG).inv.app
            (L((iterateHom h m)^*[A]).obj K) ≫
          (leftDerivedUpperStarComp A G h).hom.app (L((iterateHom h m)^*[A]).obj K) =
        (leftDerivedUpperStarComp A (iterateHom h' (m + 1)) G (G ≫ iterateHom h (m + 1))
            hT3).inv.app K ≫
          (leftDerivedUpperStarComp A G (iterateHom h (m + 1))).hom.app K ≫
          L((G)^*[A]).map ((leftDerivedUpperStarComp A h (iterateHom h m) _
            (iterateHom_succ h m)).hom.app K) := by
      rw [← cancel_epi ((leftDerivedUpperStarComp A (iterateHom h' (m + 1)) G
          (G ≫ iterateHom h (m + 1)) hT3).hom.app K), Iso.hom_inv_id_app_assoc, s1,
        ← reassoc_of% s3, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% s2, Iso.hom_inv_id_app_assoc]
    rw [weilDatumIterate_succ, ih, weilDatumIterate_succ]
    simp only [upperStarRestrict, Functor.map_comp, Category.assoc]
    have n1 := (leftDerivedUpperStarComp A h' G (G ≫ h) hG).inv.naturality (weilDatumIterate ψ m)
    have n2 := (leftDerivedUpperStarComp A G h).hom.naturality (weilDatumIterate ψ m)
    simp only [Functor.comp_map] at n1 n2
    rw [reassoc_of% n1, reassoc_of% n2]
    simp only [← Category.assoc] at key ⊢
    rw [key]

end Restrict

section Stalk

variable {Λ : Type (u + 1)} [CommRing Λ] {X Y s : Scheme.{u}} {h : X ⟶ X}
  {h' : Y ⟶ Y} (G : Y ⟶ X)
  {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- The stalk of the restriction `ψ_{|Y}` at a point `ȳ` fixed by `h'` is the stalk of `ψ` at the
point `ȳ ≫ G` fixed by `h`, under the identification `L(ȳ ≫ G)^* K ≅ Lȳ^* LG^* K`. -/
theorem frobeniusStalkMap_upperStarRestrict (hG : G ≫ h = h' ≫ G)
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) {y : s ⟶ Y} (hy : y ≫ h' = y)
    (hx : (y ≫ G) ≫ h = y ≫ G) :
    frobeniusStalkMap hy (upperStarRestrict G hG ψ) =
      (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) s).map
          ((leftDerivedUpperStarComp _ y G).inv.app K) ≫
        frobeniusStalkMap hx ψ ≫
          (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) s).map
            ((leftDerivedUpperStarComp _ y G).hom.app K) := by
  have t1 := leftDerivedUpperStarComp_assoc'_app (ModuleCat.{u + 1} Λ) y G h (y ≫ G) (G ≫ h)
    (y ≫ G) rfl rfl hx.symm K
  have t2 := leftDerivedUpperStarComp_assoc'_app (ModuleCat.{u + 1} Λ) y h' G y (G ≫ h)
    (y ≫ G) hy.symm hG rfl K
  have key : (leftDerivedUpperStarComp _ y h' y hy.symm).hom.app (L((G)^*[_]).obj K) ≫
      L((y)^*[ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarComp _ h' G (G ≫ h) hG).inv.app K) ≫
      L((y)^*[ModuleCat.{u + 1} Λ]).map ((leftDerivedUpperStarComp _ G h).hom.app K) =
        (leftDerivedUpperStarComp _ y G).inv.app K ≫
          (leftDerivedUpperStarComp _ (y ≫ G) h (y ≫ G) hx.symm).hom.app K ≫
            (leftDerivedUpperStarComp _ y G).hom.app (L((h)^*[_]).obj K) := by
    rw [← cancel_epi ((leftDerivedUpperStarComp _ y G).hom.app K), Iso.hom_inv_id_app_assoc,
      ← reassoc_of% t2, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, t1]
  simp only [frobeniusStalkMap, upperStarRestrict, ← Functor.map_comp]
  congr 1
  have n := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) y G).hom.naturality ψ
  simp only [Functor.comp_map] at n
  simp only [Functor.map_comp, Category.assoc, n]
  simp only [← Category.assoc] at key ⊢
  rw [key]

end Stalk

end AlgebraicGeometry.Etale
