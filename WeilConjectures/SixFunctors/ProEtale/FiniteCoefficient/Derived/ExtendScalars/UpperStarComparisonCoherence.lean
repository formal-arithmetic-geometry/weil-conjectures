/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ConjugateOfNatIsoRight
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.CounitFac
public import WeilConjectures.Mathlib.CategoryTheory.Adjunction.Unique
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerived
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStar
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.ComparisonUpperStar
public import WeilConjectures.SixFunctors.ProEtale.ScalarExtensionCoherence

/-!
# Derived scalar extension, derived pullback and the comparison pullback

For a morphism `g : Z ⟶ Y`, the three commutations of derived extension of scalars
`Ψ = - ⊗ᴸ_R S`, the derived pullbacks `Lg^*` and the comparison pullbacks `ν^*` with each other
are coherent: the two composites
`Lg^* ν^* Ψ ≅ Lg^* Ψ ν^* ≅ Ψ Lg^* ν^* ≅ Ψ ν^* Lg^*` and
`Lg^* ν^* Ψ ≅ ν^* Lg^* Ψ ≅ ν^* Ψ Lg^* ≅ Ψ ν^* Lg^*` agree
(`AlgebraicGeometry.ProEtale.leftDerivedUpperStarExtendScalarsIso_comparisonUpperStar`).

The underived cube of sheaf functors commutes since all six faces are conjugate to identities
of right adjoints
(`AlgebraicGeometry.ProEtale.sheafExtendScalarsCompComparisonUpperStarIso_upperStar`). Each
derived commutation is compatible with the counits of the left derived functors and the target
`Lg^* ⋙ Ψ ⋙ ν^*` is a left derived functor, so the derived cube follows from the underived one
by a diagram chase.
-/

@[expose] public section

universe u' u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace CategoryTheory

section Cube

variable {H₁ H₂ H₃ H₄ H₅ H₆ H₇ H₈ : Type*} [Category* H₁] [Category* H₂] [Category* H₃]
  [Category* H₄] [Category* H₅] [Category* H₆] [Category* H₇] [Category* H₈]
  {E₁ : H₁ ⥤ H₂} {E₃ : H₃ ⥤ H₄} {E₅ : H₅ ⥤ H₆} {E₇ : H₇ ⥤ H₈}
  {n₁ : H₁ ⥤ H₃} {n₂ : H₂ ⥤ H₄} {n₅ : H₅ ⥤ H₇} {n₆ : H₆ ⥤ H₈}
  {g₁ : H₁ ⥤ H₅} {g₂ : H₂ ⥤ H₆} {g₃ : H₃ ⥤ H₇} {g₄ : H₄ ⥤ H₈}

/-- A commutative cube of natural transformations between additive functors induces a
commutative cube on homotopy categories. -/
private lemma mapHomotopyCategory_cube_aux {ι : Type*} {c : ComplexShape ι} [Preadditive H₁]
    [Preadditive H₂] [Preadditive H₃] [Preadditive H₄] [Preadditive H₅] [Preadditive H₆]
    [Preadditive H₇] [Preadditive H₈] [E₁.Additive] [E₃.Additive] [E₅.Additive] [E₇.Additive]
    [n₁.Additive] [n₂.Additive] [n₅.Additive] [n₆.Additive] [g₁.Additive] [g₂.Additive]
    [g₃.Additive] [g₄.Additive]
    (sY : E₁ ⋙ n₂ ⟶ n₁ ⋙ E₃) (sZ : E₅ ⋙ n₆ ⟶ n₅ ⋙ E₇) (sp : E₃ ⋙ g₄ ⟶ g₃ ⋙ E₇)
    (se : E₁ ⋙ g₂ ⟶ g₁ ⋙ E₅) (tR : n₁ ⋙ g₃ ⟶ g₁ ⋙ n₅) (tS : n₂ ⋙ g₄ ⟶ g₂ ⋙ n₆)
    (h : ∀ F, g₄.map (sY.app F) ≫ sp.app (n₁.obj F) ≫ E₇.map (tR.app F) =
      tS.app (E₁.obj F) ≫ n₆.map (se.app F) ≫ sZ.app (g₁.obj F))
    (sY' : E₁.mapHomotopyCategory c ⋙ n₂.mapHomotopyCategory c ⟶
      n₁.mapHomotopyCategory c ⋙ E₃.mapHomotopyCategory c)
    (sZ' : E₅.mapHomotopyCategory c ⋙ n₆.mapHomotopyCategory c ⟶
      n₅.mapHomotopyCategory c ⋙ E₇.mapHomotopyCategory c)
    (sp' : E₃.mapHomotopyCategory c ⋙ g₄.mapHomotopyCategory c ⟶
      g₃.mapHomotopyCategory c ⋙ E₇.mapHomotopyCategory c)
    (se' : E₁.mapHomotopyCategory c ⋙ g₂.mapHomotopyCategory c ⟶
      g₁.mapHomotopyCategory c ⋙ E₅.mapHomotopyCategory c)
    (tR' : n₁.mapHomotopyCategory c ⋙ g₃.mapHomotopyCategory c ⟶
      g₁.mapHomotopyCategory c ⋙ n₅.mapHomotopyCategory c)
    (tS' : n₂.mapHomotopyCategory c ⋙ g₄.mapHomotopyCategory c ⟶
      g₂.mapHomotopyCategory c ⋙ n₆.mapHomotopyCategory c)
    (hsY : ∀ C, sY'.app ((HomotopyCategory.quotient H₁ c).obj C) =
      (HomotopyCategory.quotient H₄ c).map ((NatTrans.mapHomologicalComplex sY c).app C))
    (hsZ : ∀ C, sZ'.app ((HomotopyCategory.quotient H₅ c).obj C) =
      (HomotopyCategory.quotient H₈ c).map ((NatTrans.mapHomologicalComplex sZ c).app C))
    (hsp : ∀ C, sp'.app ((HomotopyCategory.quotient H₃ c).obj C) =
      (HomotopyCategory.quotient H₈ c).map ((NatTrans.mapHomologicalComplex sp c).app C))
    (hse : ∀ C, se'.app ((HomotopyCategory.quotient H₁ c).obj C) =
      (HomotopyCategory.quotient H₆ c).map ((NatTrans.mapHomologicalComplex se c).app C))
    (htR : ∀ C, tR'.app ((HomotopyCategory.quotient H₁ c).obj C) =
      (HomotopyCategory.quotient H₇ c).map ((NatTrans.mapHomologicalComplex tR c).app C))
    (htS : ∀ C, tS'.app ((HomotopyCategory.quotient H₂ c).obj C) =
      (HomotopyCategory.quotient H₈ c).map ((NatTrans.mapHomologicalComplex tS c).app C))
    (K : HomotopyCategory H₁ c) :
    (g₄.mapHomotopyCategory c).map (sY'.app K) ≫ sp'.app ((n₁.mapHomotopyCategory c).obj K) ≫
        (E₇.mapHomotopyCategory c).map (tR'.app K) =
      tS'.app ((E₁.mapHomotopyCategory c).obj K) ≫
        (n₆.mapHomotopyCategory c).map (se'.app K) ≫
        sZ'.app ((g₁.mapHomotopyCategory c).obj K) := by
  obtain ⟨C, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  rw [hsY, htR, hse]
  erw [hsp ((n₁.mapHomologicalComplex c).obj C), htS ((E₁.mapHomologicalComplex c).obj C),
    hsZ ((g₁.mapHomologicalComplex c).obj C)]
  simp only [Functor.mapHomotopyCategory_map, ← Functor.map_comp]
  congr 1
  ext n : 2
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapHomologicalComplex_map_f]
  exact h (C.X n)

variable {D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ : Type*} [Category* D₁] [Category* D₂] [Category* D₃]
  [Category* D₄] [Category* D₅] [Category* D₆] [Category* D₇] [Category* D₈]
  {Q₁ : H₁ ⥤ D₁} {Q₂ : H₂ ⥤ D₂} {Q₃ : H₃ ⥤ D₃} {Q₄ : H₄ ⥤ D₄} {Q₅ : H₅ ⥤ D₅} {Q₆ : H₆ ⥤ D₆}
  {Q₇ : H₇ ⥤ D₇} {Q₈ : H₈ ⥤ D₈}
  {LE₁ : D₁ ⥤ D₂} {LE₃ : D₃ ⥤ D₄} {LE₅ : D₅ ⥤ D₆} {LE₇ : D₇ ⥤ D₈}
  {Ln₁ : D₁ ⥤ D₃} {Ln₂ : D₂ ⥤ D₄} {Ln₅ : D₅ ⥤ D₇} {Ln₆ : D₆ ⥤ D₈}
  {Lg₁ : D₁ ⥤ D₅} {Lg₂ : D₂ ⥤ D₆} {Lg₃ : D₃ ⥤ D₇} {Lg₄ : D₄ ⥤ D₈}

/-- The diagram chase behind
`AlgebraicGeometry.ProEtale.leftDerivedUpperStarExtendScalarsIso_comparisonUpperStar`, stated
for arbitrary categories, functors and natural transformations: a cube of left derived functors
`L…` (with counits `κ…`) and of 2-cells between them, each compatible with the counits and a
2-cell of underived functors, commutes if the cube of underived 2-cells commutes. -/
private lemma leftDerived_cube_aux
    (κE₁ : Q₁ ⋙ LE₁ ⟶ E₁ ⋙ Q₂) (κE₃ : Q₃ ⋙ LE₃ ⟶ E₃ ⋙ Q₄) (κE₅ : Q₅ ⋙ LE₅ ⟶ E₅ ⋙ Q₆)
    (κE₇ : Q₇ ⋙ LE₇ ⟶ E₇ ⋙ Q₈) (κn₁ : Q₁ ⋙ Ln₁ ⟶ n₁ ⋙ Q₃) (κn₂ : Q₂ ⋙ Ln₂ ⟶ n₂ ⋙ Q₄)
    (κn₅ : Q₅ ⋙ Ln₅ ⟶ n₅ ⋙ Q₇) (κn₆ : Q₆ ⋙ Ln₆ ⟶ n₆ ⋙ Q₈) (κg₁ : Q₁ ⋙ Lg₁ ⟶ g₁ ⋙ Q₅)
    (κg₂ : Q₂ ⋙ Lg₂ ⟶ g₂ ⋙ Q₆) (κg₃ : Q₃ ⋙ Lg₃ ⟶ g₃ ⋙ Q₇) (κg₄ : Q₄ ⋙ Lg₄ ⟶ g₄ ⋙ Q₈)
    (cY : LE₁ ⋙ Ln₂ ⟶ Ln₁ ⋙ LE₃) (cZ : LE₅ ⋙ Ln₆ ≅ Ln₅ ⋙ LE₇) (ap : LE₃ ⋙ Lg₄ ⟶ Lg₃ ⋙ LE₇)
    (ae : LE₁ ⋙ Lg₂ ⟶ Lg₁ ⋙ LE₅) (bR : Ln₁ ⋙ Lg₃ ⟶ Lg₁ ⋙ Ln₅) (bS : Ln₂ ⋙ Lg₄ ⟶ Lg₂ ⋙ Ln₆)
    (sY : E₁ ⋙ n₂ ⟶ n₁ ⋙ E₃) (sZ : E₅ ⋙ n₆ ≅ n₅ ⋙ E₇) (sp : E₃ ⋙ g₄ ⟶ g₃ ⋙ E₇)
    (se : E₁ ⋙ g₂ ⟶ g₁ ⋙ E₅) (tR : n₁ ⋙ g₃ ⟶ g₁ ⋙ n₅) (tS : n₂ ⋙ g₄ ⟶ g₂ ⋙ n₆)
    (cYs : Q₁ ⋙ LE₁ ⋙ Ln₂ ⟶ E₁ ⋙ n₂ ⋙ Q₄)
    (hcYs : cYs = (Functor.whiskerRight κE₁ Ln₂ ≫ Functor.whiskerLeft E₁ κn₂ :
      Q₁ ⋙ LE₁ ⋙ Ln₂ ⟶ E₁ ⋙ n₂ ⋙ Q₄))
    (cYt : Q₁ ⋙ Ln₁ ⋙ LE₃ ⟶ n₁ ⋙ E₃ ⋙ Q₄)
    (hcYt : cYt = (Functor.whiskerRight κn₁ LE₃ ≫ Functor.whiskerLeft n₁ κE₃ :
      Q₁ ⋙ Ln₁ ⋙ LE₃ ⟶ n₁ ⋙ E₃ ⋙ Q₄))
    (hY : ∀ K, cY.app (Q₁.obj K) ≫ cYt.app K = cYs.app K ≫ Q₄.map (sY.app K))
    (cZs : Q₅ ⋙ LE₅ ⋙ Ln₆ ⟶ E₅ ⋙ n₆ ⋙ Q₈)
    (hcZs : cZs = (Functor.whiskerRight κE₅ Ln₆ ≫ Functor.whiskerLeft E₅ κn₆ :
      Q₅ ⋙ LE₅ ⋙ Ln₆ ⟶ E₅ ⋙ n₆ ⋙ Q₈))
    (cZt : Q₅ ⋙ Ln₅ ⋙ LE₇ ⟶ n₅ ⋙ E₇ ⋙ Q₈)
    (hcZt : cZt = (Functor.whiskerRight κn₅ LE₇ ≫ Functor.whiskerLeft n₅ κE₇ :
      Q₅ ⋙ Ln₅ ⋙ LE₇ ⟶ n₅ ⋙ E₇ ⋙ Q₈))
    (hZ : ∀ K, cZ.hom.app (Q₅.obj K) ≫ cZt.app K = cZs.app K ≫ Q₈.map (sZ.hom.app K))
    (cps : Q₃ ⋙ LE₃ ⋙ Lg₄ ⟶ E₃ ⋙ g₄ ⋙ Q₈)
    (hcps : cps = (Functor.whiskerRight κE₃ Lg₄ ≫ Functor.whiskerLeft E₃ κg₄ :
      Q₃ ⋙ LE₃ ⋙ Lg₄ ⟶ E₃ ⋙ g₄ ⋙ Q₈))
    (cpt : Q₃ ⋙ Lg₃ ⋙ LE₇ ⟶ g₃ ⋙ E₇ ⋙ Q₈)
    (hcpt : cpt = (Functor.whiskerRight κg₃ LE₇ ≫ Functor.whiskerLeft g₃ κE₇ :
      Q₃ ⋙ Lg₃ ⋙ LE₇ ⟶ g₃ ⋙ E₇ ⋙ Q₈))
    (hp : ∀ K, ap.app (Q₃.obj K) ≫ cpt.app K = cps.app K ≫ Q₈.map (sp.app K))
    (ces : Q₁ ⋙ LE₁ ⋙ Lg₂ ⟶ E₁ ⋙ g₂ ⋙ Q₆)
    (hces : ces = (Functor.whiskerRight κE₁ Lg₂ ≫ Functor.whiskerLeft E₁ κg₂ :
      Q₁ ⋙ LE₁ ⋙ Lg₂ ⟶ E₁ ⋙ g₂ ⋙ Q₆))
    (cet : Q₁ ⋙ Lg₁ ⋙ LE₅ ⟶ g₁ ⋙ E₅ ⋙ Q₆)
    (hcet : cet = (Functor.whiskerRight κg₁ LE₅ ≫ Functor.whiskerLeft g₁ κE₅ :
      Q₁ ⋙ Lg₁ ⋙ LE₅ ⟶ g₁ ⋙ E₅ ⋙ Q₆))
    (he : ∀ K, ae.app (Q₁.obj K) ≫ cet.app K = ces.app K ≫ Q₆.map (se.app K))
    (hR : ∀ K, bR.app (Q₁.obj K) ≫ Ln₅.map (κg₁.app K) ≫ κn₅.app (g₁.obj K) =
      Lg₃.map (κn₁.app K) ≫ κg₃.app (n₁.obj K) ≫ Q₇.map (tR.app K))
    (hS : ∀ K, bS.app (Q₂.obj K) ≫ Ln₆.map (κg₂.app K) ≫ κn₆.app (g₂.obj K) =
      Lg₄.map (κn₂.app K) ≫ κg₄.app (n₂.obj K) ≫ Q₈.map (tS.app K))
    (hH : ∀ K, g₄.map (sY.app K) ≫ sp.app (n₁.obj K) ≫ E₇.map (tR.app K) =
      tS.app (E₁.obj K) ≫ n₆.map (se.app K) ≫ sZ.hom.app (g₁.obj K))
    (W : MorphismProperty H₁) [Q₁.IsLocalization W]
    (κT : Q₁ ⋙ Lg₁ ⋙ LE₅ ⋙ Ln₆ ⟶ g₁ ⋙ E₅ ⋙ n₆ ⋙ Q₈)
    (hκT : κT = (Functor.whiskerRight cet Ln₆ ≫ Functor.whiskerLeft (g₁ ⋙ E₅) κn₆ :
      Q₁ ⋙ Lg₁ ⋙ LE₅ ⋙ Ln₆ ⟶ g₁ ⋙ E₅ ⋙ n₆ ⋙ Q₈))
    [(Lg₁ ⋙ LE₅ ⋙ Ln₆).IsLeftDerivedFunctor κT W] (K : D₁) :
    Lg₄.map (cY.app K) ≫ ap.app (Ln₁.obj K) ≫ LE₇.map (bR.app K) =
      bS.app (LE₁.obj K) ≫ Ln₆.map (ae.app K) ≫ cZ.hom.app (Lg₁.obj K) := by
  let γ₁ : LE₁ ⋙ Ln₂ ⋙ Lg₄ ⟶ Lg₁ ⋙ LE₅ ⋙ Ln₆ :=
    Functor.whiskerRight cY Lg₄ ≫ Functor.whiskerLeft Ln₁ ap ≫ Functor.whiskerRight bR LE₇ ≫
      Functor.whiskerLeft Lg₁ cZ.inv
  let γ₂ : LE₁ ⋙ Ln₂ ⋙ Lg₄ ⟶ Lg₁ ⋙ LE₅ ⋙ Ln₆ :=
    Functor.whiskerLeft LE₁ bS ≫ Functor.whiskerRight ae Ln₆
  subst hcYs hcYt hcZs hcZt hcps hcpt hces hcet
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.assoc] at hY hZ hp he
  have key : γ₁ = γ₂ := by
    apply Functor.leftDerived_ext (LF := Lg₁ ⋙ LE₅ ⋙ Ln₆) (α := κT) (W := W)
    ext K
    simp only [γ₁, γ₂, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.assoc, hκT, Functor.map_comp, Functor.comp_obj]
    have hZ' : cZ.inv.app (Q₅.obj (g₁.obj K)) ≫ Ln₆.map (κE₅.app (g₁.obj K)) ≫
        κn₆.app (E₅.obj (g₁.obj K)) = LE₇.map (κn₅.app (g₁.obj K)) ≫
          κE₇.app (n₅.obj (g₁.obj K)) ≫ Q₈.map (sZ.inv.app (g₁.obj K)) := by
      rw [← cancel_epi (cZ.hom.app _), Iso.hom_inv_id_app_assoc, reassoc_of% (hZ (g₁.obj K)),
        ← Q₈.map_comp, Iso.hom_inv_id_app]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    have h₁ := cZ.inv.naturality (κg₁.app K)
    have h₃ := congrArg LE₇.map (hR K)
    have h₄ := κE₇.naturality (tR.app K)
    have h₅ := ap.naturality (κn₁.app K)
    have h₇ := congrArg Lg₄.map (hY K)
    have h₈ := κg₄.naturality (sY.app K)
    have h₉ := congrArg Ln₆.map (he K)
    have h₁₀ := κn₆.naturality (se.app K)
    have h₁₁ := bS.naturality (κE₁.app K)
    have hH' := congrArg Q₈.map (hH K)
    simp only [Functor.comp_map, Functor.comp_obj, Functor.map_comp]
      at h₁ h₃ h₄ h₅ h₇ h₈ h₉ h₁₀ h₁₁ hH'
    rw [← reassoc_of% h₁, hZ', reassoc_of% h₃, reassoc_of% h₄, ← reassoc_of% h₅,
      reassoc_of% (hp (n₁.obj K)), reassoc_of% h₇, reassoc_of% h₈, reassoc_of% h₉,
      h₁₀, ← reassoc_of% h₁₁, reassoc_of% (hS (E₁.obj K)), reassoc_of% hH',
      ← Q₈.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have := NatTrans.congr_app key K
  simp only [γ₁, γ₂, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at this
  rw [← Category.assoc, ← Category.assoc, ← Iso.app_inv, Iso.comp_inv_eq] at this
  simpa using this

end Cube

end CategoryTheory

namespace AlgebraicGeometry.ProEtale

section ComparisonUpperStar

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- The isomorphism `g^*_{proét} ∘ ν_Y^* ≅ ν_Z^* ∘ g^*_{ét}` of
`AlgebraicGeometry.ProEtale.comparisonUpperStarUpperStarIso`, on homotopy categories. -/
noncomputable def mapHomotopyCategoryComparisonUpperStarUpperStarIso :
    (ν^*(Y)[A]).mapHomotopyCategory (.up ℤ) ⋙ (ProEtale.upperStar A g).mapHomotopyCategory (.up ℤ) ≅
      (Etale.upperStar A g).mapHomotopyCategory (.up ℤ) ⋙
        (ν^*(Z)[A]).mapHomotopyCategory (.up ℤ) :=
  Functor.mapHomotopyCategoryCompIso (Iso.refl _) _ ≪≫
    { hom := NatTrans.mapHomotopyCategory (comparisonUpperStarUpperStarIso A g).hom (.up ℤ)
      inv := NatTrans.mapHomotopyCategory (comparisonUpperStarUpperStarIso A g).inv (.up ℤ)
      hom_inv_id := by simp [← NatTrans.mapHomotopyCategory_comp]
      inv_hom_id := by simp [← NatTrans.mapHomotopyCategory_comp] } ≪≫
    (Functor.mapHomotopyCategoryCompIso (Iso.refl _) _).symm

/-- The isomorphism `derivedComparisonUpperStarUpperStarIso` is compatible with the counits: it
is induced by `g^*_{proét} ∘ ν_Y^* ≅ ν_Z^* ∘ g^*_{ét}`. -/
@[reassoc]
lemma derivedComparisonUpperStarUpperStarIso_hom_app_comp_counit
    (K : HomotopyCategory (Sheaf Y.smallEtaleTopology A) (.up ℤ)) :
    (derivedComparisonUpperStarUpperStarIso A g).hom.app (DerivedCategory.Qh.obj K) ≫
        (D(ν^*(Z)[A])).map ((Etale.upperStar A g).leftDerivedFunctorCounit.app K) ≫
        (ν^*(Z)[A]).mapDerivedCategoryFactorsh.hom.app
          (((Etale.upperStar A g).mapHomotopyCategory (.up ℤ)).obj K) =
      (L(ProEtale.upperStar A g)).map ((ν^*(Y)[A]).mapDerivedCategoryFactorsh.hom.app K) ≫
        (ProEtale.upperStar A g).leftDerivedFunctorCounit.app
          (((ν^*(Y)[A]).mapHomotopyCategory (.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map
          ((mapHomotopyCategoryComparisonUpperStarUpperStarIso A g).hom.app K) := by
  have h₁ := (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory A g).hom.naturality
    ((ν^*(Y)[A]).mapDerivedCategoryFactorsh.hom.app K)
  have h₂ := Functor.mapDerivedCategoryCompIso_fach (Etale.upperStar A g) (ν^*(Z)[A]) K
  simp only [derivedComparisonUpperStarUpperStarIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, Etale.leftDerivedUpperStarIsoMapDerivedCategory,
    Functor.leftDerivedFunctorIsoMapDerivedCategory_inv_app_comp_counit]
  have h₂' : ((Etale.upperStar A g).mapDerivedCategoryCompIso ν^*(Z)[A]).inv.app
        (DerivedCategory.Qh.obj K) ≫
      D(ν^*(Z)[A]).map ((Etale.upperStar A g).mapDerivedCategoryFactorsh.hom.app K) ≫
        ν^*(Z)[A].mapDerivedCategoryFactorsh.hom.app
          (((Etale.upperStar A g).mapHomotopyCategory (.up ℤ)).obj K) =
      (Etale.upperStar A g ⋙ ν^*(Z)[A]).mapDerivedCategoryFactorsh.hom.app K ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso
          (Iso.refl (Etale.upperStar A g ⋙ ν^*(Z)[A])) (.up ℤ)).inv.app K) := by
    rw [← h₂]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  dsimp only [Functor.comp_obj] at h₁
  rw [h₂', Functor.mapDerivedCategoryNatIso_fach_assoc,
    Functor.mapDerivedCategoryCompIso_inv_app_Qh_comp_factorsh_assoc, ← reassoc_of% h₁,
    ProEtale.leftDerivedUpperStarIsoMapDerivedCategory,
    Functor.leftDerivedFunctorIsoMapDerivedCategory_hom_app_comp_factorsh_assoc]
  simp [mapHomotopyCategoryComparisonUpperStarUpperStarIso]

end ComparisonUpperStar

variable (R S : Type (u + 1)) [CommRing R] [CommRing S] [Algebra R S] {Z Y : Scheme.{u}}
  (g : Z ⟶ Y)

section Sheaf

/-- `AlgebraicGeometry.Etale.sheafExtendScalarsCompUpperStarIso` is conjugate to the identity. -/
lemma conjugateEquiv_etaleSheafExtendScalarsCompUpperStarIso_hom :
    conjugateEquiv ((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} R) g).comp
        (Etale.sheafExtendScalarsAdjunction (algebraMap R S) Z))
      ((Etale.sheafExtendScalarsAdjunction (algebraMap R S) Y).comp
        (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} S) g))
      (Etale.sheafExtendScalarsCompUpperStarIso (algebraMap R S) g).hom = 𝟙 _ := by
  have h₀ : conjugateEquiv (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} R) g).comp
        (Etale.sheafExtendScalarsAdjunction (algebraMap R S) Z)).ofNatIsoRight
          (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)))
      ((Etale.sheafExtendScalarsAdjunction (algebraMap R S) Y).comp
        (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} S) g))
      (Etale.sheafExtendScalarsCompUpperStarIso (algebraMap R S) g).hom = 𝟙 _ := by
    simp only [Etale.sheafExtendScalarsCompUpperStarIso, Adjunction.leftAdjointUniq,
      Iso.symm_hom, conjugateIsoEquiv_symm_apply_inv, Iso.refl_inv]
    exact (conjugateEquiv _ _).apply_symm_apply _
  rw [← Category.comp_id (Etale.sheafExtendScalarsCompUpperStarIso (algebraMap R S) g).hom,
    ← conjugateEquiv_comp _ (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} R) g).comp
        (Etale.sheafExtendScalarsAdjunction (algebraMap R S) Z)).ofNatIsoRight
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))), h₀,
    conjugateEquiv_ofNatIsoRight_id]
  rfl

/-- `sheafExtendScalarsCompComparisonUpperStarIso` is conjugate to the identity. -/
lemma conjugateEquiv_sheafExtendScalarsCompComparisonUpperStarIso_hom (X : Scheme.{u}) :
    conjugateEquiv ((comparisonAdjunction _ X).comp
        (sheafExtendScalarsAdjunction (algebraMap R S) X))
      ((Etale.sheafExtendScalarsAdjunction (algebraMap R S) X).comp (comparisonAdjunction _ X))
      (sheafExtendScalarsCompComparisonUpperStarIso R S X).hom = 𝟙 _ :=
  congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply
    (comparisonLowerStarCompSheafComposeRestrictScalarsIso (algebraMap R S) X).symm)

/-- `comparisonUpperStarUpperStarIso` is conjugate to the identity. -/
lemma conjugateEquiv_comparisonUpperStarUpperStarIso_hom (A : Type*) [Category.{u + 1} A]
    [Abelian A] [IsGrothendieckAbelian.{u + 1} A] :
    conjugateEquiv ((Etale.upperStarLowerStarAdjunction A g).comp (comparisonAdjunction A Z))
      ((comparisonAdjunction A Y).comp (ProEtale.upperStarLowerStarAdjunction A g))
      (comparisonUpperStarUpperStarIso A g).hom = 𝟙 _ :=
  congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply
    (lowerStarComparisonLowerStarIso A g).symm)

set_option hygiene false in
/-- Extension and restriction of scalars of étale sheaves on `X`. -/
local notation "aE" X => Etale.sheafExtendScalarsAdjunction (algebraMap R S) X

set_option hygiene false in
/-- Extension and restriction of scalars of pro-étale sheaves on `X`. -/
local notation "aP" X => sheafExtendScalarsAdjunction (algebraMap R S) X

/-- **The commutations of extension of scalars, pullback and comparison pullback of sheaves are
coherent**: for an étale sheaf `F` of `R`-modules on `Y`, the two isomorphisms
`g^* ν^* (S ⊗_R F) ≅ S ⊗_R ν^* g^* F` agree. All of them are conjugate to identities of right
adjoints. -/
lemma sheafExtendScalarsCompComparisonUpperStarIso_upperStar
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) :
    (ProEtale.upperStar (ModuleCat.{u + 1} S) g).map
        ((sheafExtendScalarsCompComparisonUpperStarIso R S Y).hom.app F) ≫
      (sheafExtendScalarsCompUpperStarIso (algebraMap R S) g).hom.app
        ((ν^*(Y)[ModuleCat.{u + 1} R]).obj F) ≫
      (sheafExtendScalars (algebraMap R S) Z).map
        ((comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} R) g).hom.app F) =
    (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} S) g).hom.app
        ((Etale.sheafExtendScalars (algebraMap R S) Y).obj F) ≫
      (ν^*(Z)[ModuleCat.{u + 1} S]).map
        ((Etale.sheafExtendScalarsCompUpperStarIso (algebraMap R S) g).hom.app F) ≫
      (sheafExtendScalarsCompComparisonUpperStarIso R S Z).hom.app
        ((Etale.upperStar (ModuleCat.{u + 1} R) g).obj F) := by
  let nR (X : Scheme.{u}) := comparisonAdjunction (ModuleCat.{u + 1} R) X
  let nS (X : Scheme.{u}) := comparisonAdjunction (ModuleCat.{u + 1} S) X
  let geR := Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} R) g
  let geS := Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} S) g
  let gpR := ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} R) g
  let gpS := ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} S) g
  have key : Functor.whiskerRight (sheafExtendScalarsCompComparisonUpperStarIso R S Y).hom
        (ProEtale.upperStar (ModuleCat.{u + 1} S) g) ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (sheafExtendScalarsCompUpperStarIso (algebraMap R S) g).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} R) g).hom
        (sheafExtendScalars (algebraMap R S) Z) =
    (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} S) g).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (Etale.sheafExtendScalarsCompUpperStarIso (algebraMap R S) g).hom
        (ν^*(Z)[ModuleCat.{u + 1} S]) ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (sheafExtendScalarsCompComparisonUpperStarIso R S Z).hom ≫
      (Functor.associator _ _ _).inv := by
    apply (conjugateEquiv ((geR.comp (nR Z)).comp (aP Z)) (((aE Y).comp (nS Y)).comp gpS)).injective
    rw [← conjugateEquiv_comp _ (((nR Y).comp (aP Y)).comp gpS),
      ← conjugateEquiv_comp _ ((nR Y).comp ((aP Y).comp gpS)),
      ← conjugateEquiv_comp _ ((nR Y).comp (gpR.comp (aP Z))),
      ← conjugateEquiv_comp _ (((nR Y).comp gpR).comp (aP Z)),
      ← conjugateEquiv_comp _ ((aE Y).comp ((nS Y).comp gpS)),
      ← conjugateEquiv_comp _ ((aE Y).comp (geS.comp (nS Z))),
      ← conjugateEquiv_comp _ (((aE Y).comp geS).comp (nS Z)),
      ← conjugateEquiv_comp _ ((geR.comp (aE Z)).comp (nS Z)),
      ← conjugateEquiv_comp _ (geR.comp ((aE Z).comp (nS Z))),
      ← conjugateEquiv_comp _ (geR.comp ((nR Z).comp (aP Z)))]
    rw [conjugateEquiv_whiskerRight, conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight,
      conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight, conjugateEquiv_whiskerLeft,
      conjugateEquiv_associator_hom, conjugateEquiv_associator_hom,
      conjugateEquiv_associator_hom, conjugateEquiv_associator_inv,
      conjugateEquiv_associator_inv, conjugateEquiv_associator_inv,
      conjugateEquiv_sheafExtendScalarsCompComparisonUpperStarIso_hom,
      conjugateEquiv_sheafExtendScalarsCompComparisonUpperStarIso_hom,
      conjugateEquiv_sheafExtendScalarsCompUpperStarIso_hom,
      conjugateEquiv_etaleSheafExtendScalarsCompUpperStarIso_hom,
      conjugateEquiv_comparisonUpperStarUpperStarIso_hom,
      conjugateEquiv_comparisonUpperStarUpperStarIso_hom]
    ext G U
    rfl
  simpa using NatTrans.congr_app key F

end Sheaf

section HomotopyCategory

/-- `sheafExtendScalarsCompComparisonUpperStarIso_upperStar` on homotopy categories. -/
lemma mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso_upperStar
    (K : HomotopyCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) (.up ℤ)) :
    ((ProEtale.upperStar (ModuleCat.{u + 1} S) g).mapHomotopyCategory (.up ℤ)).map
        ((mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso R S Y).hom.app K) ≫
      (mapHomotopyCategorySheafExtendScalarsCompUpperStarIso R S g).hom.app
        (((ν^*(Y)[ModuleCat.{u + 1} R]).mapHomotopyCategory (.up ℤ)).obj K) ≫
      ((sheafExtendScalars (algebraMap R S) Z).mapHomotopyCategory (.up ℤ)).map
        ((mapHomotopyCategoryComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} R) g).hom.app K) =
    (mapHomotopyCategoryComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} S) g).hom.app
        (((Etale.sheafExtendScalars (algebraMap R S) Y).mapHomotopyCategory (.up ℤ)).obj K) ≫
      ((ν^*(Z)[ModuleCat.{u + 1} S]).mapHomotopyCategory (.up ℤ)).map
        ((Etale.mapHomotopyCategoryEtaleSheafExtendScalarsCompUpperStarIso (algebraMap R S)
          g).hom.app K) ≫
      (mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso R S Z).hom.app
        (((Etale.upperStar (ModuleCat.{u + 1} R) g).mapHomotopyCategory (.up ℤ)).obj K) :=
  mapHomotopyCategory_cube_aux _ _ _ _ _ _
    (sheafExtendScalarsCompComparisonUpperStarIso_upperStar R S g) _ _ _ _ _ _
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) K

end HomotopyCategory

section Derived

/-- The counit exhibiting `Lg^* ⋙ L(S ⊗_R -) ⋙ D(ν^*)` as a total left derived functor of
`g^* ⋙ S ⊗_R - ⋙ ν^*`: the counit of `Lg^* ⋙ L(S ⊗_R -)` followed by the identification of
`D(ν^*)` with `ν^*` applied levelwise. -/
noncomputable def leftDerivedUpperStarEtaleSheafExtendScalarsComparisonCounit :
    DerivedCategory.Qh ⋙ L(Etale.upperStar (ModuleCat.{u + 1} R) g) ⋙
        L(Etale.sheafExtendScalars (algebraMap R S) Z) ⋙ D(ν^*(Z)[ModuleCat.{u + 1} S]) ⟶
      (Etale.upperStar (ModuleCat.{u + 1} R) g).mapHomotopyCategory (.up ℤ) ⋙
        (Etale.sheafExtendScalars (algebraMap R S) Z).mapHomotopyCategory (.up ℤ) ⋙
        (ν^*(Z)[ModuleCat.{u + 1} S]).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh :=
  Functor.whiskerRight (Etale.leftDerivedUpperStarEtaleSheafExtendScalarsCounit (algebraMap R S) g)
      D(ν^*(Z)[ModuleCat.{u + 1} S]) ≫
    Functor.whiskerLeft ((Etale.upperStar (ModuleCat.{u + 1} R) g).mapHomotopyCategory (.up ℤ) ⋙
        (Etale.sheafExtendScalars (algebraMap R S) Z).mapHomotopyCategory (.up ℤ))
      (ν^*(Z)[ModuleCat.{u + 1} S]).mapDerivedCategoryFactorsh.hom

instance isLeftDerivedFunctor_leftDerivedUpperStarEtaleSheafExtendScalarsComparison :
    (L(Etale.upperStar (ModuleCat.{u + 1} R) g) ⋙
        L(Etale.sheafExtendScalars (algebraMap R S) Z) ⋙
          D(ν^*(Z)[ModuleCat.{u + 1} S])).IsLeftDerivedFunctor
      (leftDerivedUpperStarEtaleSheafExtendScalarsComparisonCounit R S g)
      (HomotopyCategory.quasiIso _ (.up ℤ)) := by
  refine LocalizerMorphism.isLeftDerivedFunctor_of_isLeftDerivabilityStructure
    (HomotopyCategory.quasiIsoLocalizerMorphism
      (Etale.kFlatUpperStar (ModuleCat.{u + 1} R) g)) _ (fun K ↦ ?_)
  have : IsIso ((Etale.leftDerivedUpperStarEtaleSheafExtendScalarsCounit (algebraMap R S) g).app
      ((HomotopyCategory.quasiIsoLocalizerMorphism
        (Etale.kFlatUpperStar (ModuleCat.{u + 1} R) g)).functor.obj K)) := by
    have := Etale.isIso_leftDerivedFunctorCounit_app_upperStar_mapHomotopyCategory_obj
      (algebraMap R S) g K.obj.as K.property
    simp only [Etale.leftDerivedUpperStarEtaleSheafExtendScalarsCounit, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app]
    exact IsIso.comp_isIso' inferInstance this
  simp only [leftDerivedUpperStarEtaleSheafExtendScalarsComparisonCounit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  infer_instance

end Derived

/-- **The commutations of `Ψ`, `Lg^*` and `ν^*` are coherent.** For `K ∈ D(Y_ét, R)`, the two
isomorphisms `Lg^* ν^* Ψ K ≅ Ψ ν^* Lg^* K` obtained by commuting the three functors in the two
possible orders agree. -/
theorem leftDerivedUpperStarExtendScalarsIso_comparisonUpperStar
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))) :
    (L(ProEtale.upperStar (ModuleCat.{u + 1} S) g)).map
        ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Y).hom.app K) ≫
      (leftDerivedUpperStarExtendScalarsIso R S g).hom.app
        ((D(ν^*(Y)[ModuleCat.{u + 1} R])).obj K) ≫
      (L(sheafExtendScalars (algebraMap R S) Z)).map
        ((derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} R) g).hom.app K) =
    (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} S) g).hom.app
        ((L(Etale.sheafExtendScalars (algebraMap R S) Y)).obj K) ≫
      (D(ν^*(Z)[ModuleCat.{u + 1} S])).map
        ((Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso (algebraMap R S) g).hom.app K) ≫
      (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Z).hom.app
        ((L(Etale.upperStar (ModuleCat.{u + 1} R) g)).obj K) :=
  -- The functors on homotopy categories are given explicitly, so that their `Preadditive`
  -- instances are those of the compatibility hypotheses rather than those of the counits.
  leftDerived_cube_aux
    (E₁ := (Etale.sheafExtendScalars (algebraMap R S) Y).mapHomotopyCategory (.up ℤ))
    (E₃ := (sheafExtendScalars (algebraMap R S) Y).mapHomotopyCategory (.up ℤ))
    (E₅ := (Etale.sheafExtendScalars (algebraMap R S) Z).mapHomotopyCategory (.up ℤ))
    (E₇ := (sheafExtendScalars (algebraMap R S) Z).mapHomotopyCategory (.up ℤ))
    (n₁ := (ν^*(Y)[ModuleCat.{u + 1} R]).mapHomotopyCategory (.up ℤ))
    (n₂ := (ν^*(Y)[ModuleCat.{u + 1} S]).mapHomotopyCategory (.up ℤ))
    (n₅ := (ν^*(Z)[ModuleCat.{u + 1} R]).mapHomotopyCategory (.up ℤ))
    (n₆ := (ν^*(Z)[ModuleCat.{u + 1} S]).mapHomotopyCategory (.up ℤ))
    (g₁ := (Etale.upperStar (ModuleCat.{u + 1} R) g).mapHomotopyCategory (.up ℤ))
    (g₂ := (Etale.upperStar (ModuleCat.{u + 1} S) g).mapHomotopyCategory (.up ℤ))
    (g₃ := (ProEtale.upperStar (ModuleCat.{u + 1} R) g).mapHomotopyCategory (.up ℤ))
    (g₄ := (ProEtale.upperStar (ModuleCat.{u + 1} S) g).mapHomotopyCategory (.up ℤ))
    (Q₁ := DerivedCategory.Qh) (Q₂ := DerivedCategory.Qh) (Q₃ := DerivedCategory.Qh)
    (Q₄ := DerivedCategory.Qh) (Q₅ := DerivedCategory.Qh) (Q₆ := DerivedCategory.Qh)
    (Q₇ := DerivedCategory.Qh) (Q₈ := DerivedCategory.Qh)
    (Etale.sheafExtendScalars (algebraMap R S) Y).leftDerivedFunctorCounit
    (sheafExtendScalars (algebraMap R S) Y).leftDerivedFunctorCounit
    (Etale.sheafExtendScalars (algebraMap R S) Z).leftDerivedFunctorCounit
    (sheafExtendScalars (algebraMap R S) Z).leftDerivedFunctorCounit
    (ν^*(Y)[ModuleCat.{u + 1} R]).mapDerivedCategoryFactorsh.hom
    (ν^*(Y)[ModuleCat.{u + 1} S]).mapDerivedCategoryFactorsh.hom
    (ν^*(Z)[ModuleCat.{u + 1} R]).mapDerivedCategoryFactorsh.hom
    (ν^*(Z)[ModuleCat.{u + 1} S]).mapDerivedCategoryFactorsh.hom
    (Etale.upperStar (ModuleCat.{u + 1} R) g).leftDerivedFunctorCounit
    (Etale.upperStar (ModuleCat.{u + 1} S) g).leftDerivedFunctorCounit
    (ProEtale.upperStar (ModuleCat.{u + 1} R) g).leftDerivedFunctorCounit
    (ProEtale.upperStar (ModuleCat.{u + 1} S) g).leftDerivedFunctorCounit
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Y).hom
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Z)
    (leftDerivedUpperStarExtendScalarsIso R S g).hom
    (Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso (algebraMap R S) g).hom
    (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} R) g).hom
    (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} S) g).hom
    (mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso R S Y).hom
    (mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso R S Z)
    (mapHomotopyCategorySheafExtendScalarsCompUpperStarIso R S g).hom
    (Etale.mapHomotopyCategoryEtaleSheafExtendScalarsCompUpperStarIso (algebraMap R S) g).hom
    (mapHomotopyCategoryComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} R) g).hom
    (mapHomotopyCategoryComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} S) g).hom
    (leftDerivedEtaleSheafExtendScalarsComparisonCounit R S Y) rfl
    (comparisonLeftDerivedSheafExtendScalarsCounit R S Y) rfl
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso_hom_app_comp_counit R S Y)
    (leftDerivedEtaleSheafExtendScalarsComparisonCounit R S Z) rfl
    (comparisonLeftDerivedSheafExtendScalarsCounit R S Z) rfl
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso_hom_app_comp_counit R S Z)
    (leftDerivedSheafExtendScalarsUpperStarCounit R S g) rfl
    (leftDerivedUpperStarSheafExtendScalarsCounit R S g) rfl
    (leftDerivedUpperStarExtendScalarsIso_hom_app_comp_counit R S g)
    (Etale.leftDerivedEtaleSheafExtendScalarsUpperStarCounit (algebraMap R S) g) rfl
    (Etale.leftDerivedUpperStarEtaleSheafExtendScalarsCounit (algebraMap R S) g) rfl
    (Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_comp_counit (algebraMap R S) g)
    (derivedComparisonUpperStarUpperStarIso_hom_app_comp_counit (ModuleCat.{u + 1} R) g)
    (derivedComparisonUpperStarUpperStarIso_hom_app_comp_counit (ModuleCat.{u + 1} S) g)
    (mapHomotopyCategorySheafExtendScalarsCompComparisonUpperStarIso_upperStar R S g)
    (HomotopyCategory.quasiIso _ (.up ℤ))
    (leftDerivedUpperStarEtaleSheafExtendScalarsComparisonCounit R S g) rfl K

end AlgebraicGeometry.ProEtale
