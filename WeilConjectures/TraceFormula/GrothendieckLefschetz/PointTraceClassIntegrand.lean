/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekIsoOfIsoUnit
public import WeilConjectures.SixFunctors.Etale.Derived.DualBaseChangeOfIsIso
public import WeilConjectures.CategoryTheory.Adjunction.RightAdjointUniqCompId
public import WeilConjectures.CategoryTheory.Adjunction.SectionIntegralHomEquiv

/-!
# The integrand of a Borel–Moore section on the point

Let `s = Spec Ω` and `Λ` a finite ring. For the graph correspondence `(𝟙, 𝟙)` on `s`, this file
computes the integrand of the Borel–Moore section of its fixed scheme induced by a morphism
`z : Λ_s ⟶ Rδ^! RΔ_* ω_s`: it is `z` read through `Rδ^! ≅ Lδ^*`, the counit of `Lδ^* ⊣ Rδ_*`
along the diagonal and `ω_s ≅ Λ_s`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClassOf_pointGraph`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

-- Some imported files declare private instances (for instance on the additivity of `g_*`) which
-- shadow the standard ones; the statements of this file use the standard instances, as do the
-- definitions of the trace class.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

set_option hygiene false in
/-- The point `s = Spec Ω`. -/
local notation "𝔰" => Spec (CommRingCat.of Ω)

set_option hygiene false in
/-- The diagonal `δ : s ⟶ s ×_s s` of the point. -/
local notation "δ𝔰" => pullback.diagonal (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The derived pullback `Lδ^*` along the diagonal of the point, with source `D(s ×_s s)`. -/
local notation "𝔏δ" => L(upperStar (Y := pullback (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω)))) (ModuleCat.{u + 1} Λ)
    (pullback.diagonal (𝟙 (Spec (CommRingCat.of Ω)))))

set_option hygiene false in
/-- The first projection `p₁ : s ×_s s ⟶ s`. -/
local notation "p₁𝔰" => pullback.fst (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The second projection `p₂ : s ×_s s ⟶ s`. -/
local notation "p₂𝔰" => pullback.snd (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The Verdier dual `𝔻K` of `K` on the point. -/
local notation "𝔇" K => (verdierDual Λ (𝟙 (Spec (CommRingCat.of Ω)))).obj (op K)

set_option hygiene false in
/-- The external product `K ⊠ 𝔻K` on `s ×_s s`. -/
local notation "𝔈" K => externalProduct (ModuleCat.{u + 1} Λ) (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))) K ((verdierDual Λ (𝟙 (Spec (CommRingCat.of Ω)))).obj (op K))

/-- The component `θ.hom.app X` of an isomorphism of functors, as a regular definition. The kernel
compares applications of `isoHomApp` argument by argument, whereas it compares two components
`θ.hom.app X` and `θ.hom.app X'` with only definitionally equal objects by unfolding `θ`, which is
far too slow for the identifications of the derived functors on the point. -/
private def isoHomApp {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (θ : F ≅ G)
    (X : C) : F.obj X ⟶ G.obj X :=
  θ.hom.app X

namespace CohomologicalCorrespondence

section General

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

/-- The isomorphism `Rf^! ≅ Rf'^!` along an equation `f = f'` is the conjugate of the
isomorphism `Rf'_! ≅ Rf_!`. -/
lemma rightDerivedUpperShriekIsoOfEq_hom_eq_conjugateEquiv {X Y : Scheme.{u}} {f f' : X ⟶ Y}
    [HasCompactification f] [HasCompactification f'] (h : f = f') :
    (rightDerivedUpperShriekIsoOfEq (Λ := Λ) h).hom =
      conjugateEquiv (rightDerivedUpperShriekAdjunction Λ f)
        (rightDerivedUpperShriekAdjunction Λ f') (rightDerivedLowerShriekCongrIso Λ h).inv := by
  subst h
  exact (conjugateEquiv_id _).symm

/-- The integral along `i` of the Borel–Moore section induced by `w ≫ Ri_* D` through
`Li^* ⊣ Ri_*`, for an isomorphism `D : Ri^! M ≅ Re^! N`, is `w` followed by `Ri_* ≅ Ri_!`,
`Ri_! D` and the counit of `Ri_! ⊣ Ri^!`. The adjunctions and identifications are stated with
explicit types, so that their functors are syntactically the ones written here. -/
lemma sectionIntegral_homEquiv_symm_self {F S : Scheme.{u}} (i : F ⟶ S)
    [HasCompactification i] [IsProper i]
    (M N : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (D : (R(i)^![Λ]).obj M ≅ (R(i)^![Λ]).obj N)
    (w : 𝟙_ _ ⟶ (R((i)_*[ModuleCat.{u + 1} Λ])).obj ((R(i)^![Λ]).obj M)) :
    Adjunction.sectionIntegral
        (@id (L((i)^*[ModuleCat.{u + 1} Λ]) ⊣ R((i)_*[ModuleCat.{u + 1} Λ]))
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i))
        (rightDerivedUpperShriekAdjunction Λ i)
        (@id (R(i)_![ModuleCat.{u + 1} Λ] ≅ R((i)_*[ModuleCat.{u + 1} Λ]))
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i))
        (@id ((L((i)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ≅ 𝟙_ _)
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) i))
        ((@id ((L((i)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ≅ 𝟙_ _)
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) i)).inv ≫
          ((@id (L((i)^*[ModuleCat.{u + 1} Λ]) ⊣ R((i)_*[ModuleCat.{u + 1} Λ]))
            (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i)).homEquiv _ _).symm
            (w ≫ (R((i)_*[ModuleCat.{u + 1} Λ])).map D.hom)) =
      w ≫ (@id (R(i)_![ModuleCat.{u + 1} Λ] ≅ R((i)_*[ModuleCat.{u + 1} Λ]))
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i)).inv.app _ ≫
        (R(i)_![ModuleCat.{u + 1} Λ]).map
          D.hom ≫
        (rightDerivedUpperShriekAdjunction Λ i).counit.app N := by
  exact Adjunction.sectionIntegral_homEquiv_symm
    (@id (L((i)^*[ModuleCat.{u + 1} Λ]) ⊣ R((i)_*[ModuleCat.{u + 1} Λ]))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i))
    (rightDerivedUpperShriekAdjunction Λ i)
    (@id (R(i)_![ModuleCat.{u + 1} Λ] ≅ R((i)_*[ModuleCat.{u + 1} Λ]))
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i))
    (@id ((L((i)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ≅ 𝟙_ _)
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) i)) D.hom w

/-- The integral along `e = i` of the Borel–Moore section induced by `w ≫ Ri_* D` through
`Li^* ⊣ Ri_*`, for an isomorphism `D : Ri^! M ≅ Re^! N`, is `w` followed by `Ri_* ≅ Ri_!`,
`Ri_! D` and the counit of `Ri_! ⊣ Ri^!`. The adjunctions and identifications are stated with
explicit types, so that their functors are syntactically the ones written here. -/
lemma sectionIntegral_homEquiv_symm_of_eq {F S : Scheme.{u}} (i e : F ⟶ S) (he : e = i)
    [HasCompactification i] [IsProper i] [HasCompactification e] [IsProper e]
    (M N : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (D : (R(i)^![Λ]).obj M ≅ (R(e)^![Λ]).obj N)
    (w : 𝟙_ _ ⟶ (R((i)_*[ModuleCat.{u + 1} Λ])).obj ((R(i)^![Λ]).obj M)) :
    Adjunction.sectionIntegral
        (@id (L((e)^*[ModuleCat.{u + 1} Λ]) ⊣ R((e)_*[ModuleCat.{u + 1} Λ]))
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e))
        (rightDerivedUpperShriekAdjunction Λ e)
        (@id (R(e)_![ModuleCat.{u + 1} Λ] ≅ R((e)_*[ModuleCat.{u + 1} Λ]))
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) e))
        (@id ((L((e)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ≅ 𝟙_ _)
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) e))
        ((@id ((L((i)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ≅ 𝟙_ _)
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) i)).inv ≫
          ((@id (L((i)^*[ModuleCat.{u + 1} Λ]) ⊣ R((i)_*[ModuleCat.{u + 1} Λ]))
            (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i)).homEquiv _ _).symm
            (w ≫ (R((i)_*[ModuleCat.{u + 1} Λ])).map D.hom)) =
      w ≫ (@id (R(i)_![ModuleCat.{u + 1} Λ] ≅ R((i)_*[ModuleCat.{u + 1} Λ]))
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i)).inv.app _ ≫
        (R(i)_![ModuleCat.{u + 1} Λ]).map
          (D.hom ≫ (rightDerivedUpperShriekIsoOfEq (Λ := Λ) he).hom.app N) ≫
        (rightDerivedUpperShriekAdjunction Λ i).counit.app N := by
  subst e
  have h₀ : (rightDerivedUpperShriekIsoOfEq (Λ := Λ) (rfl : i = i)).hom.app N = 𝟙 _ := rfl
  rw [h₀, Category.comp_id]
  exact sectionIntegral_homEquiv_symm_self i M N D w

end General

section General

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

/-- The integrand of the Borel–Moore section of the fixed scheme of a cartesian square
`i ≫ c = p ≫ d` of isomorphisms over `S` induced by `z : Λ ⟶ Rc^! Rd_* ω_S`, the form of
`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClassOf` for the graph of `(𝟙, 𝟙)` on a
point: it is `z` read through `Rd^! ≅ Ld^*`, the counit of `Ld^* ⊣ Rd_*` and `ω_S ≅ Λ`. -/
theorem integrand_of_isPullback_isIso {S P F : Scheme.{u}} (c : S ⟶ P) (e : S ≅ P) (hcd : c = e.hom)
    [hd : HasCompactification e.hom] [hc : HasCompactification c] [hS : HasCompactification (𝟙 S)]
    (i p : F ⟶ S) [IsIso i]
    (sq : IsPullback i p c e.hom) [hp : HasCompactification p] [qp : QuasiCompact p]
    [HasCompactification (p ≫ 𝟙 S)] [QuasiCompact (p ≫ 𝟙 S)] [IsProper (p ≫ 𝟙 S)]
    (z : 𝟙_ _ ⟶ (R(c)^![Λ]).obj
      ((R((e.hom)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 S)))) :
    BorelMooreSection.integrand (aF := p ≫ 𝟙 S)
      ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) i).inv ≫
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).homEquiv _ _).symm
          (z ≫ ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).app
            (dualizingComplex Λ (𝟙 S))).hom ≫
          (R((i)_*[ModuleCat.{u + 1} Λ])).map
            (rightDerivedUpperShriekDualizingComplexIso Λ p (𝟙 S)
              (rightDerivedLowerShriekCompIso Λ p (𝟙 S))).hom)) =
      z ≫ (rightDerivedUpperShriekIsoOfEq hcd).hom.app
          ((R((e.hom)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 S))) ≫
        (rightDerivedUpperShriekIsoOfIso Λ e).hom.app
          ((R((e.hom)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 S))) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e.hom).counit.app
          (dualizingComplex Λ (𝟙 S)) ≫
        (dualizingComplexIdIso Λ S).hom := by
  subst hcd
  obtain rfl : hc = HasCompactification.of_isProper e.hom := rfl
  obtain rfl : hd = HasCompactification.of_isProper e.hom := rfl
  obtain rfl : i = p := (cancel_mono e.hom).1 sq.w
  obtain rfl : hp = HasCompactification.of_isProper i := rfl
  obtain rfl : qp = instQuasiCompactOfUniversallyClosed i := rfl
  obtain rfl : hS = HasCompactification.of_isProper (𝟙 S) := rfl
  have hE := sectionIntegral_homEquiv_symm_of_eq i (i ≫ 𝟙 S) (Category.comp_id i)
    (dualizingComplex Λ (𝟙 S)) (𝟙_ _)
    (rightDerivedUpperShriekDualizingComplexIso Λ i (𝟙 S)
      (rightDerivedLowerShriekCompIso Λ i (𝟙 S)))
    (z ≫ ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).app (dualizingComplex Λ (𝟙 S))).hom)
  rw [Category.assoc] at hE
  rw [BorelMooreSection.integrand]
  refine Eq.trans ?_ (Eq.trans hE ?_)
  · congr 1
  have hDdef : rightDerivedUpperShriekDualizingComplexIso Λ i (𝟙 S)
      (rightDerivedLowerShriekCompIso Λ i (𝟙 S)) =
      (((rightDerivedUpperShriekAdjunction Λ (i ≫ 𝟙 S)).ofNatIsoLeft
        (rightDerivedLowerShriekCompIso Λ i (𝟙 S))).rightAdjointUniq
        ((rightDerivedUpperShriekAdjunction Λ i).comp
          (rightDerivedUpperShriekAdjunction Λ (𝟙 S)))).symm.app (𝟙_ _) := rfl
  have hιdef : dualizingComplexIdIso Λ S =
      ((rightDerivedUpperShriekAdjunction Λ (𝟙 S)).rightAdjointUniq
        (Adjunction.id.ofNatIsoLeft
          (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) S).symm)).app (𝟙_ _) := rfl
  have hD : (rightDerivedUpperShriekDualizingComplexIso Λ i (𝟙 S)
        (rightDerivedLowerShriekCompIso Λ i (𝟙 S))).hom ≫
      (rightDerivedUpperShriekIsoOfEq (Λ := Λ) (Category.comp_id i)).hom.app (𝟙_ _) =
      (R(i)^![Λ]).map (dualizingComplexIdIso Λ S).hom := by
    rw [hDdef, hιdef]
    exact Adjunction.rightAdjointUniq_ofNatIsoLeft_comp_inv_app_comp
      (rightDerivedUpperShriekAdjunction Λ (i ≫ 𝟙 S)) (rightDerivedUpperShriekAdjunction Λ i)
      (rightDerivedUpperShriekAdjunction Λ (𝟙 S)) (rightDerivedLowerShriekCompIso Λ i (𝟙 S))
      (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) S)
      (rightDerivedLowerShriekCongrIso Λ (Category.comp_id i))
      (rightDerivedLowerShriekCompIso_id_right_hom_app Λ i)
      (rightDerivedUpperShriekIsoOfEq (Category.comp_id i))
      (rightDerivedUpperShriekIsoOfEq_hom_eq_conjugateEquiv _) (𝟙_ _)
  have h₀ : (rightDerivedUpperShriekIsoOfEq (Λ := Λ) (rfl : e.hom = e.hom)).hom.app
      ((R((e.hom)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 S))) = 𝟙 _ := rfl
  rw [hD, h₀, Category.id_comp]
  have h₃ := unit_app_comp_rightDerivedUpperShriekIsoOfIso_hom_app_comp_counit_app Λ e
    (dualizingComplex Λ (𝟙 S))
  have hinv : (rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).inv.app
      (dualizingComplex Λ (𝟙 S)) =
      (rightDerivedUpperShriekLowerStarBaseChangeMap Λ sq).app (dualizingComplex Λ (𝟙 S)) := rfl
  have hBC : (rightDerivedUpperShriekLowerStarBaseChangeMap Λ sq).app (dualizingComplex Λ (𝟙 S)) =
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).inv.app
          ((R(i)^![Λ]).obj (dualizingComplex Λ (𝟙 S))) ≫
        (rightDerivedUpperShriekAdjunction Λ i).counit.app (dualizingComplex Λ (𝟙 S)) ≫
        (rightDerivedUpperShriekAdjunction Λ e.hom).unit.app (dualizingComplex Λ (𝟙 S)) ≫
        (R(e.hom)^![Λ]).map ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
          e.hom).hom.app (dualizingComplex Λ (𝟙 S))) := by
    exact rightDerivedUpperShriekLowerStarBaseChangeMap_app_of_isIso Λ i e.hom sq _
  have key : (rightDerivedUpperShriekIsoOfIso Λ e).hom.app
        ((R((e.hom)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 S))) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e.hom).counit.app
        (dualizingComplex Λ (𝟙 S)) =
      ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).app (dualizingComplex Λ (𝟙 S))).hom ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).inv.app
          ((R(i)^![Λ]).obj (dualizingComplex Λ (𝟙 S))) ≫
        (rightDerivedUpperShriekAdjunction Λ i).counit.app (dualizingComplex Λ (𝟙 S)) := by
    rw [← cancel_epi ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).inv.app _),
      Iso.app_hom, Iso.inv_hom_id_app_assoc, hinv, hBC]
    simp only [Category.assoc]
    erw [h₃, Category.comp_id]
  erw [Adjunction.counit_naturality, reassoc_of% key]
  simp only [Category.assoc]
  rfl

end General


section Point

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))}

-- The instances are inlined so that the terms match those of the statement.
set_option linter.style.haveILetI false in
/-- **The integrand on the point**: the integrand of the Borel–Moore section of the fixed scheme
of the graph correspondence `(𝟙, 𝟙)` on the point induced by `z : Λ_s ⟶ Rδ^! RΔ_* ω_s` is `z`
followed by `Rδ^! ≅ Lδ^*`, the counit of `LΔ^* ⊣ RΔ_*` and `ω_s ≅ Λ_s`. -/
theorem integrand_traceClassOf_pointGraph (ψ : L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    (z : 𝟙_ _ ⟶ (R((pointGraph ψ).support)^![Λ]).obj
      ((R((δ𝔰)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰)))) :
    ((pointGraph ψ).traceClassOf z).integrand =
      z ≫ (pointDiagonalUpperShriekIso Λ Ω).hom.app
          ((R((δ𝔰)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) δ𝔰).counit.app
          (dualizingComplex Λ (𝟙 𝔰)) ≫
        (dualizingComplexIdIso Λ 𝔰).hom := by
  haveI : IsIso (fixedSchemeι (𝟙 𝔰) (pointGraph ψ).c₁ (pointGraph ψ).c₂ (pointGraph ψ).w) :=
    (isPullback_fixedScheme (𝟙 𝔰) (pointGraph ψ).c₁ (pointGraph ψ).c₂
      (pointGraph ψ).w).isIso_fst_of_isIso
  letI : HasCompactification (fixedSchemeProj (𝟙 𝔰) (pointGraph ψ).c₁ (pointGraph ψ).c₂
    (pointGraph ψ).w) := instHasCompactificationFixedSchemeProjC₁C₂ (pointGraph ψ)
  letI : QuasiCompact (fixedSchemeProj (𝟙 𝔰) (pointGraph ψ).c₁ (pointGraph ψ).c₂
    (pointGraph ψ).w) := instQuasiCompactFixedSchemeProjC₁C₂ (pointGraph ψ)
  letI : QuasiCompact (pointGraph ψ).fixedSchemeHom :=
    instQuasiCompactFixedSchemeHom (pointGraph ψ)
  letI : IsProper (pointGraph ψ).fixedSchemeHom := isProper_fixedSchemeHom (pointGraph ψ)
  letI : HasCompactification (pointGraph ψ).support := instHasCompactificationSupport _
  have h := integrand_of_isPullback_isIso (Λ := Λ) (S := 𝔰)
    (P := pullback.diagonalObj (𝟙 𝔰)) (pointGraph ψ).support
    (asIso (δ𝔰)) rfl
    (fixedSchemeι (𝟙 𝔰) (pointGraph ψ).c₁ (pointGraph ψ).c₂ (pointGraph ψ).w)
    (fixedSchemeProj (𝟙 𝔰) (pointGraph ψ).c₁ (pointGraph ψ).c₂ (pointGraph ψ).w)
    (isPullback_fixedScheme (𝟙 𝔰) (pointGraph ψ).c₁ (pointGraph ψ).c₂ (pointGraph ψ).w) z
  have h₁ : (rightDerivedUpperShriekIsoOfEq (Λ := Λ) (f := (pointGraph ψ).support)
      (f' := (asIso (δ𝔰)).hom) rfl).hom.app
        ((R(((asIso (δ𝔰)).hom)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))) =
      𝟙 _ := rfl
  rw [h₁, Category.id_comp] at h
  -- `h` is the statement up to `(asIso δ).hom = δ` in the object at which `Rδ^! ≅ Lδ^*` is
  -- evaluated; this identification is made through `isoHomApp`.
  have hθ : (rightDerivedUpperShriekIsoOfIso Λ (asIso (δ𝔰))).hom.app
      ((R(((asIso (δ𝔰)).hom)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))) =
      isoHomApp (rightDerivedUpperShriekIsoOfIso Λ (asIso (δ𝔰)))
        ((R(((asIso (δ𝔰)).hom)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))) :=
    rfl
  rw [hθ] at h
  have hθ' : (pointDiagonalUpperShriekIso Λ Ω).hom.app
      ((R((δ𝔰)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))) =
      isoHomApp (pointDiagonalUpperShriekIso Λ Ω)
        ((R((δ𝔰)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))) :=
    rfl
  rw [hθ']
  exact h

end Point

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
