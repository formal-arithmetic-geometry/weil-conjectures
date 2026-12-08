/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothTensorCompositionEquation
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforward
import WeilConjectures.Tactic.ExactByKernel

/-!
# Helpers for the test map of the pushforward of a graph coefficient

Generic six-functor coherences used in
`WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPushforwardCoefficient`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- The isomorphism `Rs_! ⋙ Rp_! ≅ 𝟭` of a section `s` of `p` (`s ≫ p = 𝟙`): the composition
isomorphism, the congruence along `s ≫ p = 𝟙` and `R(𝟙)_! ≅ 𝟭`. -/
noncomputable def rightDerivedLowerShriekSectionIso {X P : Scheme.{u}} (s : X ⟶ P) (p : P ⟶ X)
    (e : s ≫ p = 𝟙 X) [HasCompactification s] [HasCompactification p]
    [HasCompactification (s ≫ p)] [QuasiCompact (s ≫ p)] :
    R(s)_![ModuleCat.{u + 1} Λ] ⋙ R(p)_![ModuleCat.{u + 1} Λ] ≅ 𝟭 _ :=
  (rightDerivedLowerShriekCompIso Λ s p).symm ≪≫ rightDerivedLowerShriekCongrIso Λ e ≪≫
    rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X

variable {Λ}




/-- `F.map g ≫ cnt = ι g μ` for a counit-like `cnt = F.map μ ≫ ι`, abstract functors, spelled as for derived functors. -/
lemma map_comp_eq_of_iso_id {𝒞 : Type*} [Category 𝒞] {F U : 𝒞 ⥤ 𝒞} (ι : F ≅ 𝟭 𝒞)
    {M N : 𝒞} (μ : U.obj N ⟶ (𝟭 𝒞).obj N) (cnt : (U ⋙ F).obj N ⟶ (𝟭 𝒞).obj N)
    (h : F.map μ ≫ ι.hom.app N = cnt)
    (g : M ⟶ U.obj N) : F.map g ≫ cnt = ι.hom.app M ≫ g ≫ μ := by
  subst h
  rw [← Functor.map_comp_assoc]
  exact ι.hom.naturality (g ≫ μ)



/-- The counit of `R(𝟙)_! ⊣ R(𝟙)^!` after `R(𝟙)_!` of a map, through `R(𝟙)_! ≅ 𝟭` and
`R(𝟙)^! ≅ 𝟭`. -/
lemma rightDerivedLowerShriek_id_map_comp_counit {X : Scheme.{u}}
    {M N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (g : M ⟶ (R(𝟙 X)^![Λ]).obj N) :
    (R(𝟙 X)_![ModuleCat.{u + 1} Λ]).map g ≫
        (rightDerivedUpperShriekAdjunction Λ (𝟙 X)).counit.app N =
      (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X).hom.app M ≫ g ≫
        (rightDerivedUpperShriekIdIso Λ X).hom.app N := by
  rw [rightDerivedUpperShriekIdIso_eq]
  exact map_comp_eq_of_iso_id _ _ _ (rightDerivedUpperShriekAdjunction_id_counit_app Λ X N) g

namespace CohomologicalCorrespondence

section Graph

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- **The test map of a graph coefficient**: the test-map form of the coefficient `ψ` of the
graph correspondence `(𝟙, h)` is the projection formula of the support `s`, the isomorphism
`Rp₁_! Rs_! ≅ 𝟭`, the unitor, `Ls^* Lp₂^* ≅ Lh^*` and `ψ`. -/
lemma kernelTestIso_graphOfLeftDerived (h : X ⟶ X) (hh : h ≫ a = a)
    (ψ : (L((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    (graphOfLeftDerived h hh ψ).kernelTestIso.hom ≫
        (R((graphOfLeftDerived h hh ψ).c₁)_![ModuleCat.{u + 1} Λ]).map
          (graphOfLeftDerived h hh ψ).coeff ≫
        (rightDerivedUpperShriekAdjunction Λ (graphOfLeftDerived h hh ψ).c₁).counit.app K =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (projectionIsoApp Λ (graphOfLeftDerived h hh ψ).support _ _).hom ≫
        (rightDerivedLowerShriekSectionIso Λ (graphOfLeftDerived h hh ψ).support
          (pullback.fst a a) (pullback.lift_fst _ _ _)).hom.app _ ≫
        (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) _ _).hom ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (graphOfLeftDerived h hh ψ).support
          (pullback.snd a a) h (pullback.lift_snd _ _ _).symm).inv.app K ≫ ψ := by
  sorry

end Graph

end CohomologicalCorrespondence

/-! ### The unit of a proper morphism and the projection formula -/

section Proper

variable {X T : Scheme.{u}} (f : T ⟶ X) [IsProper f]

/-- **The projection formula of a proper morphism and the unit**: for `N` on `X` and
`g : Λ_T ⊗ Lf^* N ⟶ B`, the composite
`Λ_X ⊗ N ⟶ Rf_* Lf^* Λ_X ⊗ N ≅ Rf_* Λ_T ⊗ N ≅ Rf_! Λ_T ⊗ N ≅ Rf_!(Λ_T ⊗ Lf^* N) ⟶ Rf_! B ≅ Rf_* B`
is the unitor followed by the unit of `Lf^* ⊣ Rf_*` and `Rf_*` of the unitor and `g`. -/
lemma unit_projectionIsoApp_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar
    (N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {B : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (g : ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).obj (𝟙_ _)).obj
      ((L((f)^*[ModuleCat.{u + 1} Λ])).obj N) ⟶ B) :
    ((-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app (𝟙_ _) ≫
          (R((f)_*[ModuleCat.{u + 1} Λ])).map
            (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).inv.app
            (𝟙_ _))).app N ≫
        (projectionIsoApp Λ f (𝟙_ _) N).hom ≫ (R(f)_![ModuleCat.{u + 1} Λ]).map g ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app B =
      (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X N).hom ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app N ≫
        (R((f)_*[ModuleCat.{u + 1} Λ])).map
          ((derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) T _).inv ≫ g) := by
  sorry

end Proper

/-! ### The coherence of the pullbacks -/

section Pullback

variable {X T P P' : Scheme.{u}} (f : T ⟶ X) (s : X ⟶ P) (s' : T ⟶ P') (q : P' ⟶ P)
  (p₂ : P ⟶ X) (p₂' : P' ⟶ T) (h : X ⟶ X) (h' : T ⟶ T)

/-- **Coherence of the pullbacks of the graph square**: the two isomorphisms
`Lf^* Ls^* Lp₂^* K ≅ Lh'^* Lf^* K` built from the composition isomorphisms of the derived
pullbacks agree. -/
lemma leftDerivedUpperStarComp_graph_coherence (wsq : f ≫ s = s' ≫ q)
    (wq₂ : q ≫ p₂ = p₂' ≫ f) (e₂ : h = s ≫ p₂) (e₂' : h' = s' ≫ p₂') (w : h' ≫ f = f ≫ h)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f s).inv.app
          ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' q (f ≫ s) wsq).hom.app
          ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (L((s')^*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) q p₂).inv.app K ≫
            (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) p₂' f (q ≫ p₂) wq₂).hom.app K) ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' p₂' h' e₂').inv.app
          ((L((f)^*[ModuleCat.{u + 1} Λ])).obj K) =
      (L((f)^*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s p₂ h e₂).inv.app K) ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f h (h' ≫ f) w).inv.app K ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) h' f (h' ≫ f) rfl).hom.app K := by
  rw [← cancel_epi ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f h (h' ≫ f) w).hom.app K ≫
    (L((f)^*[ModuleCat.{u + 1} Λ])).map
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s p₂ h e₂).hom.app K))]
  have hr : ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f h (h' ≫ f) w).hom.app K ≫
      (L((f)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s p₂ h e₂).hom.app K)) ≫
      (L((f)^*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s p₂ h e₂).inv.app K) ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f h (h' ≫ f) w).inv.app K ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) h' f (h' ≫ f) rfl).hom.app K =
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) h' f (h' ≫ f) rfl).hom.app K := by
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
  rw [hr]
  have a₁ := leftDerivedUpperStarComp_assoc'_app (ModuleCat.{u + 1} Λ) f s p₂ (f ≫ s) h (h' ≫ f)
    rfl e₂ (by rw [w, e₂, Category.assoc]) K
  have a₂ := leftDerivedUpperStarComp_assoc'_app (ModuleCat.{u + 1} Λ) s' q p₂ (f ≫ s) (q ≫ p₂)
    (h' ≫ f) wsq rfl (by rw [w, e₂, Category.assoc]) K
  have a₃ := leftDerivedUpperStarComp_assoc'_app (ModuleCat.{u + 1} Λ) s' p₂' f h' (q ≫ p₂)
    (h' ≫ f) e₂' wq₂ (by rw [e₂']) K
  simp only [Category.assoc]
  rw [reassoc_of% a₁, Iso.hom_inv_id_app_assoc, ← reassoc_of% a₂, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app_assoc, reassoc_of% a₃, Iso.hom_inv_id_app, Category.comp_id]

end Pullback

/-! ### The projection formula and the composition law of a square -/

section Square

variable {X T P P' : Scheme.{u}} {f : T ⟶ X} {s : X ⟶ P} {s' : T ⟶ P'} {q : P' ⟶ P}
  [HasCompactification f] [HasCompactification s] [HasCompactification s'] [HasCompactification q]
  [HasCompactification (f ≫ s)] [HasCompactification (s' ≫ q)] [QuasiCompact f]
  [QuasiCompact (f ≫ s)] [QuasiCompact s'] [QuasiCompact (s' ≫ q)]

/-- **The projection formulas of a commutative square**: for `f ≫ s = s' ≫ q`, the projection
formulas of `q` and `s'` after the composition law `Rs_! Rf_! ≅ Rq_! Rs'_!` are the projection
formulas of `s` and `f` followed by the composition law and the composition isomorphisms of the
derived pullbacks `Lf^* Ls^* ≅ L(f ≫ s)^* ≅ Ls'^* Lq^*`. -/
lemma projectionIsoApp_rightDerivedLowerShriekSquareIso (wsq : f ≫ s = s' ≫ q)
    (A : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (L : DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekSquareIso Λ wsq).hom.app A)).app L ≫
        (projectionIsoApp Λ q ((R(s')_![ModuleCat.{u + 1} Λ]).obj A) L).hom ≫
        (R(q)_![ModuleCat.{u + 1} Λ]).map
          (projectionIsoApp Λ s' A ((L((q)^*[ModuleCat.{u + 1} Λ])).obj L)).hom =
      (projectionIsoApp Λ s ((R(f)_![ModuleCat.{u + 1} Λ]).obj A) L).hom ≫
        (R(s)_![ModuleCat.{u + 1} Λ]).map
          (projectionIsoApp Λ f A ((L((s)^*[ModuleCat.{u + 1} Λ])).obj L)).hom ≫
        (rightDerivedLowerShriekSquareIso Λ wsq).hom.app _ ≫
        (R(q)_![ModuleCat.{u + 1} Λ]).map ((R(s')_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).obj A).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f s).inv.app L ≫
              (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' q (f ≫ s) wsq).hom.app L))) := by
  sorry

end Square

/-! ### The cube of the sections -/

section Cube

variable {X T P P' : Scheme.{u}} {f : T ⟶ X} {s : X ⟶ P} {s' : T ⟶ P'} {q : P' ⟶ P}
  {p₁ : P ⟶ X} {p₁' : P' ⟶ T}
  [HasCompactification f] [HasCompactification s] [HasCompactification s'] [HasCompactification q]
  [HasCompactification p₁] [HasCompactification p₁']
  [HasCompactification (f ≫ s)] [HasCompactification (s' ≫ q)] [HasCompactification (s ≫ p₁)]
  [HasCompactification (s' ≫ p₁')] [HasCompactification (q ≫ p₁)] [HasCompactification (p₁' ≫ f)]
  [QuasiCompact f] [QuasiCompact s] [QuasiCompact s'] [QuasiCompact q] [QuasiCompact p₁]
  [QuasiCompact p₁'] [QuasiCompact (f ≫ s)] [QuasiCompact (s' ≫ q)] [QuasiCompact (s ≫ p₁)]
  [QuasiCompact (s' ≫ p₁')] [QuasiCompact (q ≫ p₁)] [QuasiCompact (p₁' ≫ f)]

/-- **The cube of the sections**: for sections `s` of `p₁` and `s'` of `p₁'` and squares
`f ≫ s = s' ≫ q`, `q ≫ p₁ = p₁' ≫ f`, the composition laws of the squares followed by
`Rp₁'_! Rs'_! ≅ 𝟭` are `Rp₁_! Rs_! ≅ 𝟭`. -/
lemma rightDerivedLowerShriekSquareIso_sectionIso (e₁ : s ≫ p₁ = 𝟙 X) (e₁' : s' ≫ p₁' = 𝟙 T)
    (wsq : f ≫ s = s' ≫ q) (wq₁ : q ≫ p₁ = p₁' ≫ f)
    (B : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(p₁)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekSquareIso Λ wsq).hom.app B) ≫
        (rightDerivedLowerShriekSquareIso Λ wq₁).hom.app ((R(s')_![ModuleCat.{u + 1} Λ]).obj B) ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekSectionIso Λ s' p₁' e₁').hom.app B) =
      (rightDerivedLowerShriekSectionIso Λ s p₁ e₁).hom.app ((R(f)_![ModuleCat.{u + 1} Λ]).obj B) := by
  sorry

end Cube

/-! ### The generic transport and the main coherence -/

section Transport

variable {X T P P' : Scheme.{u}} (f : T ⟶ X) (q : P' ⟶ P) (p₁ p₂ : P ⟶ X) (p₁' p₂' : P' ⟶ T)
  [IsProper f] [IsProper q] [HasCompactification p₁] [HasCompactification p₁']
  [HasCompactification (q ≫ p₁)] [QuasiCompact (q ≫ p₁)] [HasCompactification (p₁' ≫ f)]
  [QuasiCompact (p₁' ≫ f)]

/-- The transport of a test map along `f`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTransport`), for arbitrary squares
`q ≫ p₁ = p₁' ≫ f` and `q ≫ p₂ = p₂' ≫ f`. -/
noncomputable def kernelTransportOfSquares (wq₁ : q ≫ p₁ = p₁' ≫ f) (wq₂ : q ≫ p₂ = p₂' ≫ f)
    (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {W : DerivedCategory (Sheaf P'.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (t : (R(p₁')_![ModuleCat.{u + 1} Λ]).obj
        (((-⊗ᴸ-(P')[ModuleCat.{u + 1} Λ]).obj W).obj
          ((L((p₂')^*[ModuleCat.{u + 1} Λ])).obj M)) ⟶ M) :
    (R(p₁)_![ModuleCat.{u + 1} Λ]).obj
        (((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).obj
          ((R((q)_*[ModuleCat.{u + 1} Λ])).obj W)).obj
          ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj
            ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))) ⟶
      (R((f)_*[ModuleCat.{u + 1} Λ])).obj M :=
  (R(p₁)_![ModuleCat.{u + 1} Λ]).map
      (((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) q).inv.app W)).app _ ≫
        (projectionIsoApp Λ q W _).hom) ≫
    (rightDerivedLowerShriekSquareIso Λ wq₁).hom.app _ ≫
    (R(f)_![ModuleCat.{u + 1} Λ]).map
      ((R(p₁')_![ModuleCat.{u + 1} Λ]).map
        (((-⊗ᴸ-(P')[ModuleCat.{u + 1} Λ]).obj W).map
          (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) q p₂' p₂ f wq₂ M)) ≫ t) ≫
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M

end Transport

section Main

variable {X T P P' : Scheme.{u}} (f : T ⟶ X) (s : X ⟶ P) (s' : T ⟶ P') (q : P' ⟶ P)
  (p₁ p₂ : P ⟶ X) (p₁' p₂' : P' ⟶ T) (h : X ⟶ X) (h' : T ⟶ T)
  [IsProper f] [IsProper q] [HasCompactification s] [HasCompactification s']
  [HasCompactification p₁] [HasCompactification p₁']
  [HasCompactification (s ≫ p₁)] [QuasiCompact (s ≫ p₁)] [HasCompactification (s' ≫ p₁')]
  [QuasiCompact (s' ≫ p₁')] [HasCompactification (f ≫ s)] [QuasiCompact (f ≫ s)]
  [HasCompactification (s' ≫ q)] [QuasiCompact (s' ≫ q)] [HasCompactification (q ≫ p₁)]
  [QuasiCompact (q ≫ p₁)] [HasCompactification (p₁' ≫ f)] [QuasiCompact (p₁' ≫ f)]
  [QuasiCompact s] [QuasiCompact s'] [QuasiCompact p₁] [QuasiCompact p₁']

/-- **The test map of the pushforward of a graph coefficient, for arbitrary squares.** -/
theorem kernelTest_graphPushforwardCoeff_of_squares (e₁ : s ≫ p₁ = 𝟙 X) (e₂ : h = s ≫ p₂)
    (e₁' : s' ≫ p₁' = 𝟙 T) (e₂' : h' = s' ≫ p₂') (wsq : f ≫ s = s' ≫ q)
    (wq₁ : q ≫ p₁ = p₁' ≫ f) (wq₂ : q ≫ p₂ = p₂' ≫ f) (w : h' ≫ f = f ≫ h)
    (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (ψ' : (L((h')^*[ModuleCat.{u + 1} Λ])).obj M ⟶ M) :
    (R(p₁)_![ModuleCat.{u + 1} Λ]).map (projectionIsoApp Λ s (𝟙_ _)
          ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))).hom ≫
        (rightDerivedLowerShriekSectionIso Λ s p₁ e₁).hom.app _ ≫
        (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) _ _).hom ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s p₂ h e₂).inv.app
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ≫
        graphPushforwardCoeff w ψ' =
      (R(p₁)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).map
            ((R(s)_![ModuleCat.{u + 1} Λ]).map
                ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app (𝟙_ _) ≫
                  (R((f)_*[ModuleCat.{u + 1} Λ])).map
                    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom) ≫
              (rightDerivedLowerStarLowerShriekSquare Λ wsq).app (𝟙_ _))).app _) ≫
        kernelTransportOfSquares f q p₁ p₂ p₁' p₂' wq₁ wq₂ M
          ((R(p₁')_![ModuleCat.{u + 1} Λ]).map
              (projectionIsoApp Λ s' (𝟙_ _) ((L((p₂')^*[ModuleCat.{u + 1} Λ])).obj M)).hom ≫
            (rightDerivedLowerShriekSectionIso Λ s' p₁' e₁').hom.app _ ≫
            (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) _ _).hom ≫
            (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' p₂' h' e₂').inv.app M ≫ ψ') := by
  sorry

end Main

end AlgebraicGeometry.Etale
