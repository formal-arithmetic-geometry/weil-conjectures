/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothTensorCompositionEquation
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelTransport
import WeilConjectures.Tactic.HEqCongr
import WeilConjectures.Tactic.TransportExact

/-!
# Projection formulas, sections and commutative squares

Coherences between the six operations used to compute test maps of graph coefficients: the
isomorphism `Rs_! ⋙ Rp_! ≅ 𝟭` of a section `s` of `p`
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekSectionIso`), the projection formula of a proper
morphism against the unit of `Lf^* ⊣ Rf_*`, the coherence of the derived pullbacks of a graph
square, the compatibility of the projection formulas with the composition law of a commutative
square (`AlgebraicGeometry.Etale.projectionIsoApp_rightDerivedLowerShriekSquareIso`) and the cube
of the sections (`AlgebraicGeometry.Etale.rightDerivedLowerShriekSquareIso_sectionIso`).

## Implementation details

Statements mixing `-⊗ᴸ-` with `⊗`, or objects `(F ⋙ G).obj A` with `G.obj (F.obj A)`, are deduced
from their counterparts with `transport_exact` or `heq_congr`, or from abstract forms over arbitrary
categories (`CategoryTheory.Adjunction.unit_projection_comp_of_iso`), so that the kernel does not
compare the two spellings inside large terms.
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

/-- The projection formula of a right adjoint `G ≅ Lsh` against the unit of the adjunction, for
abstract categories, functors and tensor bifunctors. -/
lemma _root_.CategoryTheory.Adjunction.unit_projection_comp_of_iso {C D : Type*} [Category C]
    [Category D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (TC : C ⥤ C ⥤ C) (TD : D ⥤ D ⥤ D)
    {oneC : C} {oneD : D} (u : F.obj oneC ⟶ oneD)
    (lamC : ∀ N, (TC.obj oneC).obj N ≅ N) (lamD : ∀ N, (TD.obj oneD).obj N ≅ N)
    (cmp : ∀ A B, F.obj ((TC.obj A).obj B) ⟶ (TD.obj (F.obj A)).obj (F.obj B))
    (hcmp : ∀ {A A'} (x : A ⟶ A') B,
      F.map ((TC.map x).app B) ≫ cmp A' B = cmp A B ≫ (TD.map (F.map x)).app (F.obj B))
    (hU : ∀ N, cmp oneC N ≫ (TD.map u).app _ ≫ (lamD _).hom = F.map (lamC N).hom)
    {Lsh : D ⥤ C} (ι : Lsh ≅ G)
    (PF : ∀ K L, (TC.obj (Lsh.obj K)).obj L ⟶ Lsh.obj ((TD.obj K).obj (F.obj L)))
    (hPF : ∀ K L, PF K L ≫ ι.hom.app _ = (TC.map (ι.hom.app K)).app L ≫
      adj.homEquiv _ _ (cmp (G.obj K) L ≫ (TD.map (adj.counit.app K)).app (F.obj L)))
    (N : C) {B : D} (g : (TD.obj oneD).obj (F.obj N) ⟶ B) :
    (TC.map (adj.unit.app oneC ≫ G.map u ≫ ι.inv.app oneD)).app N ≫ PF oneD N ≫
        Lsh.map g ≫ ι.hom.app B =
      (lamC N).hom ≫ adj.unit.app N ≫ G.map ((lamD _).inv ≫ g) := by
  have h1 := ι.hom.naturality g
  rw [h1, reassoc_of% (hPF oneD N), ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    Adjunction.homEquiv_unit, Category.assoc, ← G.map_comp]
  dsimp only [Functor.id_obj]
  have hu : F.map (adj.unit.app oneC) ≫ F.map (G.map u) ≫ adj.counit.app oneD = u := by
    simp
  have key : F.map ((TC.map (adj.unit.app oneC ≫ G.map u)).app N) ≫ cmp _ N ≫
      (TD.map (adj.counit.app oneD)).app _ ≫ g = F.map (lamC N).hom ≫ (lamD _).inv ≫ g := by
    rw [← hU N, reassoc_of% (hcmp _ N), Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    simp only [F.map_comp, Category.assoc, hu]
    rfl
  rw [← adj.unit_naturality_assoc, ← adj.unit_naturality_assoc, ← G.map_comp, ← G.map_comp]
  simp only [Category.assoc] at key ⊢
  rw [key]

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
  have H₃ := fun K L ↦ projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar
    (ModuleCat.{u + 1} Λ) f K L
  simp only [rightDerivedLowerStarProjectionMap_app_app] at H₃
  transport_exact (Adjunction.unit_projection_comp_of_iso
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
    (-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ])
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom
    (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X)
    (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) T)
    (fun A B ↦ ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) f).app A).app B)
    (fun x B ↦ by
      transport_exact NatTrans.congr_app
        ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) f).naturality x) B)
    (fun N ↦ by
      transport_exact leftDerivedUpperStarTensorComparison_leftUnitor_hom (ModuleCat.{u + 1} Λ) f N)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f)
    (fun K L ↦ (projectionIsoApp Λ f K L).hom) (fun K L ↦ by transport_exact H₃ K L) N g)

end Proper

/-! ### The coherence of the pullbacks -/

section Pullback

variable {X T P P' : Scheme.{u}} (f : T ⟶ X) (s : X ⟶ P) (s' : T ⟶ P') (q : P' ⟶ P)
  (p₂ : P ⟶ X) (p₂' : P' ⟶ T) (h : X ⟶ X) (h' : T ⟶ T)

omit [Finite Λ] in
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

/-- **The projection formulas compose**: the projection formulas of `g` and `f` after the
composition isomorphism `R(f ≫ g)_! ≅ Rg_! Rf_!` are the projection formula of `f ≫ g` followed
by the composition isomorphisms (`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_`
`projectionCompCompatible`, spelled with `projectionIsoApp` and `-⊗ᴸ-`). -/
lemma projectionIsoApp_comp_compatible {T X P : Scheme.{u}} (f : T ⟶ X) (g : X ⟶ P)
    [HasCompactification f] [HasCompactification g] [HasCompactification (f ≫ g)]
    [QuasiCompact f] [QuasiCompact (f ≫ g)]
    (A : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (L : DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekCompIso Λ f g).hom.app A)).app L ≫
        (projectionIsoApp Λ g ((R(f)_![ModuleCat.{u + 1} Λ]).obj A) L).hom ≫
        (R(g)_![ModuleCat.{u + 1} Λ]).map
          (projectionIsoApp Λ f A ((L((g)^*[ModuleCat.{u + 1} Λ])).obj L)).hom =
      (projectionIsoApp Λ (f ≫ g) A L).hom ≫
        (rightDerivedLowerShriekCompIso Λ f g).hom.app _ ≫
        (R(g)_![ModuleCat.{u + 1} Λ]).map ((R(f)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).obj A).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f g).hom.app L))) := by
  -- The statement of `rightDerivedLowerShriekCompIso_projectionCompCompatible` is spelled with
  -- `Rf_!(c)`, `⊗` and `projectionMap`; the kernel compares the two spellings only along a
  -- congruence proof.
  have H := (rightDerivedLowerShriekCompIso_projectionCompCompatible Λ f g).comp A L
  refine cast ?_ H
  heq_congr

variable {X T P P' : Scheme.{u}} {f : T ⟶ X} {s : X ⟶ P} {s' : T ⟶ P'} {q : P' ⟶ P}
  [HasCompactification f] [HasCompactification s] [HasCompactification s'] [HasCompactification q]
  [HasCompactification (f ≫ s)] [HasCompactification (s' ≫ q)] [QuasiCompact f]
  [QuasiCompact (f ≫ s)] [QuasiCompact s'] [QuasiCompact (s' ≫ q)]

omit [HasCompactification s'] [HasCompactification q] [HasCompactification (s' ≫ q)]
  [QuasiCompact s'] [QuasiCompact (s' ≫ q)] in
/-- The projection formulas of `s` and `f` compose to the projection formula of `f ≫ s`, through
the composition isomorphisms `R(f ≫ s)_! ≅ Rs_! Rf_!` and `L(f ≫ s)^* ≅ Lf^* Ls^*`. -/
lemma projectionIsoApp_comp_map_projectionIsoApp
    (A : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (L : DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (projectionIsoApp Λ s ((R(f)_![ModuleCat.{u + 1} Λ]).obj A) L).hom ≫
        (R(s)_![ModuleCat.{u + 1} Λ]).map
          (projectionIsoApp Λ f A ((L((s)^*[ModuleCat.{u + 1} Λ])).obj L)).hom =
      ((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekCompIso Λ f s).inv.app A)).app L ≫
        (projectionIsoApp Λ (f ≫ s) A L).hom ≫
        (rightDerivedLowerShriekCompIso Λ f s).hom.app _ ≫
        (R(s)_![ModuleCat.{u + 1} Λ]).map ((R(f)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).obj A).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f s).hom.app L))) := by
  have H := projectionIsoApp_comp_compatible (Λ := Λ) f s A L
  rw [← cancel_epi (((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).map
    ((rightDerivedLowerShriekCompIso Λ f s).hom.app A)).app L), ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]
  exact H

omit [HasCompactification f] [HasCompactification s] [HasCompactification (f ≫ s)]
  [QuasiCompact f] [QuasiCompact (f ≫ s)] in
/-- The projection formulas of `q` and `s'` compose to the projection formula of `g = s' ≫ q`,
through the composition isomorphisms `Rg_! = R(s' ≫ q)_! ≅ Rq_! Rs'_!` and
`Lg^* ≅ Ls'^* Lq^*`. -/
lemma projectionIsoApp_comp_map_projectionIsoApp_of_eq {g : T ⟶ P} (w : g = s' ≫ q)
    [HasCompactification g]
    (A : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (L : DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekCongrIso Λ w).hom.app A ≫
          (rightDerivedLowerShriekCompIso Λ s' q).hom.app A)).app L ≫
        (projectionIsoApp Λ q ((R(s')_![ModuleCat.{u + 1} Λ]).obj A) L).hom ≫
        (R(q)_![ModuleCat.{u + 1} Λ]).map
          (projectionIsoApp Λ s' A ((L((q)^*[ModuleCat.{u + 1} Λ])).obj L)).hom =
      (projectionIsoApp Λ g A L).hom ≫
        (rightDerivedLowerShriekCongrIso Λ w).hom.app _ ≫
        (rightDerivedLowerShriekCompIso Λ s' q).hom.app _ ≫
        (R(q)_![ModuleCat.{u + 1} Λ]).map ((R(s')_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).obj A).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' q g w).hom.app L))) := by
  subst w
  simp only [rightDerivedLowerShriekCongrIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]
  exact projectionIsoApp_comp_compatible (Λ := Λ) s' q A L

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
  rw [reassoc_of% (projectionIsoApp_comp_map_projectionIsoApp (Λ := Λ) (f := f) (s := s) A L)]
  have H := projectionIsoApp_comp_map_projectionIsoApp_of_eq (Λ := Λ) wsq A L
  have n1 : ∀ {a b} (y : a ⟶ b), (R(s)_![ModuleCat.{u + 1} Λ]).map
      ((R(f)_![ModuleCat.{u + 1} Λ]).map y) ≫ (rightDerivedLowerShriekCompIso Λ f s).inv.app b =
      (rightDerivedLowerShriekCompIso Λ f s).inv.app a ≫ (R(f ≫ s)_![ModuleCat.{u + 1} Λ]).map y :=
    fun y ↦ (rightDerivedLowerShriekCompIso Λ f s).inv.naturality y
  have n2 : ∀ {a b} (y : a ⟶ b), (R(f ≫ s)_![ModuleCat.{u + 1} Λ]).map y ≫
      (rightDerivedLowerShriekCongrIso Λ wsq).hom.app b =
      (rightDerivedLowerShriekCongrIso Λ wsq).hom.app a ≫
        (R(s' ≫ q)_![ModuleCat.{u + 1} Λ]).map y :=
    fun y ↦ (rightDerivedLowerShriekCongrIso Λ wsq).hom.naturality y
  have n3 : ∀ {a b} (y : a ⟶ b), (R(s' ≫ q)_![ModuleCat.{u + 1} Λ]).map y ≫
      (rightDerivedLowerShriekCompIso Λ s' q).hom.app b =
      (rightDerivedLowerShriekCompIso Λ s' q).hom.app a ≫
        (R(q)_![ModuleCat.{u + 1} Λ]).map ((R(s')_![ModuleCat.{u + 1} Λ]).map y) :=
    fun y ↦ (rightDerivedLowerShriekCompIso Λ s' q).hom.naturality y
  simp only [rightDerivedLowerShriekSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.map_comp, Category.assoc] at H ⊢
  rw [H, reassoc_of% (n1 _), Iso.hom_inv_id_app_assoc, reassoc_of% (n2 _), reassoc_of% (n3 _),
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id_app_assoc]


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
        (rightDerivedLowerShriekSquareIso Λ wq₁).hom.app
          ((R(s')_![ModuleCat.{u + 1} Λ]).obj B) ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekSectionIso Λ s' p₁' e₁').hom.app B) =
      (rightDerivedLowerShriekSectionIso Λ s p₁ e₁).hom.app
        ((R(f)_![ModuleCat.{u + 1} Λ]).obj B) := by
  have h₁ : f ≫ s ≫ p₁ = f := by rw [e₁, Category.comp_id]
  have h₂ : (f ≫ s) ≫ p₁ = f := by rw [Category.assoc, h₁]
  have h₃ : (s' ≫ q) ≫ p₁ = f := by rw [← wsq, h₂]
  have h₄ : s' ≫ q ≫ p₁ = f := by rw [← Category.assoc, h₃]
  have h₅ : s' ≫ p₁' ≫ f = f := by rw [← wq₁, h₄]
  have h₆ : (s' ≫ p₁') ≫ f = f := by rw [Category.assoc, h₅]
  have h₇ : 𝟙 T ≫ f = f := Category.id_comp f
  have h₈ : f ≫ 𝟙 X = f := Category.comp_id f
  have : HasCompactification (f ≫ s ≫ p₁) := .of_eq h₁.symm
  have : HasCompactification ((f ≫ s) ≫ p₁) := .of_eq h₂.symm
  have : HasCompactification (s' ≫ q ≫ p₁) := .of_eq h₄.symm
  have : HasCompactification ((s' ≫ q) ≫ p₁) := .of_eq h₃.symm
  have : HasCompactification (s' ≫ p₁' ≫ f) := .of_eq h₅.symm
  have : HasCompactification ((s' ≫ p₁') ≫ f) := .of_eq h₆.symm
  have : HasCompactification (𝟙 T ≫ f) := .of_eq h₇.symm
  have : HasCompactification (f ≫ 𝟙 X) := .of_eq h₈.symm
  have : QuasiCompact (f ≫ s ≫ p₁) := by rw [h₁]; infer_instance
  have : QuasiCompact ((f ≫ s) ≫ p₁) := by rw [h₂]; infer_instance
  have : QuasiCompact (s' ≫ q ≫ p₁) := by rw [h₄]; infer_instance
  have : QuasiCompact ((s' ≫ q) ≫ p₁) := by rw [h₃]; infer_instance
  have : QuasiCompact (s' ≫ p₁' ≫ f) := by rw [h₅]; infer_instance
  have : QuasiCompact ((s' ≫ p₁') ≫ f) := by rw [h₆]; infer_instance
  have : QuasiCompact (𝟙 T ≫ f) := by rw [h₇]; infer_instance
  have : QuasiCompact (f ≫ 𝟙 X) := by rw [h₈]; infer_instance
  rw [← cancel_epi ((rightDerivedLowerShriekCongrIso Λ h₁).inv.app B ≫
    (rightDerivedLowerShriekCompIso Λ f (s ≫ p₁)).hom.app B ≫
    (rightDerivedLowerShriekCompIso Λ s p₁).hom.app ((R(f)_![ModuleCat.{u + 1} Λ]).obj B))]
  trans 𝟙 _
  · simp only [rightDerivedLowerShriekSquareIso, rightDerivedLowerShriekSectionIso,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
    rw [rightDerivedLowerShriekCompIso_hom_app_comp_hom_app_of_eq_assoc Λ B f s p₁ h₁ h₂,
      Iso.hom_inv_id_app_map_assoc,
      rightDerivedLowerShriekCompIso_hom_app_comp_map_congrIso_hom_app_assoc Λ B p₁ wsq h₂ h₃,
      ← rightDerivedLowerShriekCompIso_hom_app_comp_hom_app_of_eq_assoc Λ B s' q p₁ h₄ h₃,
      Iso.hom_inv_id_app_assoc,
      rightDerivedLowerShriekCompIso_hom_app_comp_congrIso_hom_app_assoc Λ B s' wq₁ h₄ h₅,
      rightDerivedLowerShriekCompIso_hom_app_comp_hom_app_of_eq_assoc Λ B s' p₁' f h₅ h₆,
      Iso.hom_inv_id_app_map_assoc,
      rightDerivedLowerShriekCompIso_hom_app_comp_map_congrIso_hom_app_assoc Λ B f e₁' h₆ h₇,
      rightDerivedLowerShriekCompIso_id_left_hom_app]
    exact Iso.inv_hom_id_app _ _
  · simp only [rightDerivedLowerShriekSectionIso, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [rightDerivedLowerShriekCompIso_hom_app_comp_congrIso_hom_app_assoc Λ B f e₁ h₁ h₈,
      rightDerivedLowerShriekCompIso_id_right_hom_app]
    exact (Iso.inv_hom_id_app _ _).symm

end Cube

end AlgebraicGeometry.Etale
