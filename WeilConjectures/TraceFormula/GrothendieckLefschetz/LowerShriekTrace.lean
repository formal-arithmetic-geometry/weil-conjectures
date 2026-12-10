/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.DualBaseChangeCounit
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PushforwardComp

/-!
# The trace along the lower shriek and the cube of composition laws, finite coefficients

For a morphism `x : X ⟶ Y` over `S` admitting a compactification, the *trace*
`t_x : Rx_! ω_X ⟶ ω_Y` of the dualizing complexes
(`AlgebraicGeometry.Etale.lowerShriekDualizingComplexTrace`) is the exceptional adjoint of
`ω_X ≅ Rx^! ω_Y`. For proper `x` it is the trace `τ_x` read through `Rx_! ≅ Rx_*`
(`AlgebraicGeometry.Etale.dualizingComplexTrace_eq_lowerShriekDualizingComplexTrace`), and the
traces are compatible with composition: `t_{x ≫ y} = t_y ∘ Ry_! t_x`
(`AlgebraicGeometry.Etale.lowerShriekDualizingComplexTrace_comp`).

For a map `(φ, g, f, q)` of commutative squares `ι' ≫ c' = d' ≫ Δ'` and `ι ≫ c = d ≫ Δ`, the two
isomorphisms `Rc_! Rg_! Rι'_! ≅ RΔ_! R(φ ≫ d)_!` built from the composition laws of the lower
shriek agree (`AlgebraicGeometry.Etale.rightDerivedLowerShriekSquareIso_cube`), and so do the two
maps `Rc_! Rg_! Rι'_! ω ⟶ RΔ_! ω` built from the composition laws and the traces
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekSquareIso_trace_cube`).

## Implementation details

The cube of composition laws is proved by precomposing both sides with the isomorphism
`R(ι' ≫ g ≫ c)_! ≅ Rc_! Rg_! Rι'_!` and moving it through both sides, by the associativity of the
composition isomorphisms (`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_assoc_app`) and
by absorbing the congruence isomorphisms into the composition isomorphisms.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-! ### The trace along the lower shriek -/

section Trace

/-- The *trace* `t_x : Rx_! ω_{a_X} ⟶ ω_{a_Y}` of the dualizing complexes along `x : X ⟶ Y` over
`S`, for `x ≫ a_Y = a_X`: the identification `ω_{a_X} = ω_{x ≫ a_Y} ≅ Rx^! ω_{a_Y}` followed by
the counit of `Rx_! ⊣ Rx^!`. -/
noncomputable def lowerShriekDualizingComplexTrace {X Y S : Scheme.{u}} (x : X ⟶ Y) (aY : Y ⟶ S)
    {aX : X ⟶ S} [HasCompactification x] [HasCompactification aY] [HasCompactification aX]
    [HasCompactification (x ≫ aY)] [QuasiCompact (x ≫ aY)] (h : x ≫ aY = aX) :
    (R(x)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ aX) ⟶ dualizingComplex Λ aY :=
  (R(x)_![ModuleCat.{u + 1} Λ]).map (eqToHom (dualizingComplex_eq_of_eq Λ h.symm) ≫
      (rightDerivedUpperShriekDualizingComplexIso Λ x aY
        (rightDerivedLowerShriekCompIso Λ x aY)).inv) ≫
    (rightDerivedUpperShriekAdjunction Λ x).counit.app (dualizingComplex Λ aY)

lemma lowerShriekDualizingComplexTrace_eq_map_comp_counit {X Y S : Scheme.{u}} (x : X ⟶ Y)
    (aY : Y ⟶ S) [HasCompactification x] [HasCompactification aY] [HasCompactification (x ≫ aY)]
    [QuasiCompact (x ≫ aY)] :
    lowerShriekDualizingComplexTrace Λ x aY rfl =
      (R(x)_![ModuleCat.{u + 1} Λ]).map (rightDerivedUpperShriekDualizingComplexIso Λ x aY
        (rightDerivedLowerShriekCompIso Λ x aY)).inv ≫
      (rightDerivedUpperShriekAdjunction Λ x).counit.app (dualizingComplex Λ aY) := by
  simp [lowerShriekDualizingComplexTrace]

/-- The trace `τ_x` of a proper morphism is the trace along the lower shriek, read through
`Rx_! ≅ Rx_*`. -/
lemma dualizingComplexTrace_eq_lowerShriekDualizingComplexTrace {X Y S : Scheme.{u}} (x : X ⟶ Y)
    [IsProper x] (aY : Y ⟶ S) {aX : X ⟶ S} [HasCompactification aY] [HasCompactification aX]
    [HasCompactification (x ≫ aY)] [QuasiCompact (x ≫ aY)] (h : x ≫ aY = aX) :
    dualizingComplexTrace Λ x aY h =
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) x).inv.app _ ≫
        lowerShriekDualizingComplexTrace Λ x aY h := by
  have := (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) x).inv.naturality
    (eqToHom (dualizingComplex_eq_of_eq Λ h.symm))
  simp only [dualizingComplexTrace, lowerShriekDualizingComplexTrace, Functor.map_comp,
    reassoc_of% this, Category.assoc]

/-- **The traces are compatible with composition**: `t_{x ≫ y} = t_y ∘ Ry_! t_x`, read through
`R(x ≫ y)_! ≅ Rx_! ⋙ Ry_!`. -/
theorem lowerShriekDualizingComplexTrace_comp {A B C S : Scheme.{u}} (x : A ⟶ B) (y : B ⟶ C)
    (aC : C ⟶ S) {aB : B ⟶ S} {aA : A ⟶ S} [HasCompactification x] [HasCompactification y]
    [HasCompactification aC] [HasCompactification aB] [HasCompactification aA]
    [HasCompactification (x ≫ y)] [QuasiCompact (x ≫ y)]
    [HasCompactification (x ≫ aB)] [QuasiCompact (x ≫ aB)]
    [HasCompactification (y ≫ aC)] [QuasiCompact (y ≫ aC)]
    [HasCompactification ((x ≫ y) ≫ aC)] [QuasiCompact ((x ≫ y) ≫ aC)] [QuasiCompact y]
    [QuasiCompact aC] (hx : x ≫ aB = aA) (hy : y ≫ aC = aB) (h : (x ≫ y) ≫ aC = aA) :
    (rightDerivedLowerShriekCompIso Λ x y).hom.app (dualizingComplex Λ aA) ≫
        (R(y)_![ModuleCat.{u + 1} Λ]).map (lowerShriekDualizingComplexTrace Λ x aB hx) ≫
        lowerShriekDualizingComplexTrace Λ y aC hy =
      lowerShriekDualizingComplexTrace Λ (x ≫ y) aC h := by
  subst hx hy
  have : QuasiCompact x := .of_comp x y
  have key := lowerShriekComp_dualizingComplexComp_counit_aux
    (rightDerivedUpperShriekAdjunction Λ x) (rightDerivedUpperShriekAdjunction Λ y)
    (rightDerivedUpperShriekAdjunction Λ (x ≫ y)) (rightDerivedLowerShriekCompIso Λ x y)
    (rightDerivedUpperShriekDualizingComplexIso Λ x (y ≫ aC)
      (rightDerivedLowerShriekCompIso Λ x (y ≫ aC)))
    (rightDerivedUpperShriekDualizingComplexIso Λ y aC (rightDerivedLowerShriekCompIso Λ y aC))
    (rightDerivedUpperShriekDualizingComplexIso Λ (x ≫ y) aC
        (rightDerivedLowerShriekCompIso Λ (x ≫ y) aC) ≪≫
      eqToIso (dualizingComplex_eq_of_eq Λ (Category.assoc x y aC)))
    (by rw [rightDerivedUpperShriekDualizingComplexIso_assoc]; simp)
  simp only [lowerShriekDualizingComplexTrace, eqToHom_refl, Category.id_comp, Functor.map_comp,
    Category.assoc, Iso.trans_inv, eqToIso.inv] at key ⊢
  exact key

/-- The trace along the lower shriek only depends on the morphism. -/
lemma rightDerivedLowerShriekCongrIso_hom_app_comp_lowerShriekDualizingComplexTrace
    {A B S : Scheme.{u}} {x x' : A ⟶ B} (e : x = x') (aB : B ⟶ S) {aA : A ⟶ S}
    [HasCompactification x] [HasCompactification x'] [HasCompactification aB]
    [HasCompactification aA] [HasCompactification (x ≫ aB)] [QuasiCompact (x ≫ aB)]
    [HasCompactification (x' ≫ aB)] [QuasiCompact (x' ≫ aB)] (h : x ≫ aB = aA)
    (h' : x' ≫ aB = aA) :
    (rightDerivedLowerShriekCongrIso Λ e).hom.app (dualizingComplex Λ aA) ≫
        lowerShriekDualizingComplexTrace Λ x' aB h' =
      lowerShriekDualizingComplexTrace Λ x aB h := by
  subst e
  simp

end Trace

/-! ### The composition isomorphisms of the direct images of proper morphisms -/

section LowerStar

variable {A B D : Scheme.{u}} (u₁ : A ⟶ B) (u₂ : B ⟶ D) (v : A ⟶ D) (h : u₁ ≫ u₂ = v)
  [IsProper u₁] [IsProper u₂] [IsProper v]
  (M : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The composition isomorphism `Ru₂_* Ru₁_* ≅ Rv_*` of the direct images, through the lower
shriek. -/
lemma rightDerivedLowerStarCompIsoOfComp_inv_app_eq :
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) u₁ u₂ v h).inv.app M =
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ v).inv.app M ≫
        (rightDerivedLowerShriekCongrIso Λ h).inv.app M ≫
        (rightDerivedLowerShriekCompIso Λ u₁ u₂).hom.app M ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar _ u₂).hom.app
          ((R(u₁)_![ModuleCat.{u + 1} Λ]).obj M) ≫
        (R((u₂)_*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar _ u₁).hom.app M) := by
  rw [rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar_of_eq Λ u₁ u₂ v h M,
    Iso.inv_hom_id_app_assoc]

/-- The composition isomorphism `Ru₂_* Ru₁_* ≅ Rv_*` of the direct images, through the lower
shriek. -/
lemma rightDerivedLowerStarCompIsoOfComp_hom_app_eq :
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) u₁ u₂ v h).hom.app M =
      (R((u₂)_*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar _ u₁).inv.app M) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar _ u₂).inv.app
          ((R(u₁)_![ModuleCat.{u + 1} Λ]).obj M) ≫
        (rightDerivedLowerShriekCompIso Λ u₁ u₂).inv.app M ≫
        (rightDerivedLowerShriekCongrIso Λ h).hom.app M ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar _ v).hom.app M := by
  rw [← cancel_epi ((rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) u₁ u₂ v h).inv.app M),
    Iso.inv_hom_id_app, rightDerivedLowerStarCompIsoOfComp_inv_app_eq]
  simp only [Category.assoc, Iso.hom_inv_id_app_map_assoc, Iso.hom_inv_id_app_assoc]
  simp

end LowerStar

/-! ### Coherence of the composition isomorphisms of the lower shriek -/

section Coherence

variable {X Y Z T : Scheme.{u}}
  (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- A congruence on the second factor is absorbed by the composition isomorphism. -/
@[reassoc]
lemma rightDerivedLowerShriekCompIso_hom_app_comp_congrIso_hom_app {N : X ⟶ Z} (x : X ⟶ Y)
    {y y' : Y ⟶ Z} (e : y = y') (h : x ≫ y = N) (h' : x ≫ y' = N) [HasCompactification x]
    [HasCompactification y] [HasCompactification y'] [HasCompactification N]
    [HasCompactification (x ≫ y)] [QuasiCompact (x ≫ y)] [HasCompactification (x ≫ y')]
    [QuasiCompact (x ≫ y')] :
    (rightDerivedLowerShriekCongrIso Λ h).inv.app M ≫
        (rightDerivedLowerShriekCompIso Λ x y).hom.app M ≫
        (rightDerivedLowerShriekCongrIso Λ e).hom.app ((R(x)_![ModuleCat.{u + 1} Λ]).obj M) =
      (rightDerivedLowerShriekCongrIso Λ h').inv.app M ≫
        (rightDerivedLowerShriekCompIso Λ x y').hom.app M := by
  subst e
  simp

/-- An inverse congruence on the second factor is absorbed by the composition isomorphism. -/
@[reassoc]
lemma rightDerivedLowerShriekCompIso_hom_app_comp_congrIso_inv_app {N : X ⟶ Z} (x : X ⟶ Y)
    {y y' : Y ⟶ Z} (e : y' = y) (h : x ≫ y = N) (h' : x ≫ y' = N) [HasCompactification x]
    [HasCompactification y] [HasCompactification y'] [HasCompactification N]
    [HasCompactification (x ≫ y)] [QuasiCompact (x ≫ y)] [HasCompactification (x ≫ y')]
    [QuasiCompact (x ≫ y')] :
    (rightDerivedLowerShriekCongrIso Λ h).inv.app M ≫
        (rightDerivedLowerShriekCompIso Λ x y).hom.app M ≫
        (rightDerivedLowerShriekCongrIso Λ e).inv.app ((R(x)_![ModuleCat.{u + 1} Λ]).obj M) =
      (rightDerivedLowerShriekCongrIso Λ h').inv.app M ≫
        (rightDerivedLowerShriekCompIso Λ x y').hom.app M := by
  subst e
  simp

/-- A congruence on the first factor is absorbed by the composition isomorphism. -/
@[reassoc]
lemma rightDerivedLowerShriekCompIso_hom_app_comp_map_congrIso_hom_app {N : X ⟶ Z}
    {x x' : X ⟶ Y} (y : Y ⟶ Z) (e : x = x') (h : x ≫ y = N) (h' : x' ≫ y = N)
    [HasCompactification x] [HasCompactification x'] [HasCompactification y]
    [HasCompactification N] [HasCompactification (x ≫ y)] [QuasiCompact (x ≫ y)]
    [HasCompactification (x' ≫ y)] [QuasiCompact (x' ≫ y)] :
    (rightDerivedLowerShriekCongrIso Λ h).inv.app M ≫
        (rightDerivedLowerShriekCompIso Λ x y).hom.app M ≫
        (R(y)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCongrIso Λ e).hom.app M) =
      (rightDerivedLowerShriekCongrIso Λ h').inv.app M ≫
        (rightDerivedLowerShriekCompIso Λ x' y).hom.app M := by
  subst e
  simp

/-- An inverse congruence on the first factor is absorbed by the composition isomorphism. -/
@[reassoc]
lemma rightDerivedLowerShriekCompIso_hom_app_comp_map_congrIso_inv_app {N : X ⟶ Z}
    {x x' : X ⟶ Y} (y : Y ⟶ Z) (e : x' = x) (h : x ≫ y = N) (h' : x' ≫ y = N)
    [HasCompactification x] [HasCompactification x'] [HasCompactification y]
    [HasCompactification N] [HasCompactification (x ≫ y)] [QuasiCompact (x ≫ y)]
    [HasCompactification (x' ≫ y)] [QuasiCompact (x' ≫ y)] :
    (rightDerivedLowerShriekCongrIso Λ h).inv.app M ≫
        (rightDerivedLowerShriekCompIso Λ x y).hom.app M ≫
        (R(y)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCongrIso Λ e).inv.app M) =
      (rightDerivedLowerShriekCongrIso Λ h').inv.app M ≫
        (rightDerivedLowerShriekCompIso Λ x' y).hom.app M := by
  subst e
  simp

/-- **Associativity of the composition isomorphisms out of `RN_!`** for `x ≫ y ≫ z = N`. -/
@[reassoc]
lemma rightDerivedLowerShriekCompIso_hom_app_comp_hom_app_of_eq {N : X ⟶ T} (x : X ⟶ Y)
    (y : Y ⟶ Z) (z : Z ⟶ T) (h : x ≫ y ≫ z = N) (h' : (x ≫ y) ≫ z = N) [HasCompactification x]
    [HasCompactification y] [HasCompactification z] [HasCompactification N]
    [HasCompactification (x ≫ y)] [HasCompactification (y ≫ z)]
    [HasCompactification (x ≫ y ≫ z)] [HasCompactification ((x ≫ y) ≫ z)] [QuasiCompact x]
    [QuasiCompact y] [QuasiCompact z] [QuasiCompact (x ≫ y)] [QuasiCompact (y ≫ z)]
    [QuasiCompact (x ≫ y ≫ z)] [QuasiCompact ((x ≫ y) ≫ z)] :
    (rightDerivedLowerShriekCongrIso Λ h).inv.app M ≫
        (rightDerivedLowerShriekCompIso Λ x (y ≫ z)).hom.app M ≫
        (rightDerivedLowerShriekCompIso Λ y z).hom.app ((R(x)_![ModuleCat.{u + 1} Λ]).obj M) =
      (rightDerivedLowerShriekCongrIso Λ h').inv.app M ≫
        (rightDerivedLowerShriekCompIso Λ (x ≫ y) z).hom.app M ≫
        (R(z)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ x y).hom.app M) := by
  subst h
  rw [rightDerivedLowerShriekCongrIso_refl, Iso.refl_inv, NatTrans.id_app, Category.id_comp]
  exact (rightDerivedLowerShriekCompIso_assoc_app Λ x y z M).symm

end Coherence

/-! ### The cube of composition laws -/

section Cube

variable {S F' C' T P' F C X P : Scheme.{u}} {ι' : F' ⟶ C'} {d' : F' ⟶ T} {c' : C' ⟶ P'}
  {Δ' : T ⟶ P'} {ι : F ⟶ C} {d : F ⟶ X} {c : C ⟶ P} {Δ : X ⟶ P} {g : C' ⟶ C} {q : P' ⟶ P}
  {f : T ⟶ X} {φ : F' ⟶ F}
  [HasCompactification ι'] [HasCompactification d'] [HasCompactification c']
  [HasCompactification Δ'] [HasCompactification ι] [HasCompactification d]
  [HasCompactification c] [HasCompactification Δ] [HasCompactification g]
  [HasCompactification q] [HasCompactification f] [HasCompactification φ]
  [QuasiCompact ι'] [QuasiCompact d'] [QuasiCompact c'] [QuasiCompact Δ'] [QuasiCompact ι]
  [QuasiCompact d] [QuasiCompact c] [QuasiCompact Δ] [QuasiCompact g] [QuasiCompact q]
  [QuasiCompact f] [QuasiCompact φ]
  [HasCompactification (g ≫ c)] [HasCompactification (c' ≫ q)] [HasCompactification (ι' ≫ c')]
  [HasCompactification (d' ≫ Δ')] [HasCompactification (Δ' ≫ q)] [HasCompactification (f ≫ Δ)]
  [HasCompactification (d' ≫ f)] [HasCompactification (ι' ≫ g)] [HasCompactification (φ ≫ ι)]
  [HasCompactification (ι ≫ c)] [HasCompactification (d ≫ Δ)] [HasCompactification (φ ≫ d)]
  [HasCompactification (ι' ≫ g ≫ c)]

/-- **The cube of composition laws**: for a map `(φ, g, f, q)` of commutative squares
`ι' ≫ c' = d' ≫ Δ'` and `ι ≫ c = d ≫ Δ`, the two isomorphisms
`Rc_! Rg_! Rι'_! ≅ RΔ_! R(φ ≫ d)_!` built from the composition laws agree. -/
lemma rightDerivedLowerShriekSquareIso_cube (wc : g ≫ c = c' ≫ q) (w : ι ≫ c = d ≫ Δ)
    (w' : ι' ≫ c' = d' ≫ Δ') (wΔ : f ≫ Δ = Δ' ≫ q) (wι : φ ≫ ι = ι' ≫ g)
    (wd : φ ≫ d = d' ≫ f)
    (Y : DerivedCategory (Sheaf F'.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekSquareIso Λ wc).hom.app ((R(ι')_![ModuleCat.{u + 1} Λ]).obj Y) ≫
        (R(q)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekSquareIso Λ w').hom.app Y) ≫
        (rightDerivedLowerShriekSquareIso Λ wΔ).inv.app ((R(d')_![ModuleCat.{u + 1} Λ]).obj Y) ≫
        (R(Δ)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ d' f).inv.app Y ≫
          (rightDerivedLowerShriekCongrIso Λ wd).inv.app Y) =
      (R(c)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ ι' g).inv.app Y ≫
          (rightDerivedLowerShriekCongrIso Λ wι).inv.app Y ≫
          (rightDerivedLowerShriekCompIso Λ φ ι).hom.app Y) ≫
        (rightDerivedLowerShriekSquareIso Λ w).hom.app ((R(φ)_![ModuleCat.{u + 1} Λ]).obj Y) ≫
        (R(Δ)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ φ d).inv.app Y) := by
  have e₁ : ι' ≫ c' ≫ q = ι' ≫ g ≫ c := by rw [wc]
  have e₂ : (ι' ≫ c') ≫ q = ι' ≫ g ≫ c := by rw [Category.assoc, wc]
  have e₃ : (d' ≫ Δ') ≫ q = ι' ≫ g ≫ c := by rw [← w', e₂]
  have e₄ : d' ≫ Δ' ≫ q = ι' ≫ g ≫ c := by rw [← Category.assoc, e₃]
  have e₅ : d' ≫ f ≫ Δ = ι' ≫ g ≫ c := by rw [wΔ, e₄]
  have e₆ : (d' ≫ f) ≫ Δ = ι' ≫ g ≫ c := by rw [Category.assoc, e₅]
  have e₇ : (φ ≫ d) ≫ Δ = ι' ≫ g ≫ c := by rw [wd, e₆]
  have e₈ : (ι' ≫ g) ≫ c = ι' ≫ g ≫ c := Category.assoc _ _ _
  have e₉ : (φ ≫ ι) ≫ c = ι' ≫ g ≫ c := by rw [wι, e₈]
  have e₁₀ : φ ≫ ι ≫ c = ι' ≫ g ≫ c := by rw [← Category.assoc, e₉]
  have e₁₁ : φ ≫ d ≫ Δ = ι' ≫ g ≫ c := by rw [← Category.assoc, e₇]
  have : HasCompactification (ι' ≫ c' ≫ q) := .of_eq e₁.symm
  have : HasCompactification ((ι' ≫ c') ≫ q) := .of_eq e₂.symm
  have : HasCompactification ((d' ≫ Δ') ≫ q) := .of_eq e₃.symm
  have : HasCompactification (d' ≫ Δ' ≫ q) := .of_eq e₄.symm
  have : HasCompactification (d' ≫ f ≫ Δ) := .of_eq e₅.symm
  have : HasCompactification ((d' ≫ f) ≫ Δ) := .of_eq e₆.symm
  have : HasCompactification ((φ ≫ d) ≫ Δ) := .of_eq e₇.symm
  have : HasCompactification ((ι' ≫ g) ≫ c) := .of_eq e₈.symm
  have : HasCompactification ((φ ≫ ι) ≫ c) := .of_eq e₉.symm
  have : HasCompactification (φ ≫ ι ≫ c) := .of_eq e₁₀.symm
  have : HasCompactification (φ ≫ d ≫ Δ) := .of_eq e₁₁.symm
  -- Both sides, precomposed with `R(ι' ≫ g ≫ c)_! ≅ Rc_! Rg_! Rι'_!`, are
  -- `R(ι' ≫ g ≫ c)_! = R((φ ≫ d) ≫ Δ)_! ≅ RΔ_! R(φ ≫ d)_!`.
  rw [← cancel_epi ((rightDerivedLowerShriekCongrIso Λ (rfl : ι' ≫ g ≫ c = _)).inv.app Y ≫
    (rightDerivedLowerShriekCompIso Λ ι' (g ≫ c)).hom.app Y ≫
    (rightDerivedLowerShriekCompIso Λ g c).hom.app ((R(ι')_![ModuleCat.{u + 1} Λ]).obj Y))]
  trans (rightDerivedLowerShriekCongrIso Λ e₇).inv.app Y ≫
    (rightDerivedLowerShriekCompIso Λ (φ ≫ d) Δ).hom.app Y
  · simp only [rightDerivedLowerShriekSquareIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, NatTrans.comp_app, Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [rightDerivedLowerShriekCompIso_hom_app_comp_congrIso_hom_app_assoc Λ Y ι' wc rfl e₁,
      rightDerivedLowerShriekCompIso_hom_app_comp_hom_app_of_eq_assoc Λ Y ι' c' q e₁ e₂,
      Iso.hom_inv_id_app_map_assoc,
      rightDerivedLowerShriekCompIso_hom_app_comp_map_congrIso_hom_app_assoc Λ Y q w' e₂ e₃,
      ← rightDerivedLowerShriekCompIso_hom_app_comp_hom_app_of_eq_assoc Λ Y d' Δ' q e₄ e₃,
      Iso.hom_inv_id_app_assoc,
      rightDerivedLowerShriekCompIso_hom_app_comp_congrIso_inv_app_assoc Λ Y d' wΔ e₄ e₅,
      rightDerivedLowerShriekCompIso_hom_app_comp_hom_app_of_eq_assoc Λ Y d' f Δ e₅ e₆,
      Iso.hom_inv_id_app_map_assoc,
      rightDerivedLowerShriekCompIso_hom_app_comp_map_congrIso_inv_app Λ Y Δ wd e₆ e₇]
  · simp only [rightDerivedLowerShriekSquareIso, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Functor.map_comp, Category.assoc]
    rw [rightDerivedLowerShriekCompIso_hom_app_comp_hom_app_of_eq_assoc Λ Y ι' g c rfl e₈,
      Iso.hom_inv_id_app_map_assoc,
      rightDerivedLowerShriekCompIso_hom_app_comp_map_congrIso_inv_app_assoc Λ Y c wι e₈ e₉,
      ← rightDerivedLowerShriekCompIso_hom_app_comp_hom_app_of_eq_assoc Λ Y φ ι c e₁₀ e₉,
      Iso.hom_inv_id_app_assoc,
      rightDerivedLowerShriekCompIso_hom_app_comp_congrIso_hom_app_assoc Λ Y φ w e₁₀ e₁₁,
      rightDerivedLowerShriekCompIso_hom_app_comp_hom_app_of_eq_assoc Λ Y φ d Δ e₁₁ e₇,
      Iso.hom_inv_id_app_map, Category.comp_id]

variable {a : X ⟶ S} {aT : T ⟶ S} [HasCompactification a] [HasCompactification aT]
  [QuasiCompact a] [HasCompactification (d ≫ a)] [QuasiCompact (d ≫ a)]
  [HasCompactification (d' ≫ aT)] [QuasiCompact (d' ≫ aT)] [HasCompactification (f ≫ a)]
  [QuasiCompact (f ≫ a)] [HasCompactification (φ ≫ d ≫ a)] [QuasiCompact (φ ≫ d ≫ a)]

/-- **The trace cube, on lower shrieks**: for a map `(φ, g, f, q)` of commutative squares
`ι' ≫ c' = d' ≫ Δ'` and `ι ≫ c = d ≫ Δ` over `S`, the two maps
`Rc_! Rg_! Rι'_! ω_F' ⟶ RΔ_! ω_X` built from the composition laws and the traces `t_d'`, `t_f`,
resp. `t_φ`, `t_d` agree. -/
theorem rightDerivedLowerShriekSquareIso_trace_cube (wc : g ≫ c = c' ≫ q)
    (w : ι ≫ c = d ≫ Δ) (w' : ι' ≫ c' = d' ≫ Δ') (wΔ : f ≫ Δ = Δ' ≫ q) (wι : φ ≫ ι = ι' ≫ g)
    (wd : φ ≫ d = d' ≫ f) (hf : f ≫ a = aT) (hφ : φ ≫ d ≫ a = d' ≫ aT) :
    (rightDerivedLowerShriekSquareIso Λ wc).hom.app
        ((R(ι')_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ (d' ≫ aT))) ≫
      (R(q)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekSquareIso Λ w').hom.app _ ≫
        (R(Δ')_![ModuleCat.{u + 1} Λ]).map (lowerShriekDualizingComplexTrace Λ d' aT rfl)) ≫
      (rightDerivedLowerShriekSquareIso Λ wΔ).inv.app (dualizingComplex Λ aT) ≫
      (R(Δ)_![ModuleCat.{u + 1} Λ]).map (lowerShriekDualizingComplexTrace Λ f a hf) =
    (R(c)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ ι' g).inv.app _ ≫
        (rightDerivedLowerShriekCongrIso Λ wι).inv.app _ ≫
        (rightDerivedLowerShriekCompIso Λ φ ι).hom.app _ ≫
        (R(ι)_![ModuleCat.{u + 1} Λ]).map (lowerShriekDualizingComplexTrace Λ φ (d ≫ a) hφ)) ≫
      (rightDerivedLowerShriekSquareIso Λ w).hom.app (dualizingComplex Λ (d ≫ a)) ≫
      (R(Δ)_![ModuleCat.{u + 1} Λ]).map (lowerShriekDualizingComplexTrace Λ d a rfl) := by
  have : HasCompactification ((d' ≫ f) ≫ a) := .of_eq (by rw [Category.assoc, hf])
  have : HasCompactification ((φ ≫ d) ≫ a) := .of_eq (by rw [Category.assoc])
  have hφ' : (φ ≫ d) ≫ a = d' ≫ aT := by rw [Category.assoc, hφ]
  have T₁ := lowerShriekDualizingComplexTrace_comp Λ d' f a rfl hf
    (by rw [Category.assoc, hf] : (d' ≫ f) ≫ a = d' ≫ aT)
  have T₂ := lowerShriekDualizingComplexTrace_comp Λ φ d a hφ rfl hφ'
  have T₃ := rightDerivedLowerShriekCongrIso_hom_app_comp_lowerShriekDualizingComplexTrace Λ wd a
    hφ' (by rw [Category.assoc, hf] : (d' ≫ f) ≫ a = d' ≫ aT)
  have n₁ := (rightDerivedLowerShriekSquareIso Λ wΔ).inv.naturality
    (lowerShriekDualizingComplexTrace Λ d' aT rfl)
  have n₂ := (rightDerivedLowerShriekSquareIso Λ w).hom.naturality
    (lowerShriekDualizingComplexTrace Λ φ (d ≫ a) hφ)
  simp only [Functor.comp_map] at n₁ n₂
  -- Both sides are an isomorphism followed by `RΔ_! t_{φ ≫ d}`.
  have hL : (R(f)_![ModuleCat.{u + 1} Λ]).map (lowerShriekDualizingComplexTrace Λ d' aT rfl) ≫
      lowerShriekDualizingComplexTrace Λ f a hf =
      (rightDerivedLowerShriekCompIso Λ d' f).inv.app _ ≫
        (rightDerivedLowerShriekCongrIso Λ wd).inv.app _ ≫
        lowerShriekDualizingComplexTrace Λ (φ ≫ d) a hφ' := by
    rw [← T₃, Iso.inv_hom_id_app_assoc, ← T₁, Iso.inv_hom_id_app_assoc]
  have hR : (R(d)_![ModuleCat.{u + 1} Λ]).map (lowerShriekDualizingComplexTrace Λ φ (d ≫ a) hφ) ≫
      lowerShriekDualizingComplexTrace Λ d a rfl =
      (rightDerivedLowerShriekCompIso Λ φ d).inv.app _ ≫
        lowerShriekDualizingComplexTrace Λ (φ ≫ d) a hφ' := by
    rw [← T₂, Iso.inv_hom_id_app_assoc]
  have hcube := rightDerivedLowerShriekSquareIso_cube Λ wc w w' wΔ wι wd
    (dualizingComplex Λ (d' ≫ aT))
  simp only [Functor.map_comp, Category.assoc] at hcube ⊢
  rw [reassoc_of% n₁, ← Functor.map_comp, hL, reassoc_of% n₂, ← Functor.map_comp, hR]
  simp only [Functor.map_comp]
  rw [reassoc_of% hcube]

end Cube

end AlgebraicGeometry.Etale
