/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.BoundaryDuality
public import WeilConjectures.CategoryTheory.Adjunction.RightAdjointUniqNaturality
import WeilConjectures.Tactic.ExactModProofs

/-!
# Naturality of the exceptional inverse image of an internal hom

For `f : X ⟶ Y` admitting a compactification and finite coefficients, the isomorphism
`Rf^! RHom(M, N) ≅ RHom(Lf^* M, Rf^! N)`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDerivedHomIso`) is natural in `M`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDerivedHomIso_hom_naturality_left`) and in `N`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDerivedHomIso_hom_naturality_right`).
-/

@[expose] public section

universe u

open CategoryTheory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

open _root_.AlgebraicGeometry.Etale.DerivedCategory

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]


variable {X Y : Scheme.{u}} (f : X ⟶ Y) [HasCompactification f]

/-- Pasting three commutative squares `a ≫ b' = b ≫ x`, `x ≫ p' = p ≫ y`, `y ≫ s' = s ≫ t`. -/
private lemma comp_comp_comp_eq_of_squares {C : Type*} [Category* C] {A B B' P P' Q Q' T : C}
    {a : A ⟶ B} {b' : B ⟶ P'} {b : A ⟶ P} {x : P ⟶ P'} {p' : P' ⟶ Q'} {p : P ⟶ Q}
    {y : Q ⟶ Q'} {s' : Q' ⟶ T} {s : Q ⟶ B'} {t : B' ⟶ T}
    (h₁ : a ≫ b' = b ≫ x) (h₂ : x ≫ p' = p ≫ y) (h₃ : y ≫ s' = s ≫ t) :
    a ≫ b' ≫ p' ≫ s' = b ≫ p ≫ s ≫ t := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

/-- The isomorphism `Rf^! RHom(M, N) ≅ RHom(Lf^* M, Rf^! N)` is natural in `M`. -/
@[reassoc]
lemma rightDerivedUpperShriekDerivedHomIso_hom_naturality_left
    {M M' : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (m : M ⟶ M')
    (N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(f)^![Λ]).map ((RHom(Y)[ModuleCat.{u + 1} Λ].map m.op).app N) ≫
        (rightDerivedUpperShriekDerivedHomIso Λ f M N).hom =
      (rightDerivedUpperShriekDerivedHomIso Λ f M' N).hom ≫
        (RHom(X)[ModuleCat.{u + 1} Λ].map ((L((f)^*[ModuleCat.{u + 1} Λ])).map m).op).app
          ((R(f)^![Λ]).obj N) := by
  have := isIso_projectionMap_of_finite Λ f
  dsimp only [rightDerivedUpperShriekDerivedHomIso, Iso.app_hom]
  have key := ParametrizedAdjunction.rightAdjointUniq_comp_hom_app_naturality
    (rightDerivedUpperShriekAdjunction Λ f) (derivedTensorHomAdjunction₂ (ModuleCat.{u + 1} Λ) Y)
    (derivedTensorHomAdjunction₂ (ModuleCat.{u + 1} Λ) X) (L((f)^*[ModuleCat.{u + 1} Λ]))
    (fun (M : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) ↦
        Functor.isoWhiskerLeft (R(f)_![ModuleCat.{u + 1} Λ])
          ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) Y).app M) ≪≫
        (NatIso.ofComponents
            (fun Z ↦ @asIso _ _ _ _ (((projectionMap (ModuleCat.{u + 1} Λ) f).app Z).app M)
              (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _
                (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ this Z) M))
            fun g ↦ NatTrans.congr_app ((projectionMap (ModuleCat.{u + 1} Λ) f).naturality g) M :
          R(f)_![ModuleCat.{u + 1} Λ] ⋙ (derivedTensor (ModuleCat.{u + 1} Λ) Y).flip.obj M ≅
            (derivedTensor (ModuleCat.{u + 1} Λ) X).flip.obj
                ((L((f)^*[ModuleCat.{u + 1} Λ])).obj M) ⋙
              R(f)_![ModuleCat.{u + 1} Λ]) ≪≫
        Functor.isoWhiskerRight
          ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) X).app _).symm
          (R(f)_![ModuleCat.{u + 1} Λ])) (fun m ↦ ?_) m N
  -- the unfolded goal carries the auxiliary proofs of `rightDerivedUpperShriekDerivedHomIso`
  · cast_proofs key
  · ext Z
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.trans_hom,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom, Iso.app_hom,
      Iso.app_inv, Category.assoc]
    exact comp_comp_comp_eq_of_squares
      (NatTrans.naturality_app (derivedTensorBraiding (ModuleCat.{u + 1} Λ) Y).hom _ m)
      (((projectionMap (ModuleCat.{u + 1} Λ) f).app Z).naturality m)
      (((R(f)_![ModuleCat.{u + 1} Λ]).map_comp _ _).symm.trans
        ((congrArg (R(f)_![ModuleCat.{u + 1} Λ]).map
        (NatTrans.naturality_app (derivedTensorBraiding (ModuleCat.{u + 1} Λ) X).inv Z
          ((L((f)^*[ModuleCat.{u + 1} Λ])).map m))).trans
          ((R(f)_![ModuleCat.{u + 1} Λ]).map_comp _ _)))

/-- The isomorphism `Rf^! RHom(M, N) ≅ RHom(Lf^* M, Rf^! N)` is natural in `N`. -/
@[reassoc]
lemma rightDerivedUpperShriekDerivedHomIso_hom_naturality_right
    (M : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {N N' : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (n : N ⟶ N') :
    (R(f)^![Λ]).map ((RHom(Y)[ModuleCat.{u + 1} Λ].obj (op M)).map n) ≫
        (rightDerivedUpperShriekDerivedHomIso Λ f M N').hom =
      (rightDerivedUpperShriekDerivedHomIso Λ f M N).hom ≫
        (RHom(X)[ModuleCat.{u + 1} Λ].obj (op ((L((f)^*[ModuleCat.{u + 1} Λ])).obj M))).map
          ((R(f)^![Λ]).map n) := by
  have := isIso_projectionMap_of_finite Λ f
  dsimp only [rightDerivedUpperShriekDerivedHomIso, Iso.app_hom]
  exact (Adjunction.rightAdjointUniq ((rightDerivedUpperShriekAdjunction Λ f).comp
    (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) M)) _).hom.naturality n

end Etale

end AlgebraicGeometry
