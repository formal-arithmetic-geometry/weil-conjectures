/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ProEtale.Open.ProEtaleOpenCounitSectionLifting
public import WeilConjectures.AlgebraicGeometry.ProEtale.Open.ProEtaleOpenExtensionLocalSupport
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Mayer–Vietoris for extension by zero on pro-étale sheaves of modules

Let `eU : U ⟶ X` and `eV : V ⟶ X` be open immersions and let `W = U ×_X V`, with
`jW = pullback.fst eU eV ≫ eU`. For a pro-étale sheaf of modules `F` on `X`, write
`c_j : j_! j^* F ⟶ F` for the counit of extension by zero.

## Main statements

* `AlgebraicGeometry.ProEtale.openCounit_hom_ext_of_cover`: if `U` and `V` cover `X`, the
  counits `c_U` and `c_V` are jointly epimorphic.
* `AlgebraicGeometry.ProEtale.openCounit_isPullback`: for any morphisms `ψU`, `ψV` with
  `ψU ≫ c_U = c_W` and `ψV ≫ c_V = c_W`, the square formed by `ψU`, `ψV`, `c_U`, `c_V` is a
  pullback square.

## References

* Stacks Project, Tags 00WK and 09AE
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.ProEtale

open Scheme

/-- The sieve on `Q : X.ProEt` of test objects whose structure morphism factors through
`eU` or through `eV`. -/
def openPairSieve {U V X : Scheme.{u}} (eU : U ⟶ X) (eV : V ⟶ X) (Q : X.ProEt) : Sieve Q where
  arrows Z _ := (∃ g : Z.left ⟶ U, g ≫ eU = Z.hom) ∨ ∃ g : Z.left ⟶ V, g ≫ eV = Z.hom
  downward_closed := by
    rintro Z Z' f (⟨g, hg⟩ | ⟨g, hg⟩) k
    · exact Or.inl ⟨k.left ≫ g, by simp [hg]⟩
    · exact Or.inr ⟨k.left ≫ g, by simp [hg]⟩

/-- If two open immersions cover `X`, the sieve of test objects factoring through one of them
is a pro-étale covering sieve. -/
theorem openPairSieve_mem {U V X : Scheme.{u}} (eU : U ⟶ X) (eV : V ⟶ X)
    [IsOpenImmersion eU] [IsOpenImmersion eV] (hcov : eU.opensRange ⊔ eV.opensRange = ⊤)
    (Q : X.ProEt) : openPairSieve eU eV Q ∈ ProEt.topology X Q := by
  let Y : PUnit.{u + 1} ⊕ PUnit.{u + 1} → Scheme.{u} :=
    Sum.elim (fun _ ↦ pullback Q.hom eU) (fun _ ↦ pullback Q.hom eV)
  let j : ∀ i, Y i ⟶ Q.left := fun i ↦ match i with
    | .inl _ => pullback.fst Q.hom eU
    | .inr _ => pullback.fst Q.hom eV
  have : ∀ i, IsOpenImmersion (j i) := by
    rintro (_ | _)
    · exact inferInstanceAs (IsOpenImmersion (pullback.fst Q.hom eU))
    · exact inferInstanceAs (IsOpenImmersion (pullback.fst Q.hom eV))
  refine ProEt.mem_topology_of_openImmersion _ j (fun x ↦ ?_) ?_
  · have hx : Q.hom x ∈ eU.opensRange ⊔ eV.opensRange := hcov ▸ trivial
    rcases hx with hx | hx
    · refine ⟨.inl PUnit.unit, ?_⟩
      exact (Scheme.Pullback.range_fst Q.hom eU).symm ▸ hx
    · refine ⟨.inr PUnit.unit, ?_⟩
      exact (Scheme.Pullback.range_fst Q.hom eV).symm ▸ hx
  · rintro (_ | _)
    · exact Or.inl ⟨pullback.snd Q.hom eU, pullback.condition.symm⟩
    · exact Or.inr ⟨pullback.snd Q.hom eV, pullback.condition.symm⟩

variable (R : Type (u + 1)) [Ring R]

/-- The counit of extension by zero along an open immersion is a monomorphism. -/
theorem mono_openCounit {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (F : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} R)) :
    Mono ((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) j).counit.app F) := by
  apply mono_of_mono_openImmersionLowerShriekAdjunction_unit_app_comp
  rw [Adjunction.right_triangle_components]
  exact ⟨fun _ _ h ↦ by simpa using h⟩

/-- The sections of the counit of extension by zero are injective. -/
theorem injective_openCounit_app {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (F : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} R)) (Q : X.ProEtᵒᵖ) :
    Function.Injective
      (((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) j).counit.app F).hom.app Q) := by
  have := mono_openCounit R j F
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- If the open immersions `eU` and `eV` cover `X`, then the counits of extension by zero along
`eU` and `eV` are jointly epimorphic. -/
theorem openCounit_hom_ext_of_cover {U V X : Scheme.{u}} (eU : U ⟶ X) (eV : V ⟶ X)
    [IsOpenImmersion eU] [IsOpenImmersion eV] (hcov : eU.opensRange ⊔ eV.opensRange = ⊤)
    (F : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} R))
    {G : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} R)} (h h' : F ⟶ G)
    (hU : (openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eU).counit.app F ≫ h =
      (openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eU).counit.app F ≫ h')
    (hV : (openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eV).counit.app F ≫ h =
      (openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eV).counit.app F ≫ h') :
    h = h' := by
  let forgetSheaf := sheafCompose (ProEt.topology X) (forget (ModuleCat.{u + 1} R))
  have hG := (isSheaf_iff_isSheaf_of_type (ProEt.topology X)
    (forgetSheaf.obj G).obj).mp (forgetSheaf.obj G).property
  ext ⟨Q⟩ s
  refine (hG.isSeparated _ (openPairSieve_mem eU eV hcov Q)).ext fun Z f hf ↦ ?_
  have key : G.obj.map f.op (h.hom.app (op Q) s) = G.obj.map f.op (h'.hom.app (op Q) s) := by
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    rcases hf with hZ | hZ
    · have := isIso_openCounit_app_of_factors R eU F Z hZ
      obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso
        (((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eU).counit.app F).hom.app
          (op Z))).surjective (F.obj.map f.op s)
      rw [← ht]
      exact congrArg (fun k ↦ k.hom.app (op Z) t) hU
    · have := isIso_openCounit_app_of_factors R eV F Z hZ
      obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso
        (((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eV).counit.app F).hom.app
          (op Z))).surjective (F.obj.map f.op s)
      rw [← ht]
      exact congrArg (fun k ↦ k.hom.app (op Z) t) hV
  exact key

/-- Let `W = U ×_X V` with `jW = pullback.fst eU eV ≫ eU`. Any factorizations `ψU` and `ψV` of
the counit of extension by zero along `jW` through the counits along `eU` and `eV` form a
pullback square. Sections are compared on a covering on which the test object factors through
both opens, or one of the two given sections vanishes. -/
theorem openCounit_isPullback {U V X : Scheme.{u}} (eU : U ⟶ X) (eV : V ⟶ X)
    [IsOpenImmersion eU] [IsOpenImmersion eV]
    (F : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} R))
    (ψU : (openImmersionLowerShriek (ModuleCat.{u + 1} R) (pullback.fst eU eV ≫ eU)).obj
        ((openImmersionRestriction (ModuleCat.{u + 1} R) (pullback.fst eU eV ≫ eU)).obj F) ⟶
      (openImmersionLowerShriek (ModuleCat.{u + 1} R) eU).obj
        ((openImmersionRestriction (ModuleCat.{u + 1} R) eU).obj F))
    (ψV : (openImmersionLowerShriek (ModuleCat.{u + 1} R) (pullback.fst eU eV ≫ eU)).obj
        ((openImmersionRestriction (ModuleCat.{u + 1} R) (pullback.fst eU eV ≫ eU)).obj F) ⟶
      (openImmersionLowerShriek (ModuleCat.{u + 1} R) eV).obj
        ((openImmersionRestriction (ModuleCat.{u + 1} R) eV).obj F))
    (hψU : ψU ≫ (openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eU).counit.app F =
      (openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R)
        (pullback.fst eU eV ≫ eU)).counit.app F)
    (hψV : ψV ≫ (openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eV).counit.app F =
      (openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R)
        (pullback.fst eU eV ≫ eU)).counit.app F) :
    IsPullback ψU ψV
      ((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eU).counit.app F)
      ((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eV).counit.app F) := by
  have w := hψU.trans hψV.symm
  refine IsPullback.of_map (sheafToPresheaf _ _) w ?_
  refine IsPullback.of_forall_isPullback_app (fun Q ↦ ?_)
  refine IsPullback.of_map (forget (ModuleCat.{u + 1} R))
    (congrArg (fun k ↦ k.hom.app Q) w) ?_
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun k ↦ (forget (ModuleCat.{u + 1} R)).map (k.hom.app Q)) w,
    fun a a' ⟨ha, _⟩ ↦ ?_, fun x y hxy ↦ ?_⟩
  · apply injective_openCounit_app R (pullback.fst eU eV ≫ eU) F Q
    have h₁ := congrArg (fun k ↦ k.hom.app Q a) hψU
    have h₂ := congrArg (fun k ↦ k.hom.app Q a') hψU
    dsimp at h₁ h₂ ha
    exact h₁.symm.trans ((congrArg (fun z ↦
      ((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eU).counit.app F).hom.app Q z)
      ha).trans h₂)
  · obtain ⟨Q⟩ := Q
    obtain ⟨SX, hSX, hX⟩ := openExtension_localSupport R eU
      ((openImmersionRestriction (ModuleCat.{u + 1} R) eU).obj F) Q x
    obtain ⟨SY, hSY, hY⟩ := openExtension_localSupport R eV
      ((openImmersionRestriction (ModuleCat.{u + 1} R) eV).obj F) Q y
    dsimp at hxy
    have hloc (Z : X.ProEt) (f : Z ⟶ Q) (hf : (SX ⊓ SY).arrows f) :
        (∃ g : Z.left ⟶ pullback eU eV, g ≫ pullback.fst eU eV ≫ eU = Z.hom) ∨
          F.obj.map f.op
            (((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eU).counit.app F).hom.app
              (op Q) x) = 0 := by
      obtain ⟨hfX, hfY⟩ := hf
      rcases hX Z f hfX with ⟨gU, hgU⟩ | hx0
      · rcases hY Z f hfY with ⟨gV, hgV⟩ | hy0
        · exact Or.inl ⟨pullback.lift gU gV (hgU.trans hgV.symm), by simp [hgU]⟩
        · exact Or.inr ((congrArg (F.obj.map f.op) hxy).trans
            ((NatTrans.naturality_apply
              ((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eV).counit.app F).hom
              f.op y).symm.trans
              ((congrArg (fun z ↦ ((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R)
                eV).counit.app F).hom.app (op Z) z) hy0).trans (map_zero _))))
      · exact Or.inr ((NatTrans.naturality_apply
          ((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eU).counit.app F).hom
          f.op x).symm.trans
          ((congrArg (fun z ↦ ((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R)
            eU).counit.app F).hom.app (op Z) z) hx0).trans (map_zero _)))
    obtain ⟨t, ht⟩ := openCounit_section_lift R (pullback.fst eU eV ≫ eU) F Q
      (((openImmersionLowerShriekAdjunction (ModuleCat.{u + 1} R) eU).counit.app F).hom.app
        (op Q) x) (SX ⊓ SY) ((ProEt.topology X).intersection_covering hSX hSY) hloc
    refine ⟨t, ?_, ?_⟩
    · apply injective_openCounit_app R eU F (op Q)
      have h₁ := congrArg (fun k ↦ k.hom.app (op Q) t) hψU
      exact h₁.trans ht
    · apply injective_openCounit_app R eV F (op Q)
      have h₁ := congrArg (fun k ↦ k.hom.app (op Q) t) hψV
      exact h₁.trans (ht.trans hxy)

end AlgebraicGeometry.ProEtale
