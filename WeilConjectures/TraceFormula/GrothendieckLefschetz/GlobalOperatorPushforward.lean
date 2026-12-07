/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.RelativePullbackBaseChange
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelSection
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoAssoc

/-!
# The global operator of a pushed forward coefficient

Let `a : X ⟶ s`, `Λ` a finite ring, `K ∈ D(X_ét, Λ)` and `f : C ⟶ D` a proper morphism of
schemes with legs `d₁, d₂ : D ⟶ X` over `s` and `c₁ = f ≫ d₁`, `c₂ = f ≫ d₂`. A coefficient
`u : Lc₂^* K ⟶ Rc₁^! K` on `C` is pushed forward to the coefficient on `D`
```
f_* u : Ld₂^* K ⟶ Rf_* Lf^* Ld₂^* K ≅ Rf_* Lc₂^* K --u--> Rf_* Rc₁^! K ≅ Rf_* Rf^! Rd₁^! K
  ≅ Rf_! Rf^! Rd₁^! K ⟶ Rd₁^! K
```
(`AlgebraicGeometry.Etale.coefficientPushforward`), and the global operators of `u` and of
`f_* u` agree (`AlgebraicGeometry.Etale.lowerShriekOperatorMk_coefficientPushforward`).

## Implementation details

The compatibility is first proved for abstract functors and adjunctions
(`AlgebraicGeometry.Etale.map_adjunctionPushforward_comp_counit`), so that the kernel never
compares objects such as `(𝟭 _).obj (Rd₁^! K)` and `Rd₁^! K` by unfolding the derived functors.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

section Abstract

variable {𝒞 𝒟 𝒳 𝒮 : Type*} [Category 𝒞] [Category 𝒟] [Category 𝒳] [Category 𝒮]

/-- For adjunctions `L ⊣ R` and `S ⊣ U` with `S ≅ R`, and `U' ≅ V ⋙ U`, the *pushforward*
```
M ⟶ R L M --R x--> R U' K ≅ R U V K ≅ S U V K ⟶ V K
```
of a morphism `x : L M ⟶ U' K`. -/
noncomputable def adjunctionPushforward {L : 𝒟 ⥤ 𝒞} {R S : 𝒞 ⥤ 𝒟} {U : 𝒟 ⥤ 𝒞} {V : 𝒳 ⥤ 𝒟}
    {U' : 𝒳 ⥤ 𝒞} (adj : L ⊣ R) (ι : S ≅ R) (adjS : S ⊣ U) (e : U' ≅ V ⋙ U) (M : 𝒟) (K : 𝒳)
    (x : L.obj M ⟶ U'.obj K) : M ⟶ V.obj K :=
  adj.unit.app M ≫ R.map (x ≫ e.hom.app K) ≫ ι.inv.app ((V ⋙ U).obj K) ≫
    adjS.counit.app (V.obj K)

/-- The abstract form of `AlgebraicGeometry.Etale.lowerShriekPullbackOfComp_app_comp_counit`:
for `L ⊣ R`, `S ≅ R`, `S ⊣ U`, `S' ⊣ V`, `S'' ⊣ U'` with `e : U' ≅ V ⋙ U` the comparison of the
right adjoints of `e₅ : S'' ≅ S ⋙ S'`, functors `A, A', A'', B` with isomorphisms
`e₁ : A' ≅ S ⋙ A`, `e₂ : A' ≅ A''`, `e₃ : A'' ≅ S'' ⋙ B`, `e₄ : A ≅ S' ⋙ B` satisfying the
associativity `e₂ ≫ e₃ ≫ B e₅ = e₁ ≫ e₄`, and the pullback
`pull : A ⟶ A R L ≅ A S L ≅ A' L ≅ A'' L`, the pullback followed by `x` and the counit of
`S'' ⊣ U'` is `A` of the pushforward of `x` followed by the counit of `S' ⊣ V`. -/
lemma map_adjunctionPushforward_comp_counit {L : 𝒟 ⥤ 𝒞} {R S : 𝒞 ⥤ 𝒟} {U : 𝒟 ⥤ 𝒞}
    {V : 𝒳 ⥤ 𝒟} {U' : 𝒳 ⥤ 𝒞} {S' : 𝒟 ⥤ 𝒳} {S'' : 𝒞 ⥤ 𝒳} {A : 𝒟 ⥤ 𝒮} {A' A'' : 𝒞 ⥤ 𝒮}
    {B : 𝒳 ⥤ 𝒮} (adj : L ⊣ R) (ι : S ≅ R) (adjS : S ⊣ U) (adjS' : S' ⊣ V)
    (adjS'' : S'' ⊣ U') (e : U' ≅ V ⋙ U) (e₁ : A' ≅ S ⋙ A) (e₂ : A' ≅ A'')
    (e₃ : A'' ≅ S'' ⋙ B) (e₄ : A ≅ S' ⋙ B) (e₅ : S'' ≅ S ⋙ S') (pull : A ⟶ L ⋙ A'')
    (hpull : pull = (Functor.leftUnitor _).inv ≫ Functor.whiskerRight adj.unit A ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft L (Functor.whiskerRight ι.inv A ≫ e₁.inv ≫ e₂.hom))
    (hassoc : ∀ P, e₂.hom.app P ≫ e₃.hom.app P ≫ B.map (e₅.hom.app P) =
      e₁.hom.app P ≫ e₄.hom.app (S.obj P))
    (hcounit : ∀ K, e₅.inv.app (U'.obj K) ≫ adjS''.counit.app K =
      S'.map (S.map (e.hom.app K)) ≫ S'.map (adjS.counit.app (V.obj K)) ≫ adjS'.counit.app K)
    (M : 𝒟) (K : 𝒳) (x : L.obj M ⟶ U'.obj K) :
    pull.app M ≫ A''.map x ≫ e₃.hom.app (U'.obj K) ≫ B.map (adjS''.counit.app K) =
      A.map (adjunctionPushforward adj ι adjS e M K x) ≫ e₄.hom.app (V.obj K) ≫
        B.map (adjS'.counit.app K) := by
  have h₁ : e₁.inv.app (U'.obj K) ≫ e₂.hom.app (U'.obj K) ≫ e₃.hom.app (U'.obj K) ≫
      B.map (adjS''.counit.app K) = A.map (S.map (e.hom.app K)) ≫
        A.map (adjS.counit.app (V.obj K)) ≫ e₄.hom.app (V.obj K) ≫
        B.map (adjS'.counit.app K) := by
    rw [← cancel_epi (e₁.hom.app (U'.obj K)), Iso.hom_inv_id_app_assoc,
      ← Iso.hom_inv_id_app_assoc e₅ (U'.obj K) (adjS''.counit.app K), hcounit,
      Functor.map_comp, reassoc_of% (hassoc (U'.obj K))]
    congr 1
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    erw [e₄.hom.naturality_assoc]
    simp
  rw [pullbackOfComp_app pull adj ι e₁ e₂ hpull]
  simp only [adjunctionPushforward, Functor.map_comp, Category.assoc]
  congr 1
  have hn : (R.map x ≫ R.map (e.hom.app K)) ≫ ι.inv.app ((V ⋙ U).obj K) =
      ι.inv.app (L.obj M) ≫ S.map x ≫ S.map (e.hom.app K) := by
    rw [← Functor.map_comp, ι.inv.naturality, Functor.map_comp]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hn]
  simp only [Functor.map_comp, Category.assoc]
  congr 1
  erw [← e₂.hom.naturality_assoc x, ← e₁.inv.naturality_assoc x]
  rw [Functor.comp_map, h₁]

end Abstract

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {X s C D : Scheme.{u}} {a : X ⟶ s}
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- The *pushforward* `f_♮ x : M ⟶ Rd₁^! K` along a proper `f : C ⟶ D` of a morphism
`x : Lf^* M ⟶ R(f ≫ d₁)^! K`:
```
M ⟶ Rf_* Lf^* M --x--> Rf_* R(f ≫ d₁)^! K ≅ Rf_* Rf^! Rd₁^! K ≅ Rf_! Rf^! Rd₁^! K ⟶ Rd₁^! K.
```
-/
noncomputable def exceptionalPushforward (f : C ⟶ D) [IsProper f] (d₁ : D ⟶ X)
    [HasCompactification d₁] [HasCompactification (f ≫ d₁)] [QuasiCompact (f ≫ d₁)]
    (M : DerivedCategory (Sheaf D.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (x : (L((f)^*[ModuleCat.{u + 1} Λ])).obj M ⟶ (R(f ≫ d₁)^![Λ]).obj K) :
    M ⟶ (R(d₁)^![Λ]).obj K :=
  adjunctionPushforward (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f) (rightDerivedUpperShriekAdjunction Λ f)
    (rightDerivedUpperShriekCompIso Λ f d₁) M K x

/-- The *pushforward* `f_* u : Ld₂^* K ⟶ Rd₁^! K` along a proper `f : C ⟶ D` of a coefficient
`u : Lc₂^* K ⟶ Rc₁^! K`, for `c₁ = f ≫ d₁` and `c₂ = f ≫ d₂`:
```
Ld₂^* K ⟶ Rf_* Lf^* Ld₂^* K ≅ Rf_* Lc₂^* K --u--> Rf_* Rc₁^! K ≅ Rf_* Rf^! Rd₁^! K
  ≅ Rf_! Rf^! Rd₁^! K ⟶ Rd₁^! K,
```
the pushforward `AlgebraicGeometry.Etale.exceptionalPushforward` of
`Lf^* Ld₂^* K ≅ Lc₂^* K --u--> Rc₁^! K = R(f ≫ d₁)^! K`.
-/
noncomputable def coefficientPushforward (f : C ⟶ D) [IsProper f] (d₁ d₂ : D ⟶ X)
    {c₁ c₂ : C ⟶ X} (h₁ : f ≫ d₁ = c₁) (h₂ : f ≫ d₂ = c₂) [HasCompactification d₁]
    [HasCompactification c₁] [HasCompactification (f ≫ d₁)] [QuasiCompact (f ≫ d₁)]
    (u : (L((c₂)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ (R(c₁)^![Λ]).obj K) :
    (L((d₂)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ (R(d₁)^![Λ]).obj K :=
  exceptionalPushforward f d₁ _
    ((leftDerivedUpperStarComp _ f d₂ c₂ h₂.symm).inv.app K ≫ u ≫
      (rightDerivedUpperShriekIsoOfEq h₁.symm).hom.app K)

/-- The counit of `R(f ≫ d)_! ⊣ R(f ≫ d)^!` through `R(f ≫ d)_! ≅ Rf_! ⋙ Rd_!` is the composite of
the counits of `Rf_! ⊣ Rf^!` and `Rd_! ⊣ Rd^!` through `R(f ≫ d)^! ≅ Rd^! ⋙ Rf^!`. -/
lemma rightDerivedLowerShriekCompIso_inv_app_comp_counit (f : C ⟶ D) (d : D ⟶ X)
    [HasCompactification f] [HasCompactification d] [HasCompactification (f ≫ d)]
    [QuasiCompact (f ≫ d)]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIso Λ f d).inv.app ((R(f ≫ d)^![Λ]).obj K) ≫
        (rightDerivedUpperShriekAdjunction Λ (f ≫ d)).counit.app K =
      (R(d)_![ModuleCat.{u + 1} Λ]).map ((R(f)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedUpperShriekCompIso Λ f d).hom.app K)) ≫
        (R(d)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedUpperShriekAdjunction Λ f).counit.app ((R(d)^![Λ]).obj K)) ≫
        (rightDerivedUpperShriekAdjunction Λ d).counit.app K := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit
    ((rightDerivedUpperShriekAdjunction Λ (f ≫ d)).ofNatIsoLeft
      (rightDerivedLowerShriekCompIso Λ f d))
    ((rightDerivedUpperShriekAdjunction Λ f).comp (rightDerivedUpperShriekAdjunction Λ d)) K
  rw [Adjunction.comp_counit_app] at h
  rw [rightDerivedUpperShriekCompIso, ← Functor.comp_map, h]
  rfl

/-- The pullback `f^♯` along a proper `f : C ⟶ D` over `d₁ ≫ a`, followed by a map
`x : Lf^* M ⟶ R(f ≫ d₁)^! K` and the counit of `R(f ≫ d₁)_! ⊣ R(f ≫ d₁)^!` read on `Ra_!`, is
`R(d₁ ≫ a)_!` of the pushforward `f_♮ x` (`AlgebraicGeometry.Etale.exceptionalPushforward`),
followed by the counit of `Rd₁_! ⊣ Rd₁^!` read on `Ra_!`. -/
lemma lowerShriekPullbackOfComp_app_comp_counit [QuasiCompact a] [HasCompactification a]
    (f : C ⟶ D) [IsProper f] (d₁ : D ⟶ X) [HasCompactification d₁] [QuasiCompact d₁]
    [HasCompactification (d₁ ≫ a)] [QuasiCompact (d₁ ≫ a)] [HasCompactification (f ≫ d₁)]
    [QuasiCompact (f ≫ d₁)] [HasCompactification ((f ≫ d₁) ≫ a)]
    [QuasiCompact ((f ≫ d₁) ≫ a)]
    (M : DerivedCategory (Sheaf D.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (x : (L((f)^*[ModuleCat.{u + 1} Λ])).obj M ⟶ (R(f ≫ d₁)^![Λ]).obj K) :
    (lowerShriekPullbackOfComp Λ f (Category.assoc f d₁ a).symm).app M ≫
        (R((f ≫ d₁) ≫ a)_![ModuleCat.{u + 1} Λ]).map x ≫
        (rightDerivedLowerShriekCompIso Λ (f ≫ d₁) a).hom.app ((R(f ≫ d₁)^![Λ]).obj K) ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedUpperShriekAdjunction Λ (f ≫ d₁)).counit.app K) =
      (R(d₁ ≫ a)_![ModuleCat.{u + 1} Λ]).map (exceptionalPushforward f d₁ M x) ≫
        (rightDerivedLowerShriekCompIso Λ d₁ a).hom.app ((R(d₁)^![Λ]).obj K) ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedUpperShriekAdjunction Λ d₁).counit.app K) := by
  have : HasCompactification (f ≫ d₁ ≫ a) := by
    rw [← Category.assoc]
    infer_instance
  have : QuasiCompact (f ≫ d₁ ≫ a) := by
    rw [← Category.assoc]
    infer_instance
  exact map_adjunctionPushforward_comp_counit (L := L((f)^*[ModuleCat.{u + 1} Λ]))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f) (rightDerivedUpperShriekAdjunction Λ f)
    (rightDerivedUpperShriekAdjunction Λ d₁) (rightDerivedUpperShriekAdjunction Λ (f ≫ d₁))
    (rightDerivedUpperShriekCompIso Λ f d₁) (rightDerivedLowerShriekCompIso Λ f (d₁ ≫ a))
    (rightDerivedLowerShriekCongrIso Λ (Category.assoc f d₁ a).symm)
    (rightDerivedLowerShriekCompIso Λ (f ≫ d₁) a) (rightDerivedLowerShriekCompIso Λ d₁ a)
    (rightDerivedLowerShriekCompIso Λ f d₁)
    (lowerShriekPullbackOfComp Λ f (Category.assoc f d₁ a).symm)
    rfl
    (fun P ↦ by
      rw [← rightDerivedLowerShriekCongrIso_inv]
      exact rightDerivedLowerShriekCompIso_assoc_app Λ f d₁ a P)
    (rightDerivedLowerShriekCompIso_inv_app_comp_counit f d₁) M K x

/-- **The global operator of a pushed forward coefficient**: for a proper `f : C ⟶ D` with
`c₁ = f ≫ d₁`, `c₂ = f ≫ d₂`, the global operator of the pushforward `f_* u` along the legs
`d₁, d₂` is the global operator of `u` along the legs `c₁, c₂`. -/
theorem lowerShriekOperatorMk_coefficientPushforward [QuasiCompact a] [HasCompactification a]
    (f : C ⟶ D) [IsProper f] (d₁ d₂ : D ⟶ X) {c₁ c₂ : C ⟶ X} (h₁ : f ≫ d₁ = c₁)
    (h₂ : f ≫ d₂ = c₂) (wd : d₁ ≫ a = d₂ ≫ a) (wc : c₁ ≫ a = c₂ ≫ a)
    [HasCompactification d₁] [QuasiCompact d₁] [IsProper d₂] [HasCompactification (d₁ ≫ a)]
    [QuasiCompact (d₁ ≫ a)] [HasCompactification c₁] [IsProper c₂]
    [HasCompactification (c₁ ≫ a)] [QuasiCompact (c₁ ≫ a)] [HasCompactification (f ≫ d₁)]
    [QuasiCompact (f ≫ d₁)]
    (u : (L((c₂)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ (R(c₁)^![Λ]).obj K) :
    lowerShriekOperatorMk d₁ d₂ wd (coefficientPushforward f d₁ d₂ h₁ h₂ u) =
      lowerShriekOperatorMk c₁ c₂ wc u := by
  subst h₁ h₂
  have hpull := lowerShriekPullbackOfComp_comp_app Λ (a := (f ≫ d₁) ≫ a) (a' := d₁ ≫ a)
    (a'' := a) f d₂ (f ≫ d₂) rfl (Category.assoc f d₁ a).symm wd.symm wc.symm K
  have hcd : correspondencePullback (Λ := Λ) d₁ d₂ wd = lowerShriekPullbackOfComp Λ d₂ wd.symm :=
    rfl
  have hcc : correspondencePullback (Λ := Λ) (f ≫ d₁) (f ≫ d₂) wc =
      lowerShriekPullbackOfComp Λ (f ≫ d₂) wc.symm :=
    rfl
  have hiso : rightDerivedUpperShriekIsoOfEq (Λ := Λ) (rfl : f ≫ d₁ = f ≫ d₁) = Iso.refl _ :=
    rfl
  rw [lowerShriekOperatorMk, lowerShriekOperatorMk, hcd, hcc, hpull]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, lowerShriekPullbackOfComp_app_comp_counit,
    coefficientPushforward, hiso, Iso.refl_hom, NatTrans.id_app, Category.comp_id]

namespace CohomologicalCorrespondence

variable {Ω : Type u} [Field Ω] {a : X ⟶ Spec (.of Ω)} [IsProper a]
  (c : CohomologicalCorrespondence Λ a K)

/-- **The global operator through the support**: the global operator of a correspondence with
proper pullback leg on a proper scheme is the global operator, along the projections of
`X ×_s X`, of the pushforward of its coefficient along the support `c : C ⟶ X ×_s X`. -/
theorem lowerShriekOperator_eq_coefficientPushforward_support [IsProper c.c₂] :
    c.lowerShriekOperator = lowerShriekOperatorMk (pullback.fst a a) (pullback.snd a a)
      pullback.condition (coefficientPushforward c.support (pullback.fst a a) (pullback.snd a a)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) c.coeff) := by
  have := c.quasiCompact
  rw [lowerShriekOperator, lowerShriekOperatorMk_coefficientPushforward]

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
