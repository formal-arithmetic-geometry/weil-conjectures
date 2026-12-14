/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SmoothPurity.IntegralPurityIso

/-!
# The smooth purity isomorphism with coefficients in `E`

Let `f : X ⟶ Y` be a morphism of separated `k`-schemes of finite type which is smooth of pure
relative dimension `d`, `E ⊆ ℚ̄_ℓ` a finite extension of `ℚ_ℓ` and
`T : Dᵇc(-)⟦𝒪̲_E⟧ ⥤ Dᵇc(-)⟦E̲⟧` the extension of scalars, a localization functor. The purity
isomorphism with coefficients in `E`,
```
γ_{f,E}(K) : f^* K (d)[2d] ≅ f^! K,
```
natural in `K ∈ Dᵇc(Y)⟦E̲⟧` (`ProEtale.CondensedRing.ContinuousMapRingObj.smoothPurityIso`), is
obtained by inverting `ℓ` in the integral one (`PadicIntegersRingObj.smoothPurityIso`): it is
the unique natural isomorphism whose restriction along `T` is `T(γ_{f,𝒪_E})`, read through the
coefficient comparisons for the twisted pullback and for `f^!`.

## Main statements

- `ContinuousMapRingObj.map_smoothPurityIso_hom_app`: the comparison `T(f^! K) ≅ f^!(T K)`
  carries `T(γ_{f,𝒪_E}(K))` to `γ_{f,E}(T K)`.
- `ContinuousMapRingObj.map_smoothPurityTrace`: the comparison `T(Rf_! M) ≅ Rf_!(T M)` carries the
  trace `T(Tr_{f,𝒪_E}(K))` to `Tr_{f,E}(T K)`, where `Tr_f(K) = ε_K ∘ Rf_!(γ_f(K))`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

section

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']

/-- A natural isomorphism defined as the descent of `e : L ⋙ G ≅ L ⋙ H` along a localization `L`
restricts along `L` to `e`. -/
private lemma hom_app_obj_of_eq_preimageIso (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] {G H : D ⥤ C'} (e : L ⋙ G ≅ L ⋙ H) (γ : G ≅ H)
    (hγ : γ = (Localization.whiskeringLeftFunctor' L W C').preimageIso e) (K : C) :
    γ.hom.app (L.obj K) = e.hom.app K := by
  subst hγ
  exact congrArg (fun τ ↦ NatTrans.app τ K)
    ((Localization.whiskeringLeftFunctor' L W C').map_preimage e.hom)

/-- Moving an isomorphism across an equation. -/
private lemma comp_eq_hom_comp_of_eq {a b c e : C} (t : a ≅ b) (x : a ⟶ c) (s : c ⟶ e)
    (g : b ⟶ e) (h : g = t.inv ≫ x ≫ s) : x ≫ s = t.hom ≫ g := by
  rw [h, Iso.hom_inv_id_assoc]

/-- The computation behind the compatibility of traces with a change of coefficients. -/
private lemma map_eq_of_mate {C₁ C₀ D'' : Type*} [Category* C₁] [Category* C₀] [Category* D'']
    (T : C₀ ⥤ D'') (L : C ⥤ D'') (L₁ : C₁ ⥤ C₀) (G : C₁ ⥤ C) (ψ : L₁ ⋙ T ≅ G ⋙ L)
    {A₁ B₁ : C₁} {S Q : C} {Z₀ : C₀} (y : A₁ ⟶ B₁) (b : L₁.obj B₁ ⟶ Z₀) (tr : L₁.obj A₁ ⟶ Z₀)
    (β : G.obj B₁ ⟶ S) (t : G.obj A₁ ⟶ Q) (γ : Q ⟶ S) (ε : L.obj S ⟶ T.obj Z₀)
    (tr' : L.obj Q ⟶ T.obj Z₀) (htr : tr = L₁.map y ≫ b) (htr' : tr' = L.map γ ≫ ε)
    (hγ : G.map y ≫ β = t ≫ γ) (hε : L.map β ≫ ε = ψ.inv.app B₁ ≫ T.map b) :
    T.map tr = ψ.hom.app A₁ ≫ L.map t ≫ tr' := by
  subst htr htr'
  have hψ := ψ.hom.naturality y
  dsimp at hψ
  rw [Functor.map_comp, ← Functor.map_comp_assoc, ← hγ, Functor.map_comp_assoc, hε,
    ← reassoc_of% hψ, Iso.hom_inv_id_app_assoc]

/-- The counit of a mate: if `β` is the mate of `ψ⁻¹` then `ε₂ ∘ L₂(β) = H(ε₁) ∘ ψ⁻¹`. -/
private lemma map_app_comp_counit_app {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : C' ⥤ D'} {R₂ : D' ⥤ C'}
    {G : C ⥤ C'} {H : D ⥤ D'} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ψ : L₁ ⋙ H ≅ G ⋙ L₂)
    (β : R₁ ⋙ G ⟶ H ⋙ R₂) (hβ : β = mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ ψ.inv)) (K : D) :
    L₂.map (β.app K) ≫ adj₂.counit.app _ = ψ.inv.app _ ≫ H.map (adj₁.counit.app K) := by
  subst hβ
  exact mateEquiv_counit adj₁ adj₂ ψ.inv K

end

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] (E : PadicAlgCl.FiniteIntermediateField ℓ)

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]

namespace PadicIntegersRingObj

/-- The **trace map** `Tr_f(K) : Rf_! f^* K (d)[2d] ⟶ K` with coefficients in `𝒪_E`, for `f`
smooth of pure relative dimension `d`: the composite of `Rf_!(γ_f(K))` and the counit of
`Rf_! ⊣ f^!`. -/
noncomputable def smoothPurityTrace (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleLowerShriek ℓ E.val f).obj ((twistedUpperStar ℓ E f d).obj K) ⟶ K :=
  (boundedConstructibleLowerShriek ℓ E.val f).map ((smoothPurityIso ℓ E f d).hom.app K) ≫
    (boundedConstructibleUpperShriekAdjunction ℓ E.val f).counit.app K

end PadicIntegersRingObj

namespace ContinuousMapRingObj

/-- **Smooth purity with coefficients in `E`**: the isomorphism
`γ_{f,E}(K) : f^* K (d)[2d] ≅ f^! K`, natural in `K ∈ Dᵇc(Y)⟦E̲⟧`, obtained from the integral
purity isomorphism `PadicIntegersRingObj.smoothPurityIso` by inverting `ℓ`. -/
noncomputable def smoothPurityIso :
    twistedUpperStar ℓ E f d ≅ boundedConstructibleUpperShriek ℓ E f :=
  haveI := noetherianSpace_left_of_over Y
  (Localization.whiskeringLeftFunctor' (boundedConstructibleExtendScalars Y.left ℓ E)
    (Rationalization.W (Submonoid.powers (ℓ : ℤ))
      (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)) _).preimageIso
    ((twistedUpperStarExtendScalarsIso ℓ E f d).symm ≪≫
      Functor.isoWhiskerRight (PadicIntegersRingObj.smoothPurityIso ℓ E f d) _ ≪≫
      boundedConstructibleUpperShriekExtendScalarsIso ℓ E f)

/-- **Compatibility of purity with inverting `ℓ`**: the comparison `T(f^! K) ≅ f^!(T K)` carries
`T(γ_{f,𝒪_E}(K))` to `γ_{f,E}(T K)`, the sources being identified by the comparison for the
twisted pullbacks. -/
theorem map_smoothPurityIso_hom_app (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalars X.left ℓ E).map
        ((PadicIntegersRingObj.smoothPurityIso ℓ E f d).hom.app K) ≫
      (boundedConstructibleUpperShriekExtendScalarsIso ℓ E f).hom.app K =
    (twistedUpperStarExtendScalarsIso ℓ E f d).hom.app K ≫
      (smoothPurityIso ℓ E f d).hom.app ((boundedConstructibleExtendScalars Y.left ℓ E).obj K) := by
  have := noetherianSpace_left_of_over Y
  have h := hom_app_obj_of_eq_preimageIso (boundedConstructibleExtendScalars Y.left ℓ E)
    (Rationalization.W (Submonoid.powers (ℓ : ℤ))
      (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧))
    ((twistedUpperStarExtendScalarsIso ℓ E f d).symm ≪≫
      Functor.isoWhiskerRight (PadicIntegersRingObj.smoothPurityIso ℓ E f d) _ ≪≫
      boundedConstructibleUpperShriekExtendScalarsIso ℓ E f) (smoothPurityIso ℓ E f d) rfl K
  exact comp_eq_hom_comp_of_eq ((twistedUpperStarExtendScalarsIso ℓ E f d).app K) _ _ _ h

/-- The **trace map** `Tr_f(K) : Rf_! f^* K (d)[2d] ⟶ K` with coefficients in `E`, for `f`
smooth of pure relative dimension `d`: the composite of `Rf_!(γ_f(K))` and the counit of
`Rf_! ⊣ f^!`. -/
noncomputable def smoothPurityTrace (K : Dᵇc(Y.left)⟦Profinite.continuousMapRingObj E.val⟧) :
    (boundedConstructibleLowerShriek ℓ E f).obj ((twistedUpperStar ℓ E f d).obj K) ⟶ K :=
  (boundedConstructibleLowerShriek ℓ E f).map ((smoothPurityIso ℓ E f d).hom.app K) ≫
    (boundedConstructibleUpperShriekAdjunction ℓ E f).counit.app K

/-- **Compatibility of the trace with inverting `ℓ`**: the comparison `T(Rf_! M) ≅ Rf_!(T M)`
carries `T(Tr_{f,𝒪_E}(K))` to `Tr_{f,E}(T K)`, the sources being identified by the comparison
for the twisted pullbacks. -/
theorem map_smoothPurityTrace (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalars Y.left ℓ E).map
        (PadicIntegersRingObj.smoothPurityTrace ℓ E f d K) =
      (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f).hom.app _ ≫
        (boundedConstructibleLowerShriek ℓ E f).map
          ((twistedUpperStarExtendScalarsIso ℓ E f d).hom.app K) ≫
        smoothPurityTrace ℓ E f d ((boundedConstructibleExtendScalars Y.left ℓ E).obj K) := by
  have := isIso_boundedConstructibleUpperShriekExtendScalars ℓ E f
  have hε : (boundedConstructibleLowerShriek ℓ E f).map
        ((boundedConstructibleUpperShriekExtendScalarsIso ℓ E f).hom.app K) ≫
      (boundedConstructibleUpperShriekAdjunction ℓ E f).counit.app _ =
    (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f).inv.app _ ≫
      (boundedConstructibleExtendScalars Y.left ℓ E).map
        ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f).counit.app K) :=
    map_app_comp_counit_app _ _ (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f) _
      ((asIso_hom _).trans (boundedConstructibleUpperShriekExtendScalars_eq_mateEquiv ℓ E f)) K
  exact map_eq_of_mate (boundedConstructibleExtendScalars Y.left ℓ E)
    (boundedConstructibleLowerShriek ℓ E f)
    (PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val f)
    (boundedConstructibleExtendScalars X.left ℓ E)
    (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f)
    ((PadicIntegersRingObj.smoothPurityIso ℓ E f d).hom.app K) _ _ _ _ _ _ _ rfl rfl
    (map_smoothPurityIso_hom_app ℓ E f d K) hε

end ContinuousMapRingObj

end AlgebraicGeometry.ProEtale.CondensedRing
