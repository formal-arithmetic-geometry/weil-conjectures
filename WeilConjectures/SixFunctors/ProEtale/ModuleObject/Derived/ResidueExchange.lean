/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ResidueProjection
public import WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarGeometricExchangeRectangle
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ResidueFiniteExchange
public import WeilConjectures.AlgebraicGeometry.IntegralQuotient.IntegralQuotientExchangeComparison
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteCoefficientProperFormulaTools
import WeilConjectures.CategoryTheory.Adjunction.ExchangeRightPaste

/-! # Reduction of a geometric exchange through normalized scalar comparisons -/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.QuotientChange

/-- The ambient exchange is the canonical module-object base change map. -/
theorem condensedAmbientExchange_eq_baseChangeMap
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c) :
    CondensedRing.condensedAmbientExchange R sq =
      CondensedRing.baseChangeMap R sq.toCommSq := by
  unfold CondensedRing.condensedAmbientExchange CondensedRing.baseChangeMap
  rw [Adjunction.exchangeRight_eq_mateEquiv]
  rfl

/-- The scalar presentation agrees with the recorded ambient exchange. -/
theorem scalarAmbientExchange_eq_integralAmbient
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c) :
    scalarAmbientExchange R sq = IntegralQuotient.ambient R sq := by
  unfold scalarAmbientExchange IntegralQuotient.ambient
  rfl

attribute [local semireducible] L F adj

/-- The recorded ambient exchange inherits invertibility from the concrete exchange. -/
theorem isIso_integralAmbient_of_condensed
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules R X))
    (h : IsIso ((CondensedRing.condensedAmbientExchange R sq).app K)) :
    IsIso ((IntegralQuotient.ambient R sq).app K) :=
  (congrArg IsIso (congrArg (fun t ↦ t.app K)
    (CondensedRing.quotient_ambient_eq R sq))).mpr h

/-- The scalar presentation inherits invertibility from the recorded ambient exchange. -/
theorem isIso_scalarAmbient_of_integral
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules R X))
    (h : IsIso ((IntegralQuotient.ambient R sq).app K)) :
    IsIso ((scalarAmbientExchange R sq).app K) :=
  (congrArg IsIso (congrArg (fun t ↦ t.app K)
    (scalarAmbientExchange_eq_integralAmbient R sq))).mpr h

/-- The scalar presentation inherits invertibility from the module-object base change map. -/
theorem isIso_scalarAmbientExchange_app_of_baseChangeMap
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (K : DerivedCategory (Modules R X))
    (h : IsIso ((CondensedRing.baseChangeMap R sq.toCommSq).app K)) :
    IsIso ((scalarAmbientExchange R sq).app K) := by
  refine isIso_scalarAmbient_of_integral R sq K (isIso_integralAmbient_of_condensed R sq K ?_)
  rw [condensedAmbientExchange_eq_baseChangeMap]
  exact h

/-- In a commuting rectangle, the middle map is invertible when the other five maps are. -/
theorem isIso_middle_of_three
    {C : Type*} [Category C] {A B D E F G : C}
    (r : A ⟶ B) (s : B ⟶ D) (t : D ⟶ G)
    (u : A ⟶ E) (v : E ⟶ F) (w : F ⟶ G)
    (heq : r ≫ s ≫ t = u ≫ v ≫ w)
    (hr : IsIso r) (hs : IsIso s) (ht : IsIso t)
    (hu : IsIso u) (hw : IsIso w) : IsIso v := by
  have hleft : IsIso (r ≫ s ≫ t) :=
    IsIso.comp_isIso' hr (IsIso.comp_isIso' hs ht)
  have hright : IsIso (u ≫ v ≫ w) := heq ▸ hleft
  have hmid : IsIso (v ≫ w) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hu (by
      simpa only [Category.assoc] using hright)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hw hmid

end AlgebraicGeometry.ProEtale.QuotientChange

namespace CategoryTheory

/-- A route built from three invertible maps is invertible. -/
theorem isIso_mateRouteLeft
    {A₀ A₁ A₃ B₀ B₁ B₂ B₃ : Type*}
    [Category* A₀] [Category* A₁] [Category* A₃]
    [Category* B₀] [Category* B₁] [Category* B₂] [Category* B₃]
    {rf : A₁ ⥤ A₀} {T₀ : A₀ ⥤ B₀} {T₁ : A₁ ⥤ B₁}
    {rfb : B₁ ⥤ B₀} {ab : B₁ ⥤ B₃} {rgb : B₃ ⥤ B₂}
    {a : A₁ ⥤ A₃} {T₃ : A₃ ⥤ B₃}
    (cb : B₀ ⥤ B₂) (r : rf ⋙ T₀ ⟶ T₁ ⋙ rfb)
    (eb : rfb ⋙ cb ⟶ ab ⋙ rgb) (la : T₁ ⋙ ab ⟶ a ⋙ T₃) (J : A₁)
    (hr : IsIso (r.app J)) (he : IsIso (eb.app (T₁.obj J)))
    (hl : IsIso (la.app J)) : IsIso (mateRouteLeft cb r eb la J) := by
  unfold mateRouteLeft
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _ hr)
    (IsIso.comp_isIso' he (@Functor.map_isIso _ _ _ _ _ _ _ _ hl))

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.QuotientChange

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']

/-- An invertible finite exchange and invertible scalar direct-image mates make the
scalar reduction of the integral exchange invertible. -/
theorem isIso_map_scalarAmbientExchange_of_rectangle (φ : Λ ⟶ Λ') [IsMonHom φ]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (b : ∀ {U V : Scheme.{u}} (h : U ⟶ V),
      D φ V ⋙ L Λ' h ≅ L Λ h ⋙ D φ U)
    (K : DerivedCategory (Modules Λ X))
    (heq : (L Λ' c).map ((rho φ f (b f)).app K) ≫
        (scalarAmbientExchange Λ' sq).app ((D φ X).obj K) ≫
        (F Λ' f').map ((b a).hom.app K) =
      (b c).hom.app ((F Λ f).obj K) ≫
        (D φ C).map ((scalarAmbientExchange Λ sq).app K) ≫
        (rho φ f' (b f')).app ((L Λ a).obj K))
    (hf : IsIso ((rho φ f (b f)).app K))
    (hf' : IsIso ((rho φ f' (b f')).app ((L Λ a).obj K)))
    (hn : IsIso ((scalarAmbientExchange Λ' sq).app ((D φ X).obj K))) :
    IsIso ((D φ C).map ((scalarAmbientExchange Λ sq).app K)) := by
  exact isIso_middle_of_three _ _ _ _ _ _ heq
    (@Functor.map_isIso _ _ _ _ _ _ _ _ hf) hn (by infer_instance)
    (by infer_instance) hf'

variable
  [∀ T : Scheme.{u}, HasDerivedCategory.{u + 1} (ModuleRingedComparison.modules Λ T)]
  [∀ T : Scheme.{u}, HasDerivedCategory.{u + 1} (ModuleRingedComparison.modules Λ' T)]

omit [∀ T : Scheme.{u},
  HasDerivedCategory.{u + 1} (ModuleRingedComparison.modules Λ T)]
  [∀ T : Scheme.{u},
    HasDerivedCategory.{u + 1} (ModuleRingedComparison.modules Λ' T)] in
/-- The first scalar route is invertible when its components are invertible. -/
theorem isIso_scalarExchangeLeft (φ : Λ ⟶ Λ') [IsMonHom φ]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (b : ∀ {U V : Scheme.{u}} (h : U ⟶ V),
      D φ V ⋙ L Λ' h ≅ L Λ h ⋙ D φ U)
    (K : DerivedCategory (Modules Λ X))
    (hf : IsIso ((rho φ f (b f)).app K))
    (hn : IsIso ((scalarAmbientExchange Λ' sq).app ((D φ X).obj K))) :
    IsIso (scalarExchangeLeft φ sq b K) := by
  change IsIso (CategoryTheory.mateRouteLeft (L Λ' c)
    (rho φ f (b f)) (scalarAmbientExchange Λ' sq) (b a).hom K)
  exact CategoryTheory.isIso_mateRouteLeft _ _ _ _ _ hf hn (by infer_instance)

omit [∀ T : Scheme.{u},
  HasDerivedCategory.{u + 1} (ModuleRingedComparison.modules Λ T)]
  [∀ T : Scheme.{u},
    HasDerivedCategory.{u + 1} (ModuleRingedComparison.modules Λ' T)] in
/-- The second scalar route detects invertibility of its middle exchange map. -/
theorem isIso_map_scalarAmbientExchange_of_right (φ : Λ ⟶ Λ') [IsMonHom φ]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (b : ∀ {U V : Scheme.{u}} (h : U ⟶ V),
      D φ V ⋙ L Λ' h ≅ L Λ h ⋙ D φ U)
    (K : DerivedCategory (Modules Λ X))
    (hright : IsIso (scalarExchangeRight φ sq b K))
    (hf' : IsIso ((rho φ f' (b f')).app ((L Λ a).obj K))) :
    IsIso ((D φ C).map ((scalarAmbientExchange Λ sq).app K)) := by
  unfold scalarExchangeRight CategoryTheory.mateRouteRight at hright
  have hmid : IsIso ((D φ C).map ((scalarAmbientExchange Λ sq).app K) ≫
      (rho φ f' (b f')).app ((L Λ a).obj K)) := by
    have hb : IsIso ((b c).hom.app ((F Λ f).obj K)) := inferInstance
    have hh : IsIso ((b c).hom.app ((F Λ f).obj K) ≫
        ((D φ C).map ((scalarAmbientExchange Λ sq).app K) ≫
          (rho φ f' (b f')).app ((L Λ a).obj K))) := by
      simpa only [Category.assoc] using hright
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hb hh
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hf' hmid

omit [∀ T : Scheme.{u},
  HasDerivedCategory.{u + 1} (ModuleRingedComparison.modules Λ T)]
  [∀ T : Scheme.{u},
    HasDerivedCategory.{u + 1} (ModuleRingedComparison.modules Λ' T)] in
/-- The normalized scalar rectangle detects invertibility of the reduced exchange. -/
theorem isIso_map_scalarAmbientExchange (φ : Λ ⟶ Λ') [IsMonHom φ]
    {X' X C Y : Scheme.{u}} {a : X' ⟶ X} {c : C ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ C} (sq : ChosenCartesianSquare a f' f c)
    (b : ∀ {U V : Scheme.{u}} (h : U ⟶ V),
      D φ V ⋙ L Λ' h ≅ L Λ h ⋙ D φ U)
    (normalized : ∀ {U V : Scheme.{u}} (h : U ⟶ V), PullNormalized φ h (b h))
    (K : DerivedCategory (Modules Λ X))
    (hf : IsIso ((rho φ f (b f)).app K))
    (hf' : IsIso ((rho φ f' (b f')).app ((L Λ a).obj K)))
    (hn : IsIso ((scalarAmbientExchange Λ' sq).app ((D φ X).obj K))) :
    IsIso ((D φ C).map ((scalarAmbientExchange Λ sq).app K)) := by
  exact isIso_map_scalarAmbientExchange_of_right φ sq b K
    ((scalar_geometric_exchange_rectangle_eq φ sq b normalized K) ▸
      isIso_scalarExchangeLeft φ sq b K hf hn) hf'

end AlgebraicGeometry.ProEtale.QuotientChange
