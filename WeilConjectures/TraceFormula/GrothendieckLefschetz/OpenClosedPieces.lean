/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.OpenImmersionLowerShriekBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.Stability.Generation
public import WeilConjectures.SixFunctors.Etale.Derived.Stability.OpenImmersion
public import WeilConjectures.SixFunctors.OpenClosed.Derived

/-!
# The open and closed pieces of a graph correspondence

Let `Λ` be a ring, `h : X ⟶ X` an endomorphism and `ψ : Lh^* K ⟶ K` a map in `D(X_ét, Λ)`.

* For an open immersion `j : U ⟶ X` and a restriction `h_U : U ⟶ U` of `h` with cartesian square
  `h_U ≫ j = j ≫ h`, the *open piece* of `K` is the extension by zero `K^U = j_! Lj^* K`
  (`AlgebraicGeometry.Etale.openPiece`), and `ψ` induces the *open piece coefficient*
  (`AlgebraicGeometry.Etale.openPieceCoeff`)
  ```
  ψ_U : Lh^* j_! Lj^* K ≅ j_! Lh_U^* Lj^* K ≅ j_! L(h_U ≫ j)^* K = j_! L(j ≫ h)^* K
    ≅ j_! Lj^* Lh^* K --j_! Lj^* ψ--> j_! Lj^* K,
  ```
  through base change for the extension by zero in the cartesian square and the composition
  isomorphisms of the derived pullbacks.
* For `f : T ⟶ X`, an endomorphism `h' : T ⟶ T` with `h' ≫ f = f ≫ h` and a coefficient
  `ψ' : Lh'^* M ⟶ M` of the graph of `h'`, the *pushforward* of `ψ'` along `f`
  (`AlgebraicGeometry.Etale.graphPushforwardCoeff`) is
  ```
  f_* ψ' : Lh^* Rf_* M --β--> Rf_* Lh'^* M --Rf_* ψ'--> Rf_* M,
  ```
  where `β` is the `Lf^* ⊣ Rf_*` adjoint of
  `Lf^* Lh^* Rf_* M ≅ L(h' ≫ f)^* Rf_* M ≅ Lh'^* Lf^* Rf_* M ⟶ Lh'^* M`.
* For a morphism `x : T ⟶ X` with `x ≫ h = x`, the *closed piece* of `K` is `K^Z = Rx_* Lx^* K`
  (`AlgebraicGeometry.Etale.closedPiece`), and `ψ` induces the *closed piece coefficient*
  `ψ_Z = x_* ψ_x : Lh^* K^Z ⟶ K^Z` (`AlgebraicGeometry.Etale.closedPieceCoeff`), the
  pushforward along `x` of the *point coefficient* (`AlgebraicGeometry.Etale.pointCoeff`)
  ```
  ψ_x : L(𝟙)^* Lx^* K ≅ Lx^* K ≅ Lx^* Lh^* K --Lx^* ψ--> Lx^* K
  ```
  of the graph of `𝟙 T`.

## Main results

- `AlgebraicGeometry.Etale.constructibleFiniteTor_openImmersionLowerShriek`: for `j` quasi-compact
  and `Λ` finite, the extension by zero `j_! B` of `B ∈ Dctf(U, Λ)` lies in `Dctf(X, Λ)`.
- `AlgebraicGeometry.Etale.constructibleFiniteTor_openPiece`: for `j` quasi-compact and `Λ`
  finite, the open piece of `K ∈ Dctf(X, Λ)` lies in `Dctf(X, Λ)`.
- `AlgebraicGeometry.Etale.isZero_leftDerivedUpperStar_openPiece`: the open piece vanishes after
  pullback along any morphism with image disjoint from `U`; in particular its stalks at the points
  outside `U` vanish.
- `AlgebraicGeometry.Etale.closedPieceCoeff_eq_graphPushforwardCoeff`: the closed piece coefficient
  is the pushforward along `x` of the point coefficient.
- `AlgebraicGeometry.Etale.constructibleFiniteTor_closedPiece`: for `x` a closed immersion into a
  scheme of finite type over a field and `Λ` finite, the closed piece of `K ∈ Dctf(X, Λ)` lies in
  `Dctf(X, Λ)`.

-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable (Λ : Type (u + 1)) [CommRing Λ] {X : Scheme.{u}}

/-! ### The open piece -/

section Open

variable {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- The *open piece* `K^U = j_! Lj^* K` of `K ∈ D(X_ét, Λ)` along an open immersion
`j : U ⟶ X`. -/
noncomputable abbrev openPiece
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  (D((j)_!open[ModuleCat.{u + 1} Λ])).obj ((L((j)^*[ModuleCat.{u + 1} Λ])).obj K)

variable {Λ j}

/-- The *open piece coefficient* `ψ_U : Lh^* K^U ⟶ K^U` of `ψ : Lh^* K ⟶ K`, for a cartesian
square `h_U ≫ j = j ≫ h`:
```
Lh^* j_! Lj^* K ≅ j_! Lh_U^* Lj^* K ≅ j_! L(h_U ≫ j)^* K ≅ j_! Lj^* Lh^* K --j_! Lj^* ψ-->
  j_! Lj^* K.
```
-/
noncomputable def openPieceCoeff {h : X ⟶ X} {hU : U ⟶ U} (sq : IsPullback hU j j h)
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : (L((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    (L((h)^*[ModuleCat.{u + 1} Λ])).obj (openPiece Λ j K) ⟶ openPiece Λ j K :=
  (derivedOpenImmersionLowerShriekBaseChangeIso (ModuleCat.{u + 1} Λ) sq).inv.app _ ≫
    (D((j)_!open[ModuleCat.{u + 1} Λ])).map
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) hU j).inv.app K ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) j h (hU ≫ j) sq.w).hom.app K ≫
        (L((j)^*[ModuleCat.{u + 1} Λ])).map ψ)

variable (j)

/-- For a quasi-compact open immersion `j` and a finite ring `Λ`, the extension by zero `j_! B`
of `B ∈ Dctf(U, Λ)` lies in `Dctf(X, Λ)`. -/
theorem constructibleFiniteTor_openImmersionLowerShriek [Finite Λ] [QuasiCompact j]
    {B : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hB : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B) :
    constructibleFiniteTor (ModuleCat.{u + 1} Λ) X
      ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B) := by
  obtain ⟨a, b, h⟩ := (exists_constructibleTorAmplitudeIn_iff_constructibleFiniteTor _).2 hB
  exact (exists_constructibleTorAmplitudeIn_iff_constructibleFiniteTor _).1
    ⟨a, b, constructibleTorAmplitudeIn_mapDerivedCategory_openImmersionLowerShriek Λ j a b h⟩

/-- For a quasi-compact open immersion `j` and a finite ring `Λ`, the open piece `j_! Lj^* K` of
`K ∈ Dctf(X, Λ)` lies in `Dctf(X, Λ)`. -/
theorem constructibleFiniteTor_openPiece [Finite Λ] [QuasiCompact j]
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    constructibleFiniteTor (ModuleCat.{u + 1} Λ) X (openPiece Λ j K) :=
  constructibleFiniteTor_openImmersionLowerShriek j
    (constructibleFiniteTor_leftDerivedUpperStar (ModuleCat.{u + 1} Λ) j hK)

/-- The open piece `j_! Lj^* K` vanishes after pullback along a morphism `x : T ⟶ X` whose image
is disjoint from the image of `j`. -/
lemma isZero_leftDerivedUpperStar_openPiece {T : Scheme.{u}} (x : T ⟶ X)
    (hx : Disjoint (Set.range x.base) (Set.range j.base))
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsZero ((L((x)^*[ModuleCat.{u + 1} Λ])).obj (openPiece Λ j K)) :=
  (isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _ j x hx
    _).of_iso ((leftDerivedUpperStarIsoMapDerivedCategory _ x).app _)

end Open

/-! ### The pushforward of a graph coefficient -/

section Pushforward

variable {Λ} {T : Scheme.{u}} {f : T ⟶ X}

/-- The *pushforward* `f_* ψ' : Lh^* Rf_* M ⟶ Rf_* M` along `f : T ⟶ X` of a coefficient
`ψ' : Lh'^* M ⟶ M` of the graph of `h' : T ⟶ T`, for `h' ≫ f = f ≫ h`:
```
Lh^* Rf_* M --β--> Rf_* Lh'^* M --Rf_* ψ'--> Rf_* M,
```
where `β` is the `Lf^* ⊣ Rf_*` adjoint of
`Lf^* Lh^* Rf_* M ≅ L(h' ≫ f)^* Rf_* M ≅ Lh'^* Lf^* Rf_* M ⟶ Lh'^* M`, the composition
isomorphisms followed by the counit. -/
noncomputable def graphPushforwardCoeff {h : X ⟶ X} {h' : T ⟶ T} (w : h' ≫ f = f ≫ h)
    {M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ' : (L((h')^*[ModuleCat.{u + 1} Λ])).obj M ⟶ M) :
    (L((h)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ⟶
      (R((f)_*[ModuleCat.{u + 1} Λ])).obj M :=
  ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).homEquiv _ _
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f h (h' ≫ f) w).inv.app _ ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) h' f (h' ≫ f) rfl).hom.app _ ≫
        (L((h')^*[ModuleCat.{u + 1} Λ])).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).counit.app M))) ≫
    (R((f)_*[ModuleCat.{u + 1} Λ])).map ψ'

end Pushforward

/-! ### The closed piece -/

section Closed

variable {T : Scheme.{u}} (x : T ⟶ X)

/-- The *closed piece* `K^Z = Rx_* Lx^* K` of `K ∈ D(X_ét, Λ)` along a morphism `x : T ⟶ X`. -/
noncomputable abbrev closedPiece
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  (R((x)_*[ModuleCat.{u + 1} Λ])).obj ((L((x)^*[ModuleCat.{u + 1} Λ])).obj K)

variable {Λ x}

/-- The *point coefficient* `ψ_x : L(𝟙)^* Lx^* K ⟶ Lx^* K` of `ψ : Lh^* K ⟶ K` at `x` with
`x ≫ h = x`, the coefficient of the graph of `𝟙 T`:
```
L(𝟙)^* Lx^* K ≅ Lx^* K ≅ Lx^* Lh^* K --Lx^* ψ--> Lx^* K.
```
-/
noncomputable def pointCoeff {h : X ⟶ X} (hx : x ≫ h = x)
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : (L((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    (L((𝟙 T)^*[ModuleCat.{u + 1} Λ])).obj ((L((x)^*[ModuleCat.{u + 1} Λ])).obj K) ⟶
      (L((x)^*[ModuleCat.{u + 1} Λ])).obj K :=
  (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) T).hom.app _ ≫
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) x h x hx.symm).hom.app K ≫
    (L((x)^*[ModuleCat.{u + 1} Λ])).map ψ

/-- The *closed piece coefficient* `ψ_Z : Lh^* K^Z ⟶ K^Z` of `ψ : Lh^* K ⟶ K`, for `x ≫ h = x`:
the pushforward along `x` of the point coefficient `ψ_x` (`AlgebraicGeometry.Etale.pointCoeff`)
of the graph of `𝟙 T`. -/
noncomputable def closedPieceCoeff {h : X ⟶ X} (hx : x ≫ h = x)
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : (L((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    (L((h)^*[ModuleCat.{u + 1} Λ])).obj (closedPiece Λ x K) ⟶ closedPiece Λ x K :=
  graphPushforwardCoeff ((Category.id_comp x).trans hx.symm) (pointCoeff hx ψ)

/-- **The closed piece is a pushforward**: the closed piece coefficient `ψ_Z` is the pushforward
along `x` of the point coefficient `ψ_x` of the graph of `𝟙 T`. -/
lemma closedPieceCoeff_eq_graphPushforwardCoeff {h : X ⟶ X} (hx : x ≫ h = x)
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : (L((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) (w : 𝟙 T ≫ x = x ≫ h) :
    closedPieceCoeff hx ψ = graphPushforwardCoeff w (pointCoeff hx ψ) :=
  rfl

variable (x)

/-- For a closed immersion `x : T ⟶ X` into a scheme of finite type over a field and a finite
ring `Λ`, the closed piece `Rx_* Lx^* K` of `K ∈ Dctf(X, Λ)` lies in `Dctf(X, Λ)`. -/
theorem constructibleFiniteTor_closedPiece [Finite Λ] {k : Type u} [Field k]
    (aX : X ⟶ Spec (.of k)) [LocallyOfFiniteType aX] [QuasiCompact aX] [IsClosedImmersion x]
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    constructibleFiniteTor (ModuleCat.{u + 1} Λ) X (closedPiece Λ x K) :=
  constructibleFiniteTor_rightDerivedLowerStar_of_isClosedImmersion Λ aX x
    (constructibleFiniteTor_leftDerivedUpperStar (ModuleCat.{u + 1} Λ) x hK)

end Closed

end AlgebraicGeometry.Etale
