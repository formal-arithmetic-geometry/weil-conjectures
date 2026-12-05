/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Compactification.NagataCompactification

/-!
# Compactifications of morphisms between schemes over a base

A morphism `f : X ⟶ Y` of schemes over a quasi-compact and quasi-separated scheme `S`, with `X`
separated and of finite type over `S` and `Y` separated and quasi-compact over `S`, admits a
compactification by Nagata's theorem (`AlgebraicGeometry.HasCompactification.of_comp_eq`).
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- Let `S` be a quasi-compact and quasi-separated scheme and `f : X ⟶ Y` a morphism of
`S`-schemes, with `X` separated and of finite type over `S` and `Y` separated and quasi-compact
over `S`. Then `f` admits a compactification, by Nagata's theorem. -/
theorem HasCompactification.of_comp_eq {S X Y : Scheme.{u}} (f : X ⟶ Y) (aX : X ⟶ S)
    (aY : Y ⟶ S) (h : f ≫ aY = aX) [IsSeparated aX] [LocallyOfFiniteType aX] [QuasiCompact aX]
    [IsSeparated aY] [QuasiCompact aY] [CompactSpace S] [QuasiSeparatedSpace S] :
    HasCompactification f := by
  subst h
  have := IsSeparated.of_comp f aY
  have := locallyOfFiniteType_of_comp f aY
  have := QuasiCompact.of_comp f aY
  have := QuasiCompact.compactSpace_of_compactSpace aY
  have := quasiSeparatedSpace_of_quasiSeparated aY
  infer_instance

end AlgebraicGeometry
