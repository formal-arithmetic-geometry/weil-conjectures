# Beta exact operands

All expressions here are side-indexed raw aliases defined in `G-pair-exact.md` and the context ledger. Their complete Expr trees and inferred types are in `exact/pair-5.txt.zst`, `exact/pair-69.txt.zst`, and `exact/pair-447511.txt.zst`.

```lean
β_L := @Quiver.Hom (K_L ⥤ K_L) quiverFunctorKK_L
  (G_L.obj KX_L.as) (G_L.obj KY_L.as)
β_R := @Quiver.Hom (K_R ⥤ K_R) quiverFunctorKK_R
  (G_R.obj KX_R.as) (G_R.obj KY_R.as)
```

The raw `Quiver.Hom` hashes are 4192850232/1577699198. `quiverFunctorKK_i` is raw argument 1 of call 45, hashes 3992405923/2896823931, with argument 0 the functor category (hashes 3080095159/3026021523). Both inferred types are `Sort (succ (max (succ u) u'))`. The WHNF child at call 46 is exactly `NatTrans (G_i.obj KX_i.as) (G_i.obj KY_i.as)` with raw hashes 4206412630/183641155, and category/instance parameters `K_i` and `CategoryTheory.Quotient.category`.

Source-object pair, call 69: `@Functor.obj C_L catC_L (K_L ⥤ K_L) catFunctorKK_L G_L KX_L.as` versus the corresponding R expression, each result a functor `K_i ⥤ K_i`; hashes 2153127196/99470795. Target-object pair, call 447511: the same expression with `KY_i.as`, hashes 3853318174/1433203998. The two object arguments are distinct FVars (`_kernel_fresh.6854` and `.6855`) wrapped in `CategoryTheory.Quotient.as`; within each side they are exact corresponding endpoint occurrences, while the side-indexed wrapper Exprs are structurally unequal because their category/type parameters differ.

`β_i` is the explicit codomain of the enclosing `Quot.lift` and matches its inferred type pair in the archived capture; no extra β root cost is counted. The source and target branches are disjoint in call 46. Each `G.obj` comparison first spends about one quarter on the `lift₂._proof_2` proposition and three quarters on `F.obj`. In `F.obj` the compared `Functor.mk` fields are actual object function, map function, map-id proof proposition, and map-comp proof proposition. The second endpoint uses the same source G pair and field pattern, with a distinct endpoint FVar and measured costs in `beta-cost-frontier.tsv`.
