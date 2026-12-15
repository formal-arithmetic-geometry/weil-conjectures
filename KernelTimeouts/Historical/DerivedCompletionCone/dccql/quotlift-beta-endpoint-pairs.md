# β endpoint pairs

Direct original-root evidence, root 1843: `Quiver.Hom` event 1766479 compares a source object pair at event 1766493, hashes **102334794 / 2456808489**, and a target object pair at event 4902456, hashes **2843330359 / 2928478317**. The complete original `Lean.Expr` pairs, including universes and side-specific instances, are serialized under those event IDs in archive `deep-original-pairs-expressions.txt.zst`. The original β Expr and its inferred type are in `gate0-lift-exact.txt.zst` and `gate0-lift-types.txt.zst` at argument index 2.

Readable bounded endpoint notation, with `G_i` denoting the exact captured functor operand:

```lean
-- Source object pair, event 1766493
G_L.obj (Quotient.as X.1)  =?=  G_R.obj (Quotient.as X.1)

-- Target object pair, event 4902456
G_L.obj (Quotient.as Y.1)  =?=  G_R.obj (Quotient.as Y.1)
```

Each object is in the functor category `Quot(HomologicalComplex Sh_i) ⥤ H_i`. **Unknown in this display:** the full instantiated interior of `G_i`, the quotient objects, category instances, and original local FVars. The cited captures contain those terms verbatim. The original application argument index in `deep-original-block-index.tsv` proves that the endpoint pairs have identical arguments 0–4 on each side; only argument 5 changes, from `Quotient.as X.1` (left/right hashes **1668781146 / 1144858267**) to `Quotient.as Y.1` (**682402676 / 514855200**). The two full endpoint Expr pairs have different hashes and SHA256 digests.

The source endpoint costs **51328963 HB inclusive**. Its disjoint descendants are `Functor.obj` 2550468 (**38496833 HB**) and `Quotient.lift₂._proof_2` 1766494 (**12832114 HB**), leaving 16 HB at this frame. The target endpoint costs **51328865 HB inclusive**: `Functor.obj` 5686423 (**38496800 HB**) and `Quotient.lift₂._proof_2` 4902457 (**12832050 HB**), leaving 15 HB. The `Functor.obj` branch descends through `Functor.map₂HomologicalComplex._proof_5` (**19247668 HB**), `HomologicalComplex.mapBifunctorMap` (**6417361 HB**), and another object/map law proof. Those are nested inclusive descendants; they are not extra charges added to the 38.497M branch.
