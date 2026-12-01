# Round 36 B: actual curried and uncurried K inventory

Evidence labels: **[O36]** fresh compiled-expression extraction; **[K36]** original root 540; **[L36]** exhaustive original-root lineage; **[G36]** requested relation absent. [DAG manifest](sdtr36/DAG-MANIFEST.md) and [extraction log](sdtr36/data/field-open.out) give IDs and paths.

## Side assignment and source

**[K36,O36]** Set `L = stored expected` and `R = inferred checked`, only for the actual source at `root/binder_body[10]/argument[7]`. Both are `Functor.obj` applications of an uncurried source, exposed at call 1246 as `Functor.mk`/8. Their complete expressions are [L](sdtr36/data/r36-stored-source-mk.raw.zst) and [R](sdtr36/data/r36-inferred-source-mk.raw.zst). The nested source tensors and all eight `Functor.mk` arguments are in those captures. This `U_L/U_R` pair is the original cost-bearing pair.

**[O36,L36,G36]** No source `Functor.comp` with argument 6 equal to the planned `curriedTensor K ⋙ whiskeringRight ... D'` occurs in the original compared operands; `D'` is absent throughout the full root lineage. Therefore the planned compositional `F_L/F_R` has no original-root side assignment. The actual curried inputs are the nested `curriedTensor K` applications in `U_L/U_R`, rather than the separate STM compositions. [Lineage archive](sdtr36/DAG-MANIFEST.md), [raw source L](sdtr36/data/r36-stored-source-mk.raw.zst), [raw source R](sdtr36/data/r36-inferred-source-mk.raw.zst).

**[O36]** The source K instance on L is `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures`/8 at levels `[u+1, max (u+1) u']`; on R it is the same declaration/8 at `[u+1, max (max u' (u+1)) u]`. The full eight support arguments and local binder context are preserved in the raw captures. The application is **K1** (same head, different arguments/universes), not K2. Both have type `MonoidalCategory (HomotopyCategory ...)` in their source context. [L source](sdtr36/data/r36-stored-source-mk.raw.zst), [R source](sdtr36/data/r36-inferred-source-mk.raw.zst), [field log](sdtr36/data/field-open.out).

## Eight relevant entry positions

**[O36]** Each table row points to full lossless field or endpoint expressions; `S/8` abbreviates the *same* shortcut declaration head, with the complete side-specific eight arguments in the linked capture. Counts are syntactic occurrences of a full `curriedTensor K` application, not distinct synthesis events.

| Evidence | Position | L head; R head | Classification | Occurrences L/R | Lossless capture |
|---|---|---|---|---:|---|
| [O36] | Actual curried source tensor inside `U` | S/8; S/8 | K1 | 1/1 | [L](sdtr36/data/r36-stored-source-mk.raw.zst), [R](sdtr36/data/r36-inferred-source-mk.raw.zst) |
| [O36] | `U_L.map` / `U_R.map`, field 5 | S/8; S/8 | K1 | 7/7 | [L](sdtr36/data/r36-stored-field5.raw.zst), [R](sdtr36/data/r36-inferred-field5.raw.zst) |
| [O36] | `U_L.map_comp` / `U_R.map_comp`, field 7 | S/8; S/8 | K1 | 1/1 in proof field | [L](sdtr36/data/r36-stored-field7.raw.zst), [R](sdtr36/data/r36-inferred-field7.raw.zst) |
| [O36] | `map_comp` Eq target Hom | S/8; S/8 | K1 | 2/2 | [L](sdtr36/data/r36-stored-mapcomp-arg0.raw.zst), [R](sdtr36/data/r36-inferred-mapcomp-arg0.raw.zst) |
| [O36] | `map_comp` Eq LHS | S/8; S/8 | K1 | 7/7 | [L](sdtr36/data/r36-stored-mapcomp-arg1.raw.zst), [R](sdtr36/data/r36-inferred-mapcomp-arg1.raw.zst) |
| [O36] | `map_comp` Eq RHS | S/8; S/8 | K1 | 17/17 | [L](sdtr36/data/r36-stored-mapcomp-arg2.raw.zst), [R](sdtr36/data/r36-inferred-mapcomp-arg2.raw.zst) |

**[O36]** Field 4 (`obj`) and field 6 (`map_id`) also contain S/8 on both sides, once each. The complete target category and its `instCategoryDerivedCategory` instance are `Functor.mk` arguments 2 and 3, while the target Hom and both `CategoryStruct.comp` endpoints appear in the five-binder `map_comp` Eq. [L `obj`](sdtr36/data/r36-stored-field4.raw.zst), [R `obj`](sdtr36/data/r36-inferred-field4.raw.zst), [L `map_id`](sdtr36/data/r36-stored-field6.raw.zst), [R `map_id`](sdtr36/data/r36-inferred-field6.raw.zst), [L Eq](sdtr36/data/r36-stored-mapcomp-eq.raw.zst), [R Eq](sdtr36/data/r36-inferred-mapcomp-eq.raw.zst).

**[O36,K36]** In `map`, the generated `F.map` natural-transformation application and `F.obj` inner map feed target `CategoryStruct.comp`. In `map_comp`, both endpoints are compositions and the RHS repeats more nested source tensor expressions (17 versus 7). The original-root path has 19.300 s under `map` and 43.764 s under `map_comp`; this shows the cost difference, while repetition is an observed structural contributor rather than a proved exclusive cause. [Map L](sdtr36/data/r36-stored-field5.raw.zst), [Eq L](sdtr36/data/r36-stored-mapcomp-eq.raw.zst), [path timings](sdtr36/data/root-path.err).

**[G36]** The raw actual fields do not contain a separate `whiskeringRight K K D'` source composition. A claim that the historical `whiskerRight` and `whiskerLeft` projections transmit K2 in this original root would need a different original-root event; the exhaustive lineage found none. [Lineage archive](sdtr36/DAG-MANIFEST.md).

## Compared pairs selected for B

| Evidence | Pair | Result | Lossless capture |
|---|---|---|---|
| [K36,O36] | Actual `U_L`/`U_R` `Functor.mk` at call 1246 | same K head, different support | [L](sdtr36/data/r36-stored-source-mk.raw.zst), [R](sdtr36/data/r36-inferred-source-mk.raw.zst) |
| [K36,O36] | `map` field | K1 | [L](sdtr36/data/r36-stored-field5.raw.zst), [R](sdtr36/data/r36-inferred-field5.raw.zst) |
| [K36,O36] | `map_comp` Eq LHS | K1 | [L](sdtr36/data/r36-stored-mapcomp-arg1.raw.zst), [R](sdtr36/data/r36-inferred-mapcomp-arg1.raw.zst) |
| [K36,O36] | `map_comp` Eq RHS | K1 | [L](sdtr36/data/r36-stored-mapcomp-arg2.raw.zst), [R](sdtr36/data/r36-inferred-mapcomp-arg2.raw.zst) |
