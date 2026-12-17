# DCC: tensor fields, `map`, and the first `Quot.lift`

## Scope and measurement classes

The consumer source is pinned at `9ba4d01f55cd` (SHA-256 `d8eb0be16ff6f752219fe46ce3dd43e41ed8b845640a0bd4f05ea51d14c65bb8`). A fresh consumer `.olean` reproduced root 1842 (`1224087340/303521547`, 197,266 calls) and the selected root 1843 (`1400702302/2936456747`, 43,909,377 calls and 718,647,936 heartbeats). These totals describe complete original roots, not pre-lift cost. The options were `backward.isDefEq.respectTransparency=false`, `maxSynthPendingDepth=3`, `warn.sorry=false`, and `maxHeartbeats=800000`.

**Original dynamic** refers to the unmodified consumer's live Kernel parent stack. **Static saved-operand** refers to complete Exprs and inferred Types recorded at that live entry and inspected afterward. **Type-preserving control** refers to the separately Kernel-checked regular wrapper. **Independent replay** refers to a fresh process using the same pinned source and environment. Trace processes stop on entry to the first fully applied six-argument `Quot.lift`; no `Quot.lift` body is examined. Four focused replays identified the same first pair. The first three complete argument streams are byte identical across processes.

## `Functor.mk` fields and projections

The complete constructor operands and all eight constructor arguments per side are in `dcc-trace-fields.txt.zst` in the archive. The published `dcc-functor-field-ancestry.tsv` records hashes, parent, context digest, direct dynamic child, first changed reduction, and first-lift descendant for every field. Constructor parameters occupy indices 0-3; the semantic fields are `obj` 4, `map` 5, `map_id` 6, and `map_comp` 7.

| Constructor | Field reached before first lift | First-lift route |
|---|---|---|
| outer call 36 | `obj` at 42; `map`, `map_id`, `map_comp` retained as static operands | `obj` contains `tensorObj` call 44 and the nested constructor |
| nested call 197548 | `obj` at 197554, then `map` at 589656; proof fields retained as static operands | `map` contains the first-lift branch |

The live path is `tensorLeft` 35 > outer constructor 36 > `tensorObj` 44 > nested constructor 197548 > its `map` field 589656 > `Functor.map` 1766346 > `NatTrans.app` 1766459 > `NatTrans.proj` 1766460 > `Quot.lift` 1766461. Thus call 44 is a genuine ancestor of the nested map work and of the first lift, whereas an outer `map` field comparison never starts before this boundary.

The observer recorded 27,853 constructor and projection comparisons before the lift. Four `tensorObj` events (44, 197607, 589704, 981750) have later `Functor.map` descendants; only call 44 is on the first-lift chain. `whiskerLeft` and `whiskerRight` are both reached in the outer object construction and in the nested object's and map field's side branches. No recorded whisker event is an ancestor of a `Functor.map` comparison or of the first lift. The nested map branch contains tensor and whisker comparisons, but sharing that constructor field does not make those side branches first-lift ancestors. Neither `tensorHom` nor `tensorUnit` has a pre-lift event in the selected subtree. No `map_comp` field comparison is entered before the lift.

The expanded replay records 1,820 projection events, including 24 monoidal projections. Every projection event has its field index, dynamic parent stack, before/after hashes and exposed heads in the archived event, reduction, and projection ledgers. The bounded full-expression capture retains complete major and result Exprs for all 24 monoidal projections and 24 generic projections on the first-lift path; other generic `Functor` projections retain hashes and heads. This bound keeps the observational capture inside the disk limit. The published JSONL is a labeled selection; the complete event stream is indexed by `CAPTURE-SHA256.tsv`.

## First-lift arguments and origin

The first pair is call 1766461, child of `NatTrans.proj` 1766460, with hashes `3888815401/376737893`. Its ordered local-context digest is `6150386548748620573` (12 locals). The archive preserves both complete operands, binder levels, parent expressions, six positional arguments, and each argument's inferred Type. The compact argument ledger and the complete archive share these positions:

The selected complete parent pairs first record the `HomotopyCategory` tensor-map expression and raw `Quiver.Hom` in the nested constructor at 197548, then in its `map` field at 589656. The later live heads are `Functor.map` 1766346, `NatTrans.app` 1766459, `NatTrans.proj` 1766460, and the fully applied lift at 1766461. The quotient morphism supplied at position 5 is resolved at the lift entry. This is an introduction ledger for the captured parent path; it does not assign a first occurrence to every subterm in earlier uncaptured comparisons.

| Index | Left/right Expr hash | Source and Type |
|---|---|---|
| 0 | `2588955071/2876154916` | `Quiver.Hom` of source chain complexes; a source morphism Type (both inferred Type hashes `1576806903`). |
| 1 | `4130540932/3707641319` | `CategoryTheory.HomRel.CompClosure`, the relation on those morphisms. |
| 2 | `4193529003/153009073` | Target `Quiver.Hom` after the tensor-derived functor; its inferred Type is a universe. |
| 3 | `3463894679/1207182482` | The lifting lambda on source morphisms. It applies `Functor.map` to the tensor-generated functor; its inferred function Type has hashes `1767149552/1548383104`. |
| 4 | `1278249463/88440472` | Respect-of-equivalence proof for the function in position 3; its inferred proposition Types have hashes `3828613434/3857722065`. |
| 5 | `65042416/3696737451` | A `Prod.fst` expression supplying the quotient/homotopy-class morphism; its inferred Types are `Quiver.Hom` over `HomotopyCategory`. |

The type-level check is on the actual lift arguments. In argument 3 on both sides, a complete eight-argument `CategoryTheory.Functor.map` node has functor operand at index 4 containing both `HomotopyCategory` and `CategoryTheory.MonoidalCategory.curriedTensor`. The same relationship is present in the inferred Type of argument 3. Argument 2's target hom and argument 4's respect proof also contain the tensor construction; argument 5 is the quotient morphism consumed by the lift. The structural node hashes and per-operand tests are in `dcc-trace-3-structural.tsv`. This identifies the source as a generic quotient-category morphism lift whose supplied map is generated by the HomotopyCategory tensor. It does not identify a cost or reduction inside `Quot.lift`.

## Controls and limits

In the **type-preserving C1 control**, the validated bilateral regular `tensorLeft` wrapper kept both original provider expressions and source bodies. Kernel checks passed for both tensor applications, both indices, and both roots; `oldArgsLeft`, `oldArgsRight`, `bodyLeft`, `bodyRight`, `providerLeft`, and `providerRight` were all true. The completed comparison returned `true` before any constructor-field descent, so the first lift was not reached. This is a boundary-route control, not evidence that a particular tensor field is necessary. No type-preserving one-field retention harness was available for C3, so no necessity claim is made from it.

## Seven conclusions

1. `tensorObj` attribution: dynamically attributed to map work; call 44 is also on the first-lift ancestry.
2. `whiskerLeft` attribution: reached in object and nested map side branches, but not an ancestor of `Functor.map` work or the first lift.
3. `whiskerRight` attribution: reached in object and nested map side branches, but not an ancestor of `Functor.map` work or the first lift.
4. `map` ancestry: the first lift descends through nested `Functor.mk.map` at 589656 and `Functor.map` at 1766346.
5. `map_comp` ancestry: field index 7 is present in both constructors but has no pre-lift dynamic comparison.
6. Source of each first `Quot.lift` argument: positions 0-5 are respectively source chain-complex hom, its equivalence relation, tensor-derived target hom, tensor-functor map, respect proof, and quotient morphism.
7. HomotopyCategory tensor hypothesis: dynamically supported for this first pair by the map ancestry, argument 3's actual functor operand and Type, and byte-identical fresh replays.
