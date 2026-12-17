# SDT: post-uncurry fields and the first `Quot.lift`

## Scope and measurement classes

Both consumers are pinned at `bdab171985a`. The M0 source SHA-256 is `07080217f965e46ca6d241cc4c79c8eb662dc72baa7881ff2ef7bace794c3a22`; the full Tensor source SHA-256 is `cbdf300855e5b3b12f2a3bc5f4acfc29c5240cb75b230358f542b7f568138de7`. Fresh consumer `.olean` files reproduced M0 root 557 (`707426742/65806873`, 6,239,533 calls) and full Tensor root 3085 (`2307677411/2784945067`, 14,378,863 calls). Their complete original-root heartbeat totals are 83,725,493 and 192,955,121, respectively; these are not pre-lift costs. The options were `backward.isDefEq.respectTransparency=false`, `maxSynthPendingDepth=3`, and `warn.sorry=false`.

**Original dynamic** denotes the unmodified consumer's live Kernel comparisons and parent stacks. **Static saved-operand** denotes inspection of captured complete Exprs and inferred Types. **Cold control** denotes a separately type-checked expansion of the saved uncurrying pair; it did not complete a counterfactual DefEq replay. **Independent replay** denotes a new process with the same pinned environment. Focused traces stop at the first fully applied six-argument `Quot.lift` entry. Four replays per consumer found the same pair, and the first three argument streams are byte identical within each consumer. No `Quot.lift` body was inspected.

## `Functor.mk` field tree and projection ancestry

M0 `Functor.uncurry.obj` is call 40 and exposes `Functor.mk` at 41. The full Tensor boundary is call 93 and exposes `Functor.mk` at 94. Complete constructor operands and every argument are archived; `sdt-functor-field-ancestry.tsv` records each field's complete hashes, parent, local-context digest, direct dynamic child, first changed reduction, and first-lift descendant. In both constructors, indices 0-3 are parameters, `obj` is 4, `map` is 5, `map_id` is 6, and `map_comp` is 7.

| Root | Object field | Map field | First-lift field |
|---|---|---|---|
| M0 557 | call 47; first post-boundary `tensorObj` 68 | call 56065; tensor and whisker side branches occur inside it | `map` 56065 |
| Full Tensor 3085 | call 100; first post-boundary `tensorObj` 122 | call 56093; tensor and whisker side branches occur inside it | `map` 56093 |

The two complete first-lift parent chains pass through `Functor.map` 224336 (M0) and 224474 (full Tensor), then `NatTrans.app` 224449/224590 and `NatTrans.proj` 224450/224591. Post-uncurry tensor projections occur under both object and map fields. In each replay, three `tensorObj` events have later `Functor.map` descendants, but no post-boundary tensor-field event is on the **first** lift's dynamic parent chain. `whiskerLeft` and `whiskerRight` are reached under object and map fields, with no recorded `Functor.map` descendant and no first-lift ancestry. Neither `tensorHom` nor `tensorUnit` occurs as a pre-lift event in the selected subtree. `map_id` and `map_comp` are captured as complete static operands but have no dynamic comparison before the lift.

The selected complete parent pairs locate the first recorded raw `Quiver.Hom` and tensor-map expression in the `map` field operands at 56065/56093. The later live heads are `Functor.map` 224336/224474, `NatTrans.app` 224449/224590, `NatTrans.proj` 224450/224591, and the first complete six-argument lift 224451/224592. The quotient morphism supplied in position 5 is resolved at the lift entry. This is an introduction ledger for the captured parent path, not a claim about every subterm in earlier uncaptured comparisons.

Full Tensor call 48 is a `tensorObj` ancestor of the first lift in the larger root. It precedes the selected call-93 uncurrying boundary and is classified as **pre-uncurry context**. It does not change the post-boundary field result.

The archived original event streams have 36,983 M0 rows and 36,998 full Tensor rows. Every projection event has its field index, parent stack, before/after hashes, and exposed heads. The expanded capture retains complete major and result Exprs for all 17 M0 and 20 full Tensor monoidal projection reductions, plus eight generic projection reductions on each first-lift chain. Other generic `Functor` projections have compact hashes and heads under the disk ceiling. The published JSONL is a labeled selection; `CAPTURE-SHA256.tsv` points to the full streams.

## First-lift arguments and origin

The first M0 pair is call 224451, child of `NatTrans.proj` 224450, with hashes `2063066496/358973348` and local-context digest `5644783071320077962` (15 locals). The first full Tensor pair is call 224592, child of `NatTrans.proj` 224591, with hashes `1247178992/2604142434` and digest `1594024171071655791` (14 locals). Both are six-argument `Quot.lift` applications. Complete left/right operands, binder levels, parent expressions, positional arguments, and inferred argument Types are archived.

| Index | M0 left/right hash | Full Tensor left/right hash | Source |
|---|---|---|---|
| 0 | `704269125/3442048532` | `2646075831/1695677422` | Source chain-complex `Quiver.Hom` Type. |
| 1 | `3400128566/128428925` | `3364137572/3450235912` | `CategoryTheory.HomRel.CompClosure` on source morphisms. |
| 2 | `4192850232/1577699198` | `61313017/853676964` | Target `Quiver.Hom` Type containing the tensor-derived target objects. |
| 3 | `2138485525/3184413570` | `1148241011/1045819193` | Lifting lambda on source morphisms, applying `Functor.map` of the tensor-derived functor. |
| 4 | `4207122624/3819981801` | `1751533044/3967935224` | Proof that position 3 respects position 1. |
| 5 | `3801718401/3801718401` | `2235040051/3811001172` | `Prod.fst` expression yielding the quotient/homotopy-class morphism supplied to the lift. |

This is evidence from actual arguments, not merely a surrounding Type. In argument 3 on both sides of both roots, a complete eight-argument `CategoryTheory.Functor.map` node has functor operand at index 4 containing both `HomotopyCategory` and `CategoryTheory.MonoidalCategory.curriedTensor`. The inferred Type of argument 3 has the same functor operand relationship. The target hom in argument 2 and the respect proof in argument 4 also contain the tensor construction; argument 5 provides the quotient morphism. The node hashes and per-operand tests are in the archived structural ledgers. Thus the generic quotient-category lift is applied to a tensor-generated HomotopyCategory map, even though the observed post-uncurry tensor-field events are outside the first-lift ancestry.

## Controls and limits

For C2, the available **cold control** expands the saved M0 `Functor.uncurry.obj` pair. Both original/expanded inferred Types were definitionally equal, but the ensuing separate Kernel DefEq replay raised an exception. There was no already validated local wrapper for this exact pair, so no completed uncurrying-boundary counterfactual or cost comparison is claimed. For C3, no type-preserving one-field retention harness was available; no field-necessity conclusion is drawn. The original consumers and source bodies were not changed.

## Seven conclusions

1. `tensorObj` attribution: three post-uncurry events per root are dynamic ancestors of some `Functor.map` work, but none is on the first-lift chain.
2. `whiskerLeft` attribution: reached under `obj` and `map` fields, but has no recorded `Functor.map` or first-lift descendant.
3. `whiskerRight` attribution: reached under `obj` and `map` fields, but has no recorded `Functor.map` or first-lift descendant.
4. `map` ancestry: both first lifts descend through constructor field 5 and `Functor.map` (224336/224474).
5. `map_comp` ancestry: field 7 is present statically in both constructors but has no pre-lift dynamic comparison.
6. Source of each first `Quot.lift` argument: positions 0-5 are source chain-complex hom, its equivalence relation, tensor-derived target hom, tensor-functor map, respect proof, and quotient morphism.
7. HomotopyCategory tensor hypothesis: dynamically supported for both first pairs by the map path, argument 3's actual functor operand and Type, and byte-identical fresh replays; post-uncurry field events are not the first-lift ancestors.
