# SDT: proof divergence carriage to the first `Quot.lift`

## Scope and replay

This independent SDT lane uses source `bdab171985a` and pinned mathlib `0df444a360`. It covers M0 and full Tensor separately and stops at each first fully applied six-argument `Quot.lift`. No `Quot.lift` body, `map_comp` internals, or quotient body was inspected. Fresh consumer `.olean` files reproduced M0 root 557 (`707426742`/`65806873`, true; 6,239,533 calls, 83,725,493 heartbeat units) and full Tensor root 3085 (`2307677411`/`2784945067`, true; 14,378,863 calls, 192,955,121 heartbeat units). Independent unchanged processes produced byte-identical first-lift argument streams: M0 SHA-256 `1795137865a6a35ad32f30f6fa80ca59b338b76457c51c70f5a246e0a6513831`; Tensor `887ec73891748cd2fdf4dbb12750d1cf22430761b5b0d0d3a2bfd0f98ba515a9`.

The published `dcar/sdt-divergence-to-quot-lift-events.jsonl` is a compact indexed ledger. Complete selected expressions, inferred Types, contexts, before/after reductions, parent stacks, and arguments are in compressed `dcar-archive/m0-baseline-1-*` and `dcar-archive/tensor-baseline-1-*` captures, including full events JSONL. `dcar/CAPTURE-SHA256.tsv` identifies the corresponding files.

## Initial divergence and dynamic routes

The first recorded M0 proof-representation mismatch is comparison 69 in the `Functor.uncurry.obj` object-field subtree: left `instIsRightCancelAddOfAddRightReflectLE ...`, right `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures._proof_2`. Both infer `IsRightCancelAdd Int Int.instAdd`; the full comparison and inferred Types are archived as `initial-sdt-selected-exprs.txt.zst`. The exact right `_proof_2` subexpression has SHA-256 prefix `b20e99971820a8cc`. The common left proof's prefix is `093ad5aef805f68c` and is present on both sides later, so it is not itself the divergent marker.

M0 reproduces `Functor.uncurry.obj` 40 -> `Functor.mk` 41 -> `map` field 56065 (constructor application argument 5) -> `Functor.map` 224336 -> `NatTrans.app` 224449 -> `NatTrans.proj` 224450 -> first lift 224451. Full Tensor independently reproduces `Functor.uncurry.obj` 93 -> `Functor.mk` 94 -> `map` field 56093 -> `Functor.map` 224474 -> `NatTrans.app` 224590 -> `NatTrans.proj` 224591 -> first lift 224592. These paths are in the `m0-*` and `tensor-*` route ledgers and provenance tables.

The crucial M0 limit is that `_proof_2` is captured at object-field event 69, absent from the raw selected map field, `Functor.map`, and `NatTrans.app` entry expressions, then present as the same complete right subexpression in `NatTrans.proj` and lift operands. Selected reduction snapshots at the app/projection boundary preserve it. This demonstrates its presence at the first lift and its survival through the immediate projection, but does **not** establish an origin edge from sibling event 69 through the selected map field. A common construction may re-expose the same proof later. Full Tensor's selected first-lift route and all six arguments lack `_proof_2`; only the proof shared on both sides occurs. The M0 occurrence cannot be generalized to Tensor.

The observer preserved full high-level reduction before/after terms and focused lazy projection terms. It did not capture complete subterm origin maps for all beta, zeta, and iota reductions between 69 and the lift. In particular, value carriage from the initial object-field comparison into the later right-side occurrence remains unresolved. Type and static occurrence are reported separately below.

## Exact natural transformations

In M0, `alpha` at `NatTrans.app` 224449 is the complete `Functor.map` expression supplied as argument 6 of the application, from parent `Functor.map` 224336. Left/right expression hashes are `3385828358`/`1797128261`, with SHA-256 prefixes `b482353eda6e`/`7576c6227631`. `F`, `G`, `X` (argument 7), and `alpha`'s inferred `F.obj X ⟶ G.obj X` Type are recorded per side in `dcar/m0-nattrans-identity.tsv`; `X` has hash `3810866773` on both sides. `alpha` differs between sides, but the raw `alpha` expression and inferred Type do not contain the divergent right `_proof_2` marker. In full Tensor the corresponding `alpha` is its own `Functor.map` term at app 224590, hashes `3432407738`/`2892620116`, with different `F`, `G`, and `X` recorded in `dcar/tensor-nattrans-identity.tsv`. It likewise lacks `_proof_2`.

At M0 projection 224450 and Tensor projection 224591 the kernel compares `Lean.Expr.proj CategoryTheory.NatTrans 0` on the recorded major, dynamically below each app event. Each major is a distinct serialized `Functor.map` expression. The evidence identifies a projection wrapper reached through `alpha.app X`; it does not identify a separate `NatTrans.mk` field comparison. For M0, lazy step 0 reaches `Quot.liftOn`, step 1 reaches the first lift pair (`2063066496`/`358973348`), and step 2 closes. Tensor follows the same two-step shape and reaches first-lift hashes `1247178992`/`2604142434`. Complete before/after terms are in `m0-baseline-4-nattrans-projections.txt.zst` and `tensor-baseline-4-nattrans-projections.txt.zst`; the small ledgers are in `dcar/`.

## Six actual lift arguments

The per-position expressions, Types, and marker hashes are in `dcar/m0-first-lift-arguments.tsv` and `dcar/tensor-first-lift-arguments.tsv`; full terms are archived. The divergent right `_proof_2` occurs in M0 as follows. A marker in a Type-valued application argument represents Type carriage, even where it is syntactically in its expression.

| Position | Role | M0 `_proof_2` occurrence | Full Tensor `_proof_2` |
| ---: | --- | --- | --- |
| 0 | source `Quiver.Hom` | Right Type-valued argument expression; inferred Type is common sort. | absent |
| 1 | `HomRel.CompClosure` relation | Right relation expression and inferred dependent Type. | absent |
| 2 | target tensor-derived `Quiver.Hom` | Right Type-valued argument expression; inferred Type is common sort. | absent |
| 3 | lifting lambda using `Functor.map` | Right value-side expression and inferred Type. | absent |
| 4 | respect proof | Right supplied proof expression and proposition Type. | absent |
| 5 | `Prod.fst` quotient morphism | Absent from expression and inferred Type; left/right expressions match in M0. | absent |

The earliest selected occurrence of `_proof_2` is object-field event 69. Its earliest captured occurrence on the selected map-to-lift suffix is in a reduction at the app/projection boundary, then projection 224450. That gap prevents attributing the right value-side terms at positions 3 and 4 to event 69 by a complete origin edge. Positions 0, 1, and 2 record expression/Type occurrence, not computational payload. The common `instIsRightCancelAddOfAddRightReflectLE` appears on both sides of all six positions and does not distinguish them.

## Whiskers and controls

M0 has 28 `whiskerLeft` and 32 `whiskerRight` events; full Tensor has 33 and 32. Every observed event is a `map-sibling` in the respective `dcar/*-whisker-classification.tsv`. None is a dynamic ancestor of the first lift, and no result-to-argument origin edge was captured. No direct whisker dependence is established.

| Control | Type-preserving | Result and limit |
| --- | --- | --- |
| Fresh baseline replay | yes | M0 and Tensor first-lift streams each byte-identical across independent processes; same selected routes. |
| Earlier cold proof alignment | yes, at the prior homGroup site | 24 selected proof-only swaps preserved proof/operand Types and direct category arguments; both comparisons returned true, with 93,521/6,900 versus 93,509/6,901 heartbeat units/calls. This is not a first-lift counterfactual. |
| First-lift divergence-aligned run | unavailable | No validated type-preserving patch at the selected first-lift route was available. The earlier cold alignment cannot demonstrate carriage or route influence here. |
| `abstractNestedProofs` disabled | unavailable | The pinned predefinition source invokes it unconditionally; no supported type-preserving setting was found. |
| Whisker intervention | unavailable | No validated type-preserving local wrapper exists. |

**Conclusion:** The SDT M0 first lift contains an exact occurrence of the divergent right proof and its dependent Types, but the required origin edge from the initial object-field divergence through the selected map branch is missing. Its carriage route is **unresolved**; the selected runtime suffix is a map branch, not an observed direct whisker branch. Full Tensor's first lift has no `_proof_2` occurrence at all. No causal route influence or whisker necessity is established.
