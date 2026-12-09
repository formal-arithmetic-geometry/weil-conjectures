# Slow Derived Tensor: pairwise `Quot.lift` boundary and Tensor/Qh A/B/C

## Identity, capture, and measurement classes

**Direct root evidence.** The unchanged M0 obligation was checked with Lean
4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib at
`0df444a360eaa60ab8c11cda51a86af692955474`, and consumer at
`bdab171985a5e6c6e44fc3920386b89fc5627ca3`. A fresh hash check returned
true at root **557**, with **6,239,533** recursive calls, depth 95, and operand
hashes **707426742/65806873**. The original source and theorem were unchanged.
The exact prior selected capture for calls 56065 and 224449--224451 was frozen
and checksummed before the replays. The fresh capture retained the six exact
application arguments, their inferred types, structural/pointer equality,
and the 15-declaration local context. The selected pair is `Quot.lift` with
six zero-based Expr application arguments and hashes
**2063066496/358973348**. [Identity](sdtql/root-identity.tsv),
[full Expr locator](sdtql/quotlift-pair-full-exprs.txt),
[argument metadata](sdtql/quotlift-argument-pairs.tsv), and
[capture checksums](sdtql/CAPTURE-SHA256.tsv) make the inputs auditable.

**Measurement discipline.** The same-root exclusive times below come from the
prior unselected, complete root-557 event stream. They are disjoint event
intervals. New independent child replays use counter-mode instrumentation in
fresh Lean processes and fresh type-checker caches; their exclusive times are
process-local, not charges to the original root. Full Expr printing was used
only for identity and type capture because it adds large observer overhead.
An initial run against stale consumer `.olean` files produced a different root
and 6,267,703 calls. It was excluded; rebuilding the pinned consumer cone
restored root 557 and the exact operand hashes. No measurements from that
preflight run enter the tables.

## P: the six arguments

**Direct root evidence + Direct child replay.** Every row compares the exact
corresponding Expr pair from call 224451. Root timings are comparison and
reduction exclusive milliseconds from the unselected M0 trace; replay timings
are counter-mode exclusive milliseconds. All six replays returned `true`.

| Expr index and role | Root calls | Root cmp/red ms | Replay calls | Replay cmp/red ms |
| --- | ---: | ---: | ---: | ---: |
| 0 `α`, prequotient carrier | 9 | 0.059 / 0.009 | 15 | 0.113 / 0.082 |
| 1 `r`, `HomRel.CompClosure` | 7 | 0.046 / 0.002 | 28 | 0.118 / 0.025 |
| 2 `β`, codomain `Quiver.Hom` | 894,836 | 11,678.304 / 3,740.442 | 894,900 | 4,245.492 / 2,697.794 |
| 3 `φ`, lift lambda | 279,732 | 3,555.460 / 1,191.568 | 1,174,593 | 7,744.387 / 5,135.315 |
| 4 `h`, compatibility proof | 559,406 | 7,023.188 / 2,320.798 | 1,454,348 | 7,008.398 / 4,866.582 |
| 5 `q`, quotient input | 1 | 0.022 / 0.000 | 1 | 0.010 / 0.000 |
| Framework: application frame and head | 2 | 0.061 / 0.012 | ... | ... |
| **Total original subtree** | **1,733,993** | **22,257.141 / 7,252.831** | ... | ... |

The exact nanosecond ledger reconciles without overlap; the displayed rows
are rounded to three decimals. [Partition](sdtql/quotlift-root-argument-partition.tsv),
[replays](sdtql/quotlift-child-replays.tsv), and
[strategies](sdtql/quotlift-argument-strategies.tsv) retain event IDs, depth,
branches, and immediate descendants. Printed Expr constructor counts and
both inferred type hashes are in the argument metadata. Full types and
expressions are in the external checksummed capture, indexed by call and
zero-based argument number. All six pairs preserve the original obligation;
none was rebuilt from notation.

**Direct root evidence.** The reduced trace's `branch` column is not the
selected-frame final exit outcome at every call. The strategy ledger therefore
shows both. The explicit selected exits are `application` for arguments 0/1,
`second_whnf` for 2, `quick` for 3, `proof_irrelevance` for 4, and `quick`
for 5. A fresh root-557 selector process supplied the previously unprinted
0/1/5 outcomes without changing the root call count.

**Direct root evidence.** Argument 2 is the explicit `Quiver.Hom` argument
(hashes 4192850232/1577699198), not a separately charged type check. The
separate type probe of the complete `Quot.lift` operands inferred the same
Hom pair. Its `NatTrans` child has two `Functor.obj` descendants of 447,413
and 447,399 calls. Argument 3 opens binder `f`; its root domain comparison
is one call and its `Functor.map` body is 279,730 calls. The replay opens a
fresh `f` and spends 1,174,577 calls in its immediate body child. Argument
4 selects proof irrelevance: the root spends 559,405 calls comparing the
proposition types. The replay also selects proof irrelevance; it does **not**
compare proof bodies. Argument 5 is structurally equal but not pointer equal.
All opened FVar names and type hashes are in the
[process-local map](sdtql/replay-fvar-map.tsv).

**Inference.** By same-root cost, the next deep dive should start at argument
2, then 4, then 3. The larger independent replay charges for 3 and 4 show
that a fresh checker/context changes the cost profile; the exact contribution
of each cache or dependent-type effect is **Unknown**. Actual structural DAG
sizes and separate DefEq tests of each inferred type pair are **Unknown**;
the reported size counts are printed Expr-tree constructors.

## A/B/C: K morphism, transport, and integrated map

**Direct root evidence + Direct child replay.** A is the exact K-side
`NatTrans.app` argument of the transported map, at call **224449** after the
`whiskerRight` wrapper unfolds. Its inferred type is a `Quiver.Hom` in
`HomotopyCategory`. It is distinct from the sheaf-level `whiskerRight` call
194, whose inputs include a HomologicalComplex differential. B is the exact
`Functor.map` of `toDerivedMonoidal`/`Qh`, call **224336**; its inferred Hom is
in `DerivedMonoidal`. C is the exact three-lambda `Functor.mk.map` field,
call **56065**, with its dependent function type. The complete Exprs and
both type sides are retained in the archive and keyed in the
[A/B/C matrix](sdtql/ABC-comparison-matrix.tsv).

| Task | Same-root calls; cmp/red ms | Independent replay calls; cmp/red ms | DefEq |
| --- | ---: | ---: | --- |
| A, K-side morphism | 1,733,996; 22,257.327 / 7,252.874 | 1,734,062; 8,768.149 / 5,541.022 | true |
| B, Qh-transported D morphism | 1,734,109; 22,258.303 / 7,253.146 | 1,846,114; 8,887.828 / 5,861.626 | true |
| C, complete D-valued map field | 1,902,386; 24,131.132 / 7,794.922 | 1,902,433; 9,190.423 / 6,012.466 | true |

**Direct source/Kernel evidence.** In B, lazy delta unfolds `Functor.map`
and `Quot.liftOn` to `Quot.lift`; its original-root argument 5 is A at call
224449. A proceeds through `NatTrans.proj` at 224450 to the exact
`Quot.lift` pair at 224451. Thus the expensive quotient comparison is already
present in the K-side morphism and remains below Qh transport. The 113
same-root calls in B outside its A child are a valid nested-event remainder,
but not a causal Qh-only cost. C's body reaches D-side
`CategoryStruct.comp`, the outer transported map containing B, and the inner
transported map. Its fresh replay has 47 more calls than the original-root
field and returns the same result; exact call-count equality is not claimed.
The [A](sdtql/A-K-whiskerRight.tsv),
[B](sdtql/B-D-Qh-map-whiskerRight.tsv), and
[C](sdtql/C-original-uncurry-map.tsv) ledgers include type hashes,
immediate replay strategy children, and capture section keys.

## Interpretation and parallelism

**Inference under the plan's §8 rules.** A is expensive before Qh. B retains
the same K-side quotient-lift path, while its D-side representation and fresh
dependent context lead to a different replay count. C structurally validates
their place in the integrated map and nearly reproduces its original call
count. A, B, and C have different types and cache states; neither `B - A`
nor `A + B` is a valid Tensor/Qh cost allocation. A type-preserving causal
intervention or finer same-root boundary would be needed for that estimate.
No Kernel-defect conclusion follows.

**Direct source/process evidence.** A/B/C could run concurrently after the
frozen capture with the same pinned revisions, prebuilt dependencies,
separate output namespaces, and process-local FVar maps. This round ran
them **one at a time**, one experimental Lean process per replay, with
`timeout 3600` and `LAKE_JOBS=8`; the consumer rebuild used `LAKE_JOBS=1`.
A separate shared build was active. Per-process machine load during the
replays was not sampled (**Unknown**), so wall times are not controlled
cross-process performance comparisons. Recursive calls, exclusive times,
and event ancestry are the primary metrics. Full process logs, exact Exprs,
and source-only observer changes are checksummed; nothing was committed or
pushed.
