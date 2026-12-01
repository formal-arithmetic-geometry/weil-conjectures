# Round 35 C: K-instance lifecycle in the direct conversion

Evidence labels: **[K35]** executed Kernel event; **[L35]** exhaustive expression-lineage scan; **[R34]** prior initial raw Type; **[V34]** prior compiled-value replay; **[G]** observation boundary. The [DAG capture](sdtr35/DAG-MANIFEST.md) is the lossless record of every event and expression.

## Four source occurrences

**[R34,K35]** The expected/stored Type contains `A.E.KS0` in source `curriedTensor K` and `A.E.KS1` in the `μNatTrans` source argument. The inferred/checked Type contains `A.I.KS0` and `A.I.KS1` at those roles. Within either side the two shortcut applications are structurally equal; across sides they differ in the `HasColimitsOfSize` support argument: `DerivedCategory.instHasColimitsOfSize_weilConjectures` versus `CategoryTheory.Sheaf.instHasColimitsOfSize`. This is K1 (supporting arguments), not K2 (declaration head). All four initial heads are `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures`. [Expected-side KS0](sdtr34/data/A-k-shortcut-0-expected.raw.gz), [expected-side KS1](sdtr34/data/A-k-shortcut-1-expected.raw.gz), [inferred-side KS0](sdtr34/data/A-k-shortcut-0-inferred.raw.gz), [inferred-side KS1](sdtr34/data/A-k-shortcut-1-inferred.raw.gz), [new root DAG](sdtr35/DAG-MANIFEST.md).

**[K35]** The first source `Functor.obj` branch is call 38. The second, call 1245, follows the source `curriedTensor K` through `Functor.proj` at 1273 into `MonoidalCategoryStruct.tensorObj` at 1274. At that call the checked shortcut (hash `2265455831`) delta reduces to hash `2631328136`; its exposed canonical K application (before hash `3813881700`) then delta reduces to `3551382568`. The stored shortcut (hash `1608625682`) delta reduces to `1460593928`; its canonical application (before hash `3530868720`) then delta reduces to `604465959`. Full before/after expressions and universe levels are in [K delta operations](sdtr35/data/k-ops-final.raw.gz) and [call 1274](sdtr35/data/k-call-1274.raw.gz). These are the KS0 pair, established by the ancestor and exact expressions.

**[K35,L35]** The two shortcut unfolds expose the canonical declaration *inside each compiled shortcut body*. The canonical name also appears transiently in 16 intermediate reduction results and five actual inferred-type returns, first in call 48's provider projection body and call 49's inference respectively. It appears in zero compared operands and zero comparison-level reduction results. No corresponding canonical/shortcut operand pair is submitted to DefEq in this root. [K operations](sdtr35/data/k-ops-final.raw.gz), [lineage](sdtr35/data/lineage-final.raw.gz), [DAG](sdtr35/DAG-MANIFEST.md).

**[K35,L35,G]** KS1 remains present in the initial `μNatTrans` argument and is reached in the later outer argument comparison, but the four recorded shortcut delta calls belong to the two KS0 operands at call 1274. No separate KS1 shortcut delta or K2 comparison occurs within the measured root. The source expressions compare definitionally equal despite their K1 support difference. A shortcut delta is exposure of a compiled body, not a new typeclass choice. [Outer order](sdtr35/KERNEL-EVENT-GRAPH.md), [event stream](sdtr35/DAG-MANIFEST.md).

## Compared pairs selected for this stage

Each row links a lossless initial raw capture or the [lossless DAG](sdtr35/DAG-MANIFEST.md), and a readable call slice where applicable.

| Evidence | Relevant pair | Structural / DefEq result | Capture |
|---|---|---|---|
| [R34,K35] | `A.I.KS0` / `A.E.KS0` source shortcut | different support arguments / true in enclosing root | [inferred](sdtr34/data/A-k-shortcut-0-inferred.raw.gz), [stored](sdtr34/data/A-k-shortcut-0-expected.raw.gz), [DAG](sdtr35/DAG-MANIFEST.md), [call 1274](sdtr35/data/k-call-1274.raw.gz) |
| [R34,K35] | `A.I.KS1` / `A.E.KS1` `μNatTrans` shortcut | different support arguments; enclosing root true, no isolated KS1 call | [inferred](sdtr34/data/A-k-shortcut-1-inferred.raw.gz), [stored](sdtr34/data/A-k-shortcut-1-expected.raw.gz), [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | Call 1274: checked/stored `tensorObj` projections containing KS0 | different support arguments / true | [DAG](sdtr35/DAG-MANIFEST.md), [call 1274](sdtr35/data/k-call-1274.raw.gz), [delta steps](sdtr35/data/k-ops-final.raw.gz) |

**[V34,G]** A canonical K argument 4 in the generic derivedness field is established only by compiled proof-value replay, not by this type-conversion root. [Round 34 C](EXPERIMENTS-SDT-R34C.md).
