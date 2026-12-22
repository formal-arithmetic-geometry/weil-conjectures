# DCC `homGroup` proof-alignment intervention (root 1843)

This experiment uses the pinned DCC source at `9ba4d01f55cd`, the existing full-expression capture, and the same Lean 4.33.1 observer configuration. It changes only the left operand of selected kernel comparisons. The published result is confined to DCC root 1843 and the map comparison 589656.

## Rechecked expression facts

The [full DAG leaf comparison](EXPERIMENTS-DCC-MAP-HOMGROUP-EQUIVALENCE-CLASSES.md) was rerun over all 1,360 map `homGroup` pairs (272 outer Sheaf, 272 functor, 816 base `ModuleCat`). It found exactly two differing proof leaves: P1 is `HistoricalR2.realInlineCone._proof_1` against `GrothendieckTopology.hasSheafify_of_essentiallySmall` at `sheafIsAbelian` argument 6; P3 is `HistoricalR2.realInlineCone._proof_3` against `instIsGrothendieckAbelianModuleCat` at `GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall` argument 3. The outer category and category instance are identical; its `Preadditive` differs through P1, and its endpoints through P1 and P3. The functor category, category instance, and `Preadditive` are identical; only its endpoints differ, through P1 and P3. The base category and class instances are identical; its endpoints differ through both proofs. No stated premise was overturned.

P1 **is** the `HasSheafify` proof. With `ringR := CommRing.toRing R instCommRing`, the full proposition is

```lean
CategoryTheory.HasSheafify C instCategoryC J
  (ModuleCat R ringR) (ModuleCat.moduleCategory R ringR)
```

P3 proves

```lean
CategoryTheory.IsGrothendieckAbelian
  (ModuleCat R ringR) (ModuleCat.moduleCategory R ringR) (ModuleCat.abelian R ringR)
```

The exact universe parameters, local-variable identities, and complete left/right kernel `Expr` representations are in [proposition-types.txt](hsf/proposition-types.txt). At the isolated site, both inferred proposition pairs are structurally identical and kernel DefEq; every replacement was checked. The right P1 proof has eight application arguments while the generated left theorem has six, so the intervention inserts the exact right proof term at the corresponding site, matched by its contextual arguments and kernel-checked proposition, without inventing an application with the left theorem's arity.

## Intervention and checks

The [observer source](hsf/type_checker.cpp) locates the fully applied P1/P3 terms in the captured comparison and builds `none`, `P1`, `P3`, and `P1+P3` left variants. A candidate is accepted only when the matching right term is unique. At isolated pairs, the kernel infers each old and new proof and checks their proposition types for DefEq. In the whole root, where nested proof subterms contain loose bound variables, contextual argument matching selects the same right term and the kernel infers the complete rewritten expression; its inferred type is DefEq to the original's. Counts for every variant and site are recorded in [measurements.tsv](hsf/measurements.tsv). No variant needed a substitute proof.

Every measured `isDefEq` uses a newly constructed kernel type checker, with its own recursive-call counter and wall timer. The two repeats used sequential Lean processes, `LEAN_NUM_THREADS=1`, `LAKE_JOBS=8`, and `timeout 3600`; the [run script](hsf/run.sh) records the options. Results, HB, recursive calls, wall nanoseconds, structural identity, replacement counts, and type-preservation flags for both repeats are in the measurement table. The fresh `none` isolated charges reproduce the [published cold probes](../SlowDerivedTensor/hgpf/07-FRESH-PROBES.tsv) exactly. A separate control under the original in-situ root configuration reproduced the published **718,647,936 HB**, 43,909,377 recursive calls, and `true` result exactly. The fresh root charge is **718,647,938 HB**, two higher with the same recursive-call count; this fresh-versus-in-situ difference is retained in the table.

## Results

| Level | Call | Alignment | Result | HB | Recursive calls | Wall s (repeat 1 / 2) | Structural | Replaced P1/P3 |
|---|---:|---|---|---:|---:|---:|---|---:|
| outer | 1766769 | none | true | 801,905 | 48,913 | 0.443 / 0.442 | false | 0/0 |
| outer | 1766769 | P1 | true | 801,749 | 48,908 | 0.447 / 0.445 | false | 15/0 |
| outer | 1766769 | P3 | true | 801,763 | 48,911 | 0.446 / 0.447 | false | 0/2 |
| outer | 1766769 | P1+P3 | true | 1 | 1 | 0.000 / 0.000 | true | 15/2 |
| outer | 1815752 | none | true | 801,905 | 48,913 | 0.446 / 0.445 | false | 0/0 |
| outer | 1815752 | P1 | true | 801,749 | 48,908 | 0.449 / 0.447 | false | 15/0 |
| outer | 1815752 | P3 | true | 801,763 | 48,911 | 0.453 / 0.450 | false | 0/2 |
| outer | 1815752 | P1+P3 | true | 1 | 1 | 0.000 / 0.000 | true | 15/2 |
| outer | 557 | none | true | 801,842 | 48,908 | 0.433 / 0.433 | false | 0/0 |
| outer | 557 | P1 | true | 801,749 | 48,908 | 0.435 / 0.441 | false | 5/0 |
| outer | 557 | P3 | true | 801,700 | 48,906 | 0.435 / 0.441 | false | 0/2 |
| outer | 557 | P1+P3 | true | 1 | 1 | 0.000 / 0.000 | true | 5/2 |
| functor | 1784688 | none | true | 291,266 | 17,769 | 0.159 / 0.159 | false | 0/0 |
| functor | 1784688 | P1 | true | 291,135 | 17,764 | 0.159 / 0.158 | false | 14/0 |
| functor | 1784688 | P3 | true | 291,124 | 17,767 | 0.160 / 0.158 | false | 0/2 |
| functor | 1784688 | P1+P3 | true | 1 | 1 | 0.000 / 0.000 | true | 14/2 |
| functor | 1833671 | none | true | 291,266 | 17,769 | 0.162 / 0.160 | false | 0/0 |
| functor | 1833671 | P1 | true | 291,135 | 17,764 | 0.159 / 0.160 | false | 14/0 |
| functor | 1833671 | P3 | true | 291,124 | 17,767 | 0.159 / 0.158 | false | 0/2 |
| functor | 1833671 | P1+P3 | true | 1 | 1 | 0.000 / 0.000 | true | 14/2 |
| functor | 67445 | none | true | 291,203 | 17,764 | 0.155 / 0.153 | false | 0/0 |
| functor | 67445 | P1 | true | 291,135 | 17,764 | 0.157 / 0.154 | false | 4/0 |
| functor | 67445 | P3 | true | 291,061 | 17,762 | 0.156 / 0.153 | false | 0/2 |
| functor | 67445 | P1+P3 | true | 1 | 1 | 0.000 / 0.000 | true | 4/2 |
| base | 1789986 | none | true | 843 | 39 | 0.001 / 0.001 | false | 0/0 |
| base | 1789986 | P1 | true | 711 | 34 | 0.001 / 0.001 | false | 14/0 |
| base | 1789986 | P3 | true | 701 | 37 | 0.001 / 0.001 | false | 0/2 |
| base | 1789986 | P1+P3 | true | 1 | 1 | 0.000 / 0.000 | true | 14/2 |
| root | 1 | none | true | 718,647,938 | 43,909,377 | 553.905 / 578.179 | false | 0/0 |
| root | 1 | P1 | true | 718,426,578 | 43,894,084 | 551.387 / 560.404 | false | 20/0 |
| root | 1 | P3 | true | 718,642,274 | 43,908,114 | 550.994 / 555.979 | false | 0/3 |
| root | 1 | P1+P3 | true | 74,654 | 16,318 | 0.081 / 0.085 | false | 20/3 |

Wall times below 0.0005 seconds round to 0.000 in this display; their exact nanoseconds are retained in the TSV. All four variants type-check with the original type, and the recorded `true` results and deterministic HB/call counts held in both repeats.

The [route table](hsf/routes.tsv) counts root `homGroup` entries and exact visits to `Functor.mk` argument 5 (`map`) and `Quot.lift`. Its counters run only inside the fresh comparison, so validation work is excluded.

| Alignment | Root `homGroup` comparisons | `Functor.mk.map` entries | `Quot.lift` entries |
|---|---:|---:|---:|
| none | 4,480 | 10 | 20 |
| P1 | 4,480 | 10 | 20 |
| P3 | 4,480 | 8 | 20 |
| P1+P3 | 0 | 8 | 20 |

Each route count is identical in both repeats. All four variants therefore enter both `Functor.mk.map` and `Quot.lift`, including the joint alignment that reaches no `homGroup` comparison.

The [frozen trace decomposition](hsf/decomposition.json) confirms that all 272 outer events contain exactly one functor-level `homGroup`; each functor event contains three base `ModuleCat` events. For call 1766769, `801,044 = 511,201 + 289,843` HB (outer inclusive = outer-only + nested functor inclusive), and functor call 1784688 has `289,843 = 289,660 + 183` HB, with call 1789986 one of its base children at 75 HB. Across all 272 outer events, `217,883,968 = 139,046,672 + 78,837,296` HB; the nested functor contribution is 36.1832% of the inclusive total, and its 49,776 HB of nested base work is included in that contribution. The 139,046,672 HB outer-only part is 63.8168%. The [decomposition script](hsf/decompose.py) asserts these identities against the frozen parent and nested-edge ledgers.

## Answer to Nailin

At the outer Sheaf level, P1 alone changes the representative 801,905 HB charge to 801,749 HB; P3 alone changes it to 801,763 HB. Neither collapses the cost. At the functor level, the corresponding 291,266 HB charge becomes 291,135 HB with P1 alone and 291,124 HB with P3 alone. Thus the functor comparison remains expensive even though its category and `Preadditive` instance are identical on both sides. P1+P3 makes every selected isolated `homGroup` pair structurally identical and reduces each to 1 HB. The base pair follows the same pattern: 843, 711, 701, and 1 HB for none, P1, P3, and both.

The full root costs 718,647,938, 718,426,578, 718,642,274, and 74,654 HB in that order. Each single alignment still traverses 4,480 root `homGroup` comparisons; joint alignment reaches none. All four roots still enter `Functor.mk.map` and `Quot.lift`. Thus the syntactic mismatch of the abstracted `HasSheafify` proof participates in the work but does not cause the cost alone: P3 must also be aligned for the measured `homGroup` comparisons to disappear. The outer Sheaf work is the larger share, while the nested functor-level share is a substantial 36.1832%.

These proof-irrelevant substitutions test whether the **syntactic** proof mismatch forces the observed work. They do not identify an intrinsic cost of `HasSheafify` abstraction in general, and no conclusion here is extended to SDT. No new full-expression capture was made; [CAPTURE-SHA256.tsv](hsf/CAPTURE-SHA256.tsv) is empty apart from its header because nothing is kept in a new archive. The copied observer's initial broad CMake target briefly started parallel Lean standard-library jobs; it was stopped and the kernel C++ target was rebuilt alone before any measurement.
