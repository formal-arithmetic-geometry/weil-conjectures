# DCC standalone kernel reproduction

> **Update:** [`repro/ROUND5-ADDENDUM.md`](repro/ROUND5-ADDENDUM.md) closes two items this report leaves open: the direct `(transform U).obj` edge, without `selectObj`, and the P1/P3 matrix. Its file [`repro/round5/Connected.lean`](repro/round5/Connected.lean) supersedes `Smallest.lean` as the reference example.

## Result

Stock Lean 4.33.1 accepts a core-only slow/fast pair whose value-side proof abstraction is natural and whose slow outer **object** comparison reaches an inline, endpoint-dependent group law through a whole inner record. The smallest connected source is [`repro/round5/Smallest.lean`](repro/round5/Smallest.lean). Its fresh-checker stock-kernel final-conversion probes cost **2,357 HB slow versus 81 HB fast**. The route requires a regular `selectObj` inside `transform`; the direct `(transform U).obj` construction does not itself request the whole inner `U`. This is a synthetic occurrence of the mechanism, not a proof of the original DCC mechanism.

The complete matched pair in the smallest file is:

```lean
abbrev leftAP [ZM] [m : MC] (K : CH) : Outer K :=
  ⟨fun Y ↦ m.tensorObj K Y⟩

def leftDP [ZM] [m : MC] (K : CH) : Outer K :=
  ⟨fun Y ↦ m.tensorObj K Y⟩

def slow (K : CH) : Tag (leftAP (m := mc) K) :=
  pack (leftAP (m := mc) K)

def fast (K : CH) : Tag (leftDP (m := mc) K) :=
  pack (leftDP (m := mc) K)
```

`leftAP` and `leftDP` have literally the same body. Both consumers have the same source expression in their declared type and value, with only the matched head changed. `Smallest.lean` contains all supporting definitions; it imports `Init` only. The receiver `paEval` is fixed, its `homGroup` field is an inline `G` literal, and its endpoints are `K.X 0` and `L.X 1`. No Mathlib, Batteries or project declaration is imported. No `sorry`, custom axiom, unchecked declaration, shortcut instance or `debug.skipKernelTC` is used. `#print axioms` reports only core `Quot.sound` via function extensionality. The toolchain is Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

## Exact stock commands

Run from the `repro` directory. The six demonstration files are independent; each imports only `Init`.

```sh
(cd round2 && LEAN_NUM_THREADS=1 timeout 3600 ../../.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o Round2.olean Round2.lean)
(cd round3 && LEAN_NUM_THREADS=1 timeout 3600 ../../.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o Round3.olean Round3.lean)
(cd round4 && LEAN_NUM_THREADS=1 timeout 3600 ../../.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o Round4.olean Round4.lean)
(cd round4 && LEAN_NUM_THREADS=1 timeout 3600 ../../.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o Scale.olean Scale.lean)
(cd round5 && LEAN_NUM_THREADS=1 timeout 3600 ../../.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o Round5.olean Round5.lean)
(cd round5 && LEAN_NUM_THREADS=1 timeout 3600 ../../.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o Smallest.olean Smallest.lean)
(cd harness && LEAN_PATH=../round5 LEAN_NUM_THREADS=1 timeout 3600 ../../.elan/bin/elan run leanprover/lean4:v4.33.1 lean ProbeSmallest.lean)
```

For the other tables run from `harness` with matching `LEAN_PATH=../roundN` and `ProbeN.lean`, or `LEAN_PATH=../round4` with `ProbeScale.lean`. The harness imports `Lean` and stays separate from the demonstration sources. Each probe forces `Kernel.isDefEq` before reading `IO.getNumHeartbeats`. It calls `Kernel.check` on the stored value first, then compares the inferred type with the declared type in a **fresh checker**. Thus all stock HB below are **isolated final-conversion or pair-probe costs**, not the original declaration-check HB. Nanosecond timing in the harness is elapsed kernel-probe time, not elaboration time. On `Smallest.lean`, stock `lean --profile` reported 58.6 ms aggregate elaboration and 22.2 ms aggregate type checking for the whole file; these are separate categories and are not per-declaration costs.

For the route, the read-only observer build was run from the same working directory with `Minimal.slow` selected (replace `slow` with `fast` for its control):

```sh
(cd round5 && LEAN_NUM_THREADS=1 LEAN_SYSROOT=../../hsf/observer-stage1 \
LEAN_PATH=../../hsf/observer-stage1/lib/lean \
LD_LIBRARY_PATH=../../hsf/observer-stage1/lib/lean:../../hsf/observer-stage1/lib \
DCC_NS_TARGET=Minimal.slow DCC_NS_TARGET_ONLY_ANATOMY=1 \
LEAN_DEFEQ_ANATOMY=trace DCC_HB_FRAME_PATH=../logs/minimal-slow.frames.zst \
timeout 3600 ../../hsf/observer-stage1/bin/lean Smallest.lean)
```

## Evidence table

| Experiment | Stock kernel isolated HB, inclusive | What it establishes |
| --- | ---: | --- |
| Round 1 direct/inline group pair | 56 / 1,205 | Named `pointwise` closes early; inline field reaches laws |
| Round 2 AP/DP final conversion | 266 / 38 | Matched outer head changes field descent |
| Round 2 AI/DI final conversion | 189 / 38 | Family projection adds work but is not required for head effect |
| Round 3 natural AP/DP | 341 / 47 | Value-side auxiliary proof exists with unchanged declared type |
| Round 4 natural whole group / zero | 1,537 / 1,469 | Different projected endpoints reach inline `G.mk` |
| Round 4 law statement / proof-bearing fragment / inner map | 1,596 / 1,561 / 1,753 | Zero, law and live map branches retain the pair |
| Round 5 initial full AP/DP | 2,447 / 81 | Inner map visited through outer map; object route stops at `UF.obj` |
| Round 5 selector full AP/DP | 3,192 / 81 | Whole `U` compared on outer object branch |
| Round 5 selector object-only AP/DP | 2,330 / 81 | Outer map field is not responsible for object branch cost |
| Smallest connected slow/fast | **2,357 / 81** | Same route with unused fields removed |
| Round 5 same-typed `Ucheap` object control | 1,147 | No live `G.mk` child; residual dependent work remains |

The first row's 1,205 HB inline result is the lead's Round 1 addendum, independently reproduced by `Scale.lean`; the 56-HB named result remains in `ROUND1.md`. The hand-made Round 1 proof/endpoint discrepancy is calibration. In Round 3 onward, the `Good` proof is supplied by ordinary synthesis. The `Smallest` observer pre/post dump records `instGood (Envelope Nat)` on both sides before abstraction, then `slow._proof_1` on the value side only. The fast value reuses that auxiliary, while its declared type retains the original proof; the fast run therefore still has the discrepancy. `#print axioms` and stock compilation certify the declarations, while the observer supplies only route evidence.

The observer's actual `Smallest.slow` declaration check costs 1,250 inclusive observer HB, with 1,172 in its final conversion. `Smallest.fast` costs 166 and 88 respectively. These are **observer-build declaration costs**, distinct from the stock fresh-checker isolated 2,357/81 HB. In the slow route, the `U` comparison costs 968 inclusive observer HB and the nested `G.mk` comparison 651 inclusive observer HB. They are descendants and must not be added to their parents. The extra work is mainly in proof-irrelevance checks of law **statements**; comparing proof bodies is not the claim.

## Route and controls

The observer records the first different decision under `Tag`: the abbreviation unfolds to `Outer.mk` and its object lambda, whereas the ordinary head compares the `mc`/`ZM` arguments and closes. On the slow route, the live child sequence is:

```text
leftAP → Outer.mk → MC.tensorObj → UF.obj → selectObj
       → U → UF.mk → InnerF.map → Frag.mk → G.zero
       → PA.homGroup → G.mk → dependent law statement
```

The proof discrepancy is in the implicit `ZM` argument of `CH.X` applied to a variable, so the endpoint does not reduce to a concrete constructor. The `U` argument is compared as a whole because `selectObj` is an ordinary definition with both sides at the same head. This is a real child comparison, not an expression merely printed inside another term. In the direct `transform` control, `UF.obj` reduces to its selected field and the whole `U` pair is not requested; the expensive group still appears through the separate outer map field. The direct route's first missing edge is therefore **`UF.obj → whole U`**.

The same-typed `Ucheap` replacement has an `rfl` proof of `U = Ucheap`. It uses a direct map value and leaves the `Frag` type and proof fields dependent. Its object-only AP probe drops from 2,330 to 1,147 HB, and the observer no longer records `G.mk`; it is a control for the selected costly construction, not complete removal of endpoint dependence. Aligned local-instance AP costs 10 stock probe HB. AP repeats in fresh checkers retain their costs. A true same-checker warm control was not obtained through the stock `Kernel.isDefEq` API; no warm-cache result is claimed.

The 2/4/8/12-law inline-field scaling series costs 1,205/2,136/4,260/6,439 stock isolated pair HB. On the two-law group, one/two transparent transport layers cost 2,846/3,468 HB. This shows roughly linear growth with explicit laws in this construction and an additional, smaller second-layer increment; it does not establish multiplicative transport growth. The endpoint and Hom type controls for the Round 1 pair cost 47 and 19 HB, respectively. The alternate-head pair costs 15 and 24 HB for those controls and 1,218 HB for the inline group according to the lead's addendum. The group's associativity statement is the largest exposed field in the direct Round 1 probe; the inline version makes that law work live.

## Claims and open questions

| Claim | Status |
| --- | --- |
| Natural proof abstraction | **Achieved.** The value-side auxiliary appears after the pass; the type is unchanged. |
| Expensive endpoint-dependent comparison | **Achieved.** A fixed inline `paEval` compares naturally different `CH.X` endpoints through `G.mk` and laws. |
| Projection-driven descent | **Achieved.** AP reaches selected constructors and fields; DP closes by argument comparison. |
| Complete outer-to-inner path | **Achieved with `selectObj`.** The object-only observer route reaches whole `U`, inner map and law. The direct `(transform U).obj` lazy-delta edge is **not achieved**. |

A second synthesized P3-like proof was abstracted in `Tensor.obj`, but that simple projection returns its source endpoint and erases the P3 difference before the expensive group. P1-only and P3-only source variants cost 147/94 HB, versus 131 with both and 12 with both local, but they have different local binder lists and are **not** a fixed-operand decomposition. No integrated P1/P3 four-case group matrix, same-checker warm probe, or optional quotient boundary was completed. These are open, stated limits rather than evidence for the original DCC mechanism.

Questions for Nailin: does the selector-assisted object route suffice as the first standalone example, or should the exact `transform U` lazy-delta edge be pursued next? Which representation should carry P3 into the tensor endpoint without erasing it? The lead's Round 1 note settles the direct-versus-transport choice for the first example: the inline field is the primary construction, with transparent transport retained only as a scaling control.
