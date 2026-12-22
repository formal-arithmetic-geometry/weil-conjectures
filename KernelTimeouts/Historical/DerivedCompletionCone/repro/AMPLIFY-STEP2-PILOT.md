# Standalone amplification, Step 2 pilot

> **Continued in [AMPLIFY-STEP2-ADDENDUM.md](AMPLIFY-STEP2-ADDENDUM.md).** It explains why no layout below produced a second expensive comparison, corrects the reading of the "self-pair" column, and gives a compact construction that does scale.

Stock Lean 4.33.1 (`819816b2`), `import Init`, one Lean thread, default limits. This is Feedback 3 only: no 10M example or large calibration was run. The eight-law `NaturalRich` algebra is primary and the four-law `NaturalFour` algebra is a control. The complete sources and generators are in [amplify2](amplify2/). These results show only that this mechanism can occur; they make no further claim about the original DCC declaration.

## Measurement and construction

Each generated cell contains one `pilotSlow` declaration and its regular-definition `pilotFast` control. Both have the same right-nested product of `N` zero sections. A block fixes chains `K i` and `L j` in the original two-step product diagram, so the zero-composite obligation still passes through `TwoStep.zero_composite`, `ZM.zero`, `PA.homGroup`, and `G.mk`. The four layouts use `(i,j) = (0,0)`, `(i,0)`, `(0,i)`, and `(i,i)` respectively. In the last layout, `N` blocks give `N` syntactically distinct candidate pairs, not `N²`. The `middlePair` abbreviation and `middlePairDef` regular definition have identical bodies in every cell. All amplified work is in the one final product declaration per variant.

The stock harness checks the stored value, compares its inferred type with the declared type, and forces the result before reading heartbeat and monotonic clock counters. Each reported stock value is the median of three fresh processes; each process runs a throwaway comparison first. Whole-file compilation is the median of three fresh stock processes, including process startup. The proof-aligned control substitutes each automatically abstracted proof constant by its value in the inferred type. It becomes structurally identical to the declared type in every cell; slow and fast aligned counts agree. Observer counts come from a separate instrumented kernel and are never added to stock counts. `Cache` is the observer's root `cache_success` count, not a count of specific block returns; the observer cannot attribute those successes to individual leaves.

In the table, `Pairs` means endpoint pairs that reached an unequal `G.mk` comparison. It is distinct from the number of source-level candidate pairs. `G` counts all `G.mk` defeq visits; `Exp` counts unequal visits above 1,000 observer HB; `Self` counts structurally identical self-pairs. `Hslow`, `Hfast`, and `Haligned` are stock HB. `ns` is the slow conversion time; `file ms` is whole-file stock compilation time.

| Base | Layout | N | G | Pairs | Exp | Self | Cache | Hslow | Hfast | Haligned | ns | file ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Rich | repeated | 1 | 2 | 1 | 1 | 1 | 607 | 33329 | 79 | 13 | 2693436 | 203.494 |
| Rich | repeated | 2 | 2 | 1 | 1 | 1 | 608 | 33342 | 99 | 14 | 2663269 | 203.506 |
| Rich | repeated | 4 | 2 | 1 | 1 | 1 | 610 | 33363 | 120 | 16 | 2679917 | 203.34 |
| Rich | repeated | 8 | 2 | 1 | 1 | 1 | 614 | 33403 | 160 | 20 | 2668609 | 203.173 |
| Rich | source | 1 | 2 | 1 | 1 | 1 | 607 | 33329 | 79 | 13 | 2674758 | 203.474 |
| Rich | source | 2 | 2 | 1 | 1 | 1 | 613 | 33504 | 121 | 17 | 2671758 | 202.687 |
| Rich | source | 4 | 2 | 1 | 1 | 1 | 625 | 33852 | 189 | 25 | 2708934 | 203.544 |
| Rich | source | 8 | 2 | 1 | 1 | 1 | 649 | 34548 | 325 | 41 | 2740192 | 303.447 |
| Rich | target | 1 | 2 | 1 | 1 | 1 | 607 | 33329 | 79 | 13 | 2687287 | 203.408 |
| Rich | target | 2 | 2 | 1 | 1 | 1 | 613 | 33502 | 119 | 17 | 2692647 | 203.486 |
| Rich | target | 4 | 2 | 1 | 1 | 1 | 625 | 33846 | 183 | 25 | 2704735 | 203.576 |
| Rich | target | 8 | 2 | 1 | 1 | 1 | 649 | 34534 | 311 | 41 | 2813724 | 303.345 |
| Rich | both | 1 | 2 | 1 | 1 | 1 | 607 | 33329 | 79 | 13 | 2664929 | 203.615 |
| Rich | both | 2 | 2 | 1 | 1 | 1 | 613 | 33506 | 123 | 18 | 2709914 | 203.605 |
| Rich | both | 4 | 2 | 1 | 1 | 1 | 625 | 33858 | 195 | 28 | 2711044 | 203.66 |
| Rich | both | 8 | 2 | 1 | 1 | 1 | 649 | 34562 | 339 | 48 | 2768039 | 303.318 |
| Four | repeated | 1 | 2 | 1 | 1 | 1 | 310 | 16361 | 79 | 13 | 1359177 | 203.496 |
| Four | repeated | 4 | 2 | 1 | 1 | 1 | 313 | 16395 | 120 | 16 | 1355298 | 203.627 |
| Four | repeated | 8 | 2 | 1 | 1 | 1 | 317 | 16435 | 160 | 20 | 1362416 | 203.507 |
| Four | source | 1 | 2 | 1 | 1 | 1 | 310 | 16361 | 79 | 13 | 1352677 | 203.434 |
| Four | source | 4 | 2 | 1 | 1 | 1 | 328 | 16884 | 189 | 25 | 1410841 | 203.187 |
| Four | source | 8 | 2 | 1 | 1 | 1 | 352 | 17580 | 325 | 41 | 1453707 | 303.546 |
| Four | target | 1 | 2 | 1 | 1 | 1 | 310 | 16361 | 79 | 13 | 1357967 | 203.185 |
| Four | target | 4 | 2 | 1 | 1 | 1 | 328 | 16878 | 183 | 25 | 1395303 | 203.464 |
| Four | target | 8 | 2 | 1 | 1 | 1 | 352 | 17566 | 311 | 41 | 1449177 | 303.479 |
| Four | both | 1 | 2 | 1 | 1 | 1 | 310 | 16361 | 79 | 13 | 1348867 | 203.355 |
| Four | both | 4 | 2 | 1 | 1 | 1 | 328 | 16890 | 195 | 28 | 1421901 | 203.633 |
| Four | both | 8 | 2 | 1 | 1 | 1 | 352 | 17594 | 339 | 48 | 1446118 | 303.255 |

The unequal Rich `G.mk` costs 12,360 observer HB in every cell; Four costs 5,355. Each self-pair costs 1 observer HB. All 28 cells have one automatically abstracted `StableZero (zerosOf paEval)` proof in the inferred type and one unequal constructor comparison. The observer sees two distinct structural `G.mk` expression pairs per cell, one unequal and one self-pair, but only one live endpoint pair. At eight blocks, the source-only, target-only, and both-varying layouts have eight candidate endpoint pairs and just one live pair. The trace therefore does not support multiplying the single-pair cost by eight.

## Marginal cost

Set `D = Hslow - Hfast` and use `s = (D8 - D1) / 7`. The four Rich slopes are: repeated `-1`, source only `139`, target only `139`, both `139` stock HB per added block. Four gives the same four slopes. Rich's one-block gap is 33,250 HB and Four's is 16,282 HB; their ratio is 2.042. Their isolated single-group `C` costs are 26,165 and 11,339 stock HB (ratio 2.308), matching the observer constructor-cost ratio 12,360/5,355 = 2.308. The varying-layout slope ratio Rich/Four is instead `139/139 = 1`. Thus the pilot has not separated comparison count from per-comparison cost: no additional expensive comparison was observed, so the marginal cost **per additional expensive comparison is undefined**.

Repeated Rich blocks raise `Hslow` only from 33,329 to 33,403 HB and `Hfast` from 79 to 160 HB; the gap falls by seven HB. They add zero `G.mk` visits. The varying layouts all end with `D8 = 34,223` HB versus `D1 = 33,250`, but this 973-HB increase follows index projections and product packaging. Observer root cache-success counts rise from 607 to 614 for repeated and from 607 to 649 for varying layouts. Those are total cache hits in the root, not seven proven block-level cache returns. The first missing expensive comparison is at the second section: the first section reaches `G.mk`, while the rest close higher in the route. The trace does not identify whether every such closure is directly a cache hit or proof irrelevance.

## Compact construction check

The compact candidate is a balanced product of canonical zero sections over distinct chain pairs. Its recursion has eight leaves at depth three, but its regular `sectionTreeSlow` head closes the final conversion before any leaf comparison: `Hslow = Hfast = 61`, aligned `9` stock HB, and zero `G.mk` visits. A separate `∀ i j : Fin 4` control has 16 nominal pairs but compares only one free-index pair: `Hslow = 33,358`, `Hfast = 98`, aligned `17`, with one unequal `G.mk` visit and one self-pair. These are negative results. The first missing comparison for the balanced tree is below the regular `sectionTreeSlow` head; for the indexed binder it is the second concrete endpoint pair, which never exists during the symbolic comparison.

The complete tested compact source is printed here. It is a rejected candidate, not a demonstrated route to 10M:

```lean
import NaturalRich

namespace ZeroDiagram

abbrev middlePair [ZM] (order : Bool) (K L : CH) : Outer :=
  ⟨fun _ ↦ (present order forwardFamily reverseFamily).middle (K, L)⟩

def middlePairDef [ZM] (order : Bool) (K L : CH) : Outer :=
  ⟨fun _ ↦ (present order forwardFamily reverseFamily).middle (K, L)⟩

-- A balanced product of canonical zero sections for distinct chain pairs.
def sectionTreeSlow (order : Bool) (K L : Nat → CH) : Nat → Nat → Type 1
  | 0, i => Section (middlePair order (K i) (L i))
  | d + 1, i => sectionTreeSlow order K L d i ×
      sectionTreeSlow order K L d (i + 2 ^ d)

def sectionTreeFast (order : Bool) (K L : Nat → CH) : Nat → Nat → Type 1
  | 0, i => Section (middlePairDef order (K i) (L i))
  | d + 1, i => sectionTreeFast order K L d i ×
      sectionTreeFast order K L d (i + 2 ^ d)

def zeroTreeSlow (order : Bool) (K L : Nat → CH) :
    (d i : Nat) → sectionTreeSlow order K L d i
  | 0, i => zeroSection (middlePair order (K i) (L i))
  | d + 1, i => (zeroTreeSlow order K L d i,
      zeroTreeSlow order K L d (i + 2 ^ d))

def zeroTreeFast (order : Bool) (K L : Nat → CH) :
    (d i : Nat) → sectionTreeFast order K L d i
  | 0, i => zeroSection (middlePairDef order (K i) (L i))
  | d + 1, i => (zeroTreeFast order K L d i,
      zeroTreeFast order K L d (i + 2 ^ d))

def compactSlow (order : Bool) (K L : Nat → CH) :
    sectionTreeSlow order K L 3 0 := zeroTreeSlow order K L 3 0

def compactFast (order : Bool) (K L : Nat → CH) :
    sectionTreeFast order K L 3 0 := zeroTreeFast order K L 3 0

-- Sixteen nominal pairs remain under two free index binders.
def indexedSlow (order : Bool) (K L : Nat → CH) :
    ∀ i j : Fin 4, Section (middlePair order (K i.val) (L j.val)) :=
  fun i j ↦ zeroSection (middlePair order (K i.val) (L j.val))

def indexedFast (order : Bool) (K L : Nat → CH) :
    ∀ i j : Fin 4, Section (middlePairDef order (K i.val) (L j.val)) :=
  fun i j ↦ zeroSection (middlePairDef order (K i.val) (L j.val))

#print axioms ZeroDiagram.compactSlow
#print axioms ZeroDiagram.compactFast
#print axioms ZeroDiagram.indexedSlow
#print axioms ZeroDiagram.indexedFast

end ZeroDiagram
```

## Build and trust

From `amplify2/`, run `LEAN_NUM_THREADS=1 timeout 3600 elan run leanprover/lean4:v4.33.1 lean -o NaturalRich.olean NaturalRich.lean`, and likewise for `NaturalFour.lean`. Then run `python3 generate.py`, `python3 measure.py`, and `python3 observe.py`; the scripts set one thread and a 3600-second bound for each Lean process. Run `Compact.lean` with `LEAN_PATH=.` and the same stock Lean command, followed by `harness/ProbeCompact.lean`. The observer script expects the separate Step 1 observer build, and writes its own counts to `observer.csv`; stock measurements are in `stock.csv`. Generated `.olean` files are build products, not published sources.

Every published Lean declaration compiled at the default heartbeat limit. `#print axioms` on the generated slow and fast declarations, and on the compact and indexed controls, reports only `propext` and `Quot.sound`. There is no `sorry`, custom axiom, manual proof mismatch, or explicit equality of whole algebra records. All files are below 5 MB. At most two Lean processes ran concurrently; the published sources and data are well below the disk limit.

## Feedback 3

The explicit pilot demonstrates one costly comparison at every size, with no marginal expensive comparisons. Endpoint variation alone does not defeat the shared proof-abstraction closure. The tested balanced product and indexed-binder construction also fail to generate multiple live pairs. A finite-biproduct orthogonality family remains a mathematically natural direction, but this pilot provides no evidence that its `N²` zero maps would reach `N²` costly comparisons under the frozen proof source. No larger construction is selected yet.

A purely arithmetic extrapolation of the both-varying **raw** `Hslow` slope `(34,562 - 33,329)/7` reaches 10M at about 56,584 explicitly listed blocks; extrapolating its elapsed-time slope gives about 0.84 seconds. This is **not a prediction** for a 10M demonstration: it scales packaging rather than expensive comparisons, violates the compact-source objective, and has no observed large-size validation. A defensible size and time require a small construction whose observer trace shows more than one unequal `G.mk` endpoint pair under one final conversion. Work stops here at Feedback 3.
