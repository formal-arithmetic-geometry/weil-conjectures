# DCC: where the `homGroup` comparisons come from, and what one of them costs

Scope: the final conversion of `HistoricalR2.realInlineCone` in DerivedCompletionCone, Lean 4.33.1. The unit is the kernel step counter that `maxHeartbeats` limits, not allocation heartbeats. Call numbers are those of the earlier DCC reports: the whole conversion has 43,909,377 calls and 718,647,938 steps here (718,647,936 before), and all 272 Sheaf-level calls of the selected `map` have the same numbers as in [hgeq](../hgeq/events.tsv).

## Short answers

1. **`Quot.lift` does not produce `homGroup` by being evaluated.** Its last argument is a free variable (`f.1`), so both sides are stuck and Lean compares the arguments of the two lifts. All 800 Sheaf-level requests below a lift are inside argument 2 (`β`), 3 (`f`) or 4 (`h`). None comes from applying the lambda.
2. **The request is always the statement of a proof.** All 896 Sheaf-level requests come from the zero in a statement `d = 0` or `d ≫ d = 0` of a double complex (`mapBifunctorHomologicalComplexObj._proof_1`, `_proof_2` and `_proof_3`, `_proof_4`), reached because Lean compares the types of two proofs.
3. **One comparison costs 801,905 steps because the two endpoints are written differently.** With both endpoints aligned it costs 83. Aligning the group instance alone gives 801,880.
4. **86.7% of those steps are in the law fields** (695,197 of 801,905), in three rounds of the same laws. The data fields take 13.3%. Most of both is spent on proofs inside the operations; see [homgroup-field-split.md](homgroup-field-split.md).
5. The 896 requests account for 717,735,852 of 718,647,938 steps, 99.87% of the whole conversion.

## Part I. All Sheaf-level requests

[sheaf-homgroup-requests.tsv](sheaf-homgroup-requests.tsv) has one row for each of the 896 requests in the whole conversion; the selected `map` is `M1` (272 rows). [ancestor-frames.tsv.zst](ancestor-frames.tsv.zst) has every ancestor of these requests, linked by `parent`, so each complete parent stack can be followed. [quot-lift-to-homgroup-ledger.tsv](quot-lift-to-homgroup-ledger.tsv) groups them.

| Functor field being compared | `Quot.lift` call | `β` | `f` | `h` | no lift above | Total |
|---|---:|---:|---:|---:|---:|---:|
| `map` (M1) | 1766461 | 128 | 40 | 80 | 24 | 272 |
| `map_comp`, statement (M2) | 15683497 | 128 | 40 | 80 | 8 | 256 |
| `map_comp`, statement (M4) | 28620133 | 64 | 40 | 80 | 8 | 192 |
| `map_comp`, statement (M3) | 38028749 | 0 | 40 | 80 | 8 | 128 |
| `map_comp`, statement, outside M2–M4 | none | | | | 24 | 24 |
| `map_id`, statement | none | | | | 12 | 12 |
| `obj` and before the functor | none | | | | 12 | 12 |
| **Total** | 4 lifts | 320 | 160 | 320 | 96 | **896** |

- **Which lift.** In M1 it is the `map` of `CategoryTheory.Quotient.lift`, applied to the tensor bifunctor on complexes followed by the quotient functor to the homotopy category. [first-lift-arguments.txt](first-lift-arguments.txt) prints its six arguments on both sides. The four lifts have the same parent: `NatTrans.app → proj NatTrans.0 (Functor.map …) → Quot.lift`.
- **Which part of the lift, in M1.** `β` is the type of natural transformations between two functors: 64 requests in the source functor and 64 in the target functor. `f` gives 8 in the component map and 32 in the naturality statement. `h`, the proof that the lift respects the relation, gives 40 on each side of its equation.
- **They come in fours.** The four fields of one tensor bicomplex that state `d = 0` or `d ≫ d = 0` are compared together, 224 requests for each field.
- **Receiver.** All 896 requests have the same pair of group instances. The endpoints differ every time as written, so the result of an earlier comparison is never found. They differ mostly in the names of bound variables. With the variables numbered by first occurrence, the 272 requests in M1 are only 6 different comparisons, and the 248 below the lift only 2. (Corrected: an earlier version said 216 classes; that count also distinguished unrelated local variables in the context.)
- **Cache.** The reduction of the group projection is found in the cache in 895 of 896 requests. The first request costs 801,472 steps and each of the others exactly 801,044.
- **P1 and P3.** Both are already in the statement of the conversion, on the inferred side only, and every ancestor inherits them. P1 enters `homGroup` in the instance, the source and the target. P3 enters only in the source and target.

One complete path is in [homgroup-representative-call-1766769.md](homgroup-representative-call-1766769.md).

## Part III. One comparison: 1766769

Each probe runs in a new checker with the captured terms and local context, except where the table says otherwise. All rows are in [homgroup-single-cost.tsv](homgroup-single-cost.tsv).

| Probe | Steps |
|---|---:|
| The pair, first run and repeated in a new checker | 801,905 |
| Left with left; right with right | 1 |
| P1 aligned | 801,749 |
| P3 aligned | 801,763 |
| P1 and P3 aligned | 1 |
| Group instance aligned | 801,880 |
| Source aligned | 618,059 |
| Target aligned | 629,846 |
| Source and target aligned, instance and law proofs left as they are | **83** |
| Instance alone compared with instance; source with source; target with target | 37; 325; 325 |

The endpoints are cheap to compare directly (325 steps each), but the kernel never does this first. `Preadditive.homGroup` is a structure projection, so both sides are unfolded to `AddCommGroup.mk`, and the endpoints then appear inside every field and every law.

**Where the 801,905 steps go**

| Part | Steps | Share |
|---|---:|---:|
| Law statements compared as arguments of `Function.Injective.addGroup` (while comparing `toAddSemigroup`) | 225,487 | 28.1% |
| Law statements compared again as fields of the Sheaf-level group | 219,296 | 27.3% |
| Proofs inside the operations (naturality, linearity), outside the laws | 54,468 | 6.8% |
| Nested functor-level `homGroup`, below the field `zero` | 289,843 | 36.1% |
| Everything else: unfolding, operations | 12,811 | 1.6% |

Of the nested 289,843 steps, 250,414 are again law statements. The three `ModuleCat`-level comparisons inside it cost 75, 54 and 54.

**Fields compared alone, each in a new checker.** These inclusive costs overlap and must not be added.

| Field | Steps |
|---|---:|
| `toAddSemigroup` | 292,182 |
| `zero` (contains the nested `homGroup`) | 291,457 |
| `add`; `neg`; `sub`; `nsmul`; `zsmul` (functions) | 14,227; 12,896; 14,497; 14,804; 14,870 |
| `zsmul_zero'` | 148,525 |
| `nsmul_zero` | 59,200 |
| `add_assoc`; `nsmul_succ`; `zsmul_succ'`; `zsmul_neg'` | 32,858; 32,005; 32,247; 31,763 |
| `sub_eq_add_neg`; `neg_add_cancel`; `add_comm` | 31,320; 30,225; 27,215 |
| `zero_add`; `add_zero` | 17,631 each |

For every law, comparing the two proofs costs 13 to 15 steps more than comparing their two statements. The proof bodies are never opened. With P1 or P3 aligned, every field changes by only 131 or 142 steps, so no field becomes cheap until both are aligned.

**Cache**

| Probe | Steps |
|---|---:|
| Same pair again in the same checker | 1 |
| Both sides reduced first | 801,823 |
| After the pair: same instances, other local variables in the endpoints | 801,359 |
| After the pair: instance written in its other, equal form | 24 |
| After the pair: P1 written in its other form everywhere on the left | 605,514 |
| Cached reduction of `Preadditive` projections disabled | 802,624 |

Preparing the reduction changes at most 719 steps. Only the result of comparing the same terms helps, and new local variables make the terms new.

## Classification

- **Divergence-driven: the trigger.** Two endpoint terms that differ in P1 and P3 turn 83 steps into 801,905.
- **Field accumulation: most of the cost.** 444,783 steps (55.5%) compare Sheaf-level law statements, in two rounds.
- **Nested amplification:** 289,843 steps (36.1%), one functor-level `homGroup`, itself mostly law statements.
- **Cache:** no amplification. Results are reused inside one comparison, but not between the 896.

The number of requests and the cost of one request have the same cause: Lean compares the statements of two proofs when the proofs are written differently. This gives 896 statements `d = 0` or `d ≫ d = 0` above `homGroup` and the law statements inside it. It agrees with the earlier test in which the kernel skips proof arguments ([PREVENTION-REPORT](../PREVENTION-REPORT.md)).

## What is observed

- Every arrow in the paths is a recorded caller and callee in one run. Position `-1` in the tables means that the kernel unfolded or reduced a side before the next comparison, so the child is not literally an argument of its parent.
- The body of the lambda in `Quot.lift` was not traced as an evaluation, because it is never applied here. It is only compared, as argument 3.
- The aligned variants replace P1 or P3 by the proof that it abbreviates. They are probes, not proposed source changes.
- The link to the kernel skipping proof arguments is an inference from two separate experiments.

To repeat the runs: [repro](repro) has the kernel patch, which only observes unless `KBLOCK` is set, the Lean probes and the table scripts.
