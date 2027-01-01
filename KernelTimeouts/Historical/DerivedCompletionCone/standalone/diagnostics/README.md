# The prevention report, measured again on the standalone DCC

All DCC numbers of [PREVENTION-REPORT.md](../../PREVENTION-REPORT.md), measured again on [`DccStandaloneNoSorry.lean`](../DccStandaloneNoSorry.lean), which has no `sorry` and imports only Mathlib. "Project" is the number in the report.

**Result: every conclusion of the report holds, and almost every number is the same.** Steps differ by at most 90, apart from the one row marked in section 2. Heartbeats (HB) of DCC differ by less than 2%, and by less than 0.2% for every fix we recommend.

Two checks that had not finished in the report have now finished: "abstract in the type only" costs the same as no fix, and the second real case without a fix needs 3,067,749,704 HB.

## How to repeat it

[`run.sh`](run.sh) contains every run. The last column of each table is the name to give it:

```
./run.sh setup             # compile the standalone file once
./run.sh s_zero hb_P       # two of the runs
./run.sh list              # all runs with their settings
```

| Runs | Lean | Patch |
| --- | --- | --- |
| `s_…`, `g_…`, `n_…`, `tensorLeft_steps` | kernel trace; read the output with [`defeq_report.py`](../../../../DefeqTrace/defeq_report.py) | [`DefeqTrace/defeq-trace.patch`](../../../../DefeqTrace/defeq-trace.patch) |
| `hb_…`, `sdt_…` | one switch for each kernel change | [`prevention/kernel-switches.patch`](../../prevention/kernel-switches.patch) |
| `pair_…`, `requests` | takes one `homGroup` comparison out of the check and repeats it alone | [`explicit-zero/repro/observer.patch`](../../explicit-zero/repro/observer.patch) |

The files are the ones used for the report, with the standalone file as import. All numbers are in [`results.tsv`](results.tsv).

## What each fix does (sections 1 to 4)

HB for the whole declaration.

| | HB, project | HB, standalone | File | Run |
| --- | ---: | ---: | --- | --- |
| no fix | 3,083,299,367 | 3,083,199,247 | [Dcc.lean](Dcc.lean) | `hb_none` |
| abstract proofs in type and value | 13,817,154 | 13,816,594 | [Dcc.lean](Dcc.lean) | `hb_abstract_both` |
| abstract in neither | 13,877,506 | 13,875,840 | [Dcc.lean](Dcc.lean) | `hb_abstract_none` |
| name the functor in the statement | 13,813,808 | 13,813,152 | [DccNamedDef.lean](DccNamedDef.lean) | `n_def` |
| abstract in the type only | over 1,500 s | 3,083,532,627 | [Dcc.lean](Dcc.lean) | `hb_abstract_typeonly` |
| `@[reducible] def` for `tensorLeft` | 13,824,409 | 13,823,188 | [DccReducible.lean](DccReducible.lean) | `hb_tensorLeft` |
| kernel skips proof arguments | 166,475 | 166,736 | [Dcc.lean](Dcc.lean) | `hb_P` |
| own `def` for the group | 3,433,706 | 3,434,352 | [DccGroup.lean](DccGroup.lean) | `hb_group_H` |
| Lean issue #16973 | 4,533,682 | 4,534,721 | [Dcc.lean](Dcc.lean) | `hb_N` |
| skipping proof arguments and #16973 | 162,977 | 163,258 | [Dcc.lean](Dcc.lean) | `hb_PN` |
| written out, no own `def` (`FixE`) | 2,344,836,777 | 2,344,642,081 | [DccGroup.lean](DccGroup.lean) | `hb_group_E` |

The last row is the control for section 4: the same group with every field written out, but without a name of its own.

**The second real case** (the comparison behind SlowDerivedTensor):

| | HB, project | HB, standalone | File | Run |
| --- | ---: | ---: | --- | --- |
| kernel skips proof arguments | 113,415 | 114,333 | [Sdt.lean](Sdt.lean) | `sdt_P` |
| own `def` for the group | 3,173,788 | 3,156,283 | [Sdt.lean](Sdt.lean) | `sdt_H` |
| Lean issue #16973 | 4,265,343 | 4,247,852 | [Sdt.lean](Sdt.lean) | `sdt_N` |
| arguments of projections first | 189,684 | 185,689 | [Sdt.lean](Sdt.lean) | `sdt_W` |
| no fix | over 25 min | 3,067,749,704 | [Sdt.lean](Sdt.lean) | `sdt_none` |

## Section 1: naming the functor

Steps for the final comparison.

| | Steps, project | Steps, standalone | File | Run |
| --- | ---: | ---: | --- | --- |
| functor written out in the type | 718,647,938 | 718,647,893 | [Steps.lean](Steps.lean) | `s_none` |
| functor named, `def` | 118 | 118 | [DccNamedDef.lean](DccNamedDef.lean) | `n_def` |
| functor named, `@[reducible] def` | 118 | 118 | [DccNamedReducibleDef.lean](DccNamedReducibleDef.lean) | `n_reducible` |
| functor named, `abbrev` | 118 | 118 | [DccNamedAbbrev.lean](DccNamedAbbrev.lean) | `n_abbrev` |
| control: named, proofs in its body not abstracted | 718,647,942 | 718,647,897 | [DccControlRawBody.lean](DccControlRawBody.lean) | `n_raw` |
| control: functor written out again in a second declaration | 718,647,942 | 718,647,897 | [DccControlWrittenOut.lean](DccControlWrittenOut.lean) | `n_out` |
| the two diagrams, literally the same | 1 | 1 | [WhereItStops.lean](WhereItStops.lean) | `n_stop` |
| `K` against `id K`, all proofs agree | 3,652 | 3,652 | [WhereItStops.lean](WhereItStops.lean) | `n_stop` |

`K` against `id K` takes 363 comparisons in both versions and reaches no `homGroup`.

## Section 2: `tensorLeft`

| | Steps, project | Steps, standalone | File | Run |
| --- | ---: | ---: | --- | --- |
| `tensorLeft` as `@[reducible] def` | 535 | 557 | [StepsReducible.lean](StepsReducible.lean) | `tensorLeft_steps` |

This is the only step count that differs by more than 90. The comparison still ends at the arguments of `tensorLeft`, and no `homGroup` is reached.

## `uncurry.obj`: unfolded before its argument is compared

Not in the original report. At `uncurry.obj F =?= uncurry.obj F'` the kernel unfolds at once, because the head is the projection `Functor.obj`. All fields of the uncurried functor are then compared. It does this although `F` and `F'` were already found equal, for 3.2 million steps, in the statement of another argument.

| | Steps | Comparisons | HB, whole declaration |
| --- | ---: | ---: | ---: |
| unchanged | 718,647,893 | 43,909,377 | 3,083,199,247 |
| test in the kernel: compare the arguments of `uncurry.obj` first | 3,220,947 | 198,072 | 28,299,111 |
| **change in the source: [`uncurryObj.patch`](uncurryObj.patch)** | **3,220,880** | 198,049 | **27,564,719** |
| **change in Mathlib: [`uncurryObj-mathlib.patch`](uncurryObj-mathlib.patch)**, DCC file unchanged | **3,220,922** | 198,050 | **27,565,708** |

**The change in Mathlib** moves the content of the `obj` field of `uncurry` into a definition `uncurryObj`, as Mathlib already does for `curry` and `curryObj`. It is for the Mathlib commit of this file (Lean 4.33.1). All of Mathlib compiles; outside `Currying.lean` nothing had to be changed.

**The change in the source.** The first patch is for `DccStandaloneNoSorry.lean`. It adds `uncurryObj F := uncurry.obj F` as an `@[implicit_reducible] def` and uses it in `leftDerived₂`. One proof needs one more line; the rest of the file compiles unchanged and without new axioms. To repeat these rows, apply one of the patches, compile the file (and Mathlib, for the second patch), and run [Steps.lean](Steps.lean) and [Dcc.lean](Dcc.lean) with it. `run.sh` does not include these runs.

It has not been measured on the second real case.

## The fixes as changes in Mathlib

Each row is Mathlib (the commit of this file, Lean 4.33.1) with the patch, compiled completely. `DccStandaloneNoSorry.lean` is unchanged and compiles in every case.

| Change in Mathlib | Steps | Comparisons | HB, whole declaration | Other changes needed in Mathlib |
| --- | ---: | ---: | ---: | --- |
| none | 718,647,893 | 43,909,377 | 3,083,199,247 | |
| [`tensorLeft`, `tensorRight` as `@[reducible] def`](mathlib-patches/tensorLeft.patch) | 557 | 190 | 13,819,019 | none |
| [`curriedTensorObj`](mathlib-patches/curriedTensorObj.patch), a `def` for the `obj` field of `curriedTensor` | 607 | 191 | 13,817,430 | none |
| [`uncurryObj`](uncurryObj-mathlib.patch), a `def` for the `obj` field of `uncurry` | 3,220,922 | 198,050 | 27,565,708 | one line in a proof in the same file |
| [all three](mathlib-patches/all-three.patch) | 557 | 190 | 13,812,904 | the same line |

- The first two stop the comparison at the entrance, `tensorLeft X`. They work on the functor `tensorLeft X`, not on a comparison that starts at the object `X ⊗ Y`.
- `uncurryObj` stops it inside `X ⊗ Y`.
- Only DCC was measured.

## Section 3: which proofs matter

Steps for the final comparison when the kernel accepts some proofs without comparing their statements.

**3a. All other proofs**

| | Steps, project | Steps, standalone | Sheaf `homGroup`, both | File | Run |
| --- | ---: | ---: | ---: | --- | --- |
| compatibility with homotopy | 461,996,014 | 461,995,969 | 576 | [Steps.lean](Steps.lean) | `s_respect` |
| existence of the total complex | 301,661,150 | 301,661,105 | 376 | [Steps.lean](Steps.lean) | `s_exist` |
| `map_comp` of the uncurried functor | 237,421,700 | 237,421,682 | 296 | [Steps.lean](Steps.lean) | `s_mapcomp` |
| all functor laws | 73,812,376 | 73,812,466 | 92 | [Steps.lean](Steps.lean) | `s_functor` |
| all proofs outside the double complex | 19,266,396 | 19,266,486 | 24 | [Steps.lean](Steps.lean) | `s_outside` |
| proofs inside the group operations | 124,400,130 | 124,400,085 | 896 | [Steps.lean](Steps.lean) | `s_ops` |
| group laws | 96,053,370 | 96,053,325 | 896 | [Steps.lean](Steps.lean) | `s_law` |
| all proofs inside a group | 21,188,968 | 21,188,923 | 896 | [Steps.lean](Steps.lean) | `s_inside` |
| both groups together | 584,434 | 584,524 | 24 | [Steps.lean](Steps.lean) | `s_both` |
| every proof | 13,503 | 13,593 | 0 | [Steps.lean](Steps.lean) | `s_all` |

**3b. The four proofs of the double complex**

| | Steps, project | Steps, standalone | Sheaf `homGroup`, both | File | Run |
| --- | ---: | ---: | ---: | --- | --- |
| `_proof_1`, `_proof_2` | 359,515,601 | 359,515,556 | 448 | [Steps.lean](Steps.lean) | `s_shape` |
| `_proof_3`, `_proof_4` | 359,405,790 | 359,405,745 | 448 | [Steps.lean](Steps.lean) | `s_square` |
| all four | 272,948 | 272,948 | 0 | [Steps.lean](Steps.lean) | `s_zero` |
| all four and `_proof_5` | 143,543 | 143,498 | 0 | [Steps.lean](Steps.lean) | `s_zero5` |
| only `_proof_5` | 718,518,435 | 718,518,390 | 896 | [Steps.lean](Steps.lean) | `s_p5` |

- The report's number for "all four" was already measured on the standalone file.
- In the unchanged check, `map` takes 218,155,960 steps and `map_comp` 481,226,472 (report: 218,155,978 and 481,226,499). Both are in the trace of `s_none`.
- Each of the four proofs is compared 224 times. For `_proof_1`, everything except the `homGroup` costs about 620 steps per comparison.
- Up to variable names there are 10 different sheaf `homGroup` comparisons (run `requests`; report: 10).

**One name is different.** The compatibility with homotopy that the report counts under `Quotient.lift₂` is `bifunctorMapHomotopyCategory._proof_4` in the standalone file. Lean chose another name for the auxiliary theorem. `run.sh` includes it in the family of the functor laws.

## Section 4: own `def` for the group

The HB are in the first table. The final comparison takes 936,303 steps (run `g_own`; not in the report). The 896 `homGroup` comparisons are still there, but together they cost only 24,262 steps.

## Appendix A: arguments of projections first

| | HB, project | HB, standalone | File | Run |
| --- | ---: | ---: | --- | --- |
| arguments of projections first | 84,353 | 83,059 | [DccGroup.lean](DccGroup.lean) | `hb_group_W` |
| arguments of projections first, patch from #16088 | 84,891 | 83,747 | [Dcc.lean](Dcc.lean) | `hb_J` |
| arguments first for every `abbrev` | 82,231 | 80,949 | [Dcc.lean](Dcc.lean) | `hb_A` |

## Appendix B: the explicit `zero`

Steps.

| Definition | One `homGroup`, project | standalone | Final comparison, project | standalone | Speed-up | Runs |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Mathlib | 801,905 | 801,905 | 718,647,938 | 718,647,893 | 1.0 | `pair_mathlib`, `s_none` |
| every operation written with `homMk` | 605,918 | 605,918 | 543,060,591 | 543,060,546 | 1.3 | `pair_direct`, `g_direct` |
| inherited, `zero` replaced by the same zero | 512,031 | 512,031 | 458,920,834 | 458,920,789 | 1.6 | `pair_sameZero`, `g_sameZero` |
| inherited, nothing replaced | 317,881 | 317,881 | 284,996,452 | 284,996,407 | 2.5 | `pair_inherited`, `g_inherited` |

The two parts of the extra cost are unchanged: 194,150 steps for replacing a field at all, and 289,874 for the implementation `Z.homMk 0`. The other 56 single comparisons of [`explicit-zero.tsv`](../../explicit-zero/explicit-zero.tsv) also gave the same numbers.

## Not repeated

- The 700 modules, and the kernel changes tested on them. They do not use DCC.
- The Grid and Layers reproductions.

The 143,498 steps of "all four and `_proof_5`" and the small differences in HB come from the different imports and auxiliary names. The machine was shared, so we give no times.
