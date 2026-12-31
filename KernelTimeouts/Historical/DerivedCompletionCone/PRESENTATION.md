# Presenting the DCC blow-up: what to show, and with which files

A proposal based on [PREVENTION-REPORT.md](PREVENTION-REPORT.md). Units as there: **HB** is `IO.getNumHeartbeats`, **steps** are kernel steps.

## 1. What to show

1. **The declaration.** Two lines that look harmless: the same functor is written in the type and in the value.
2. **The symptom.** 22 minutes with the functor written out, a few seconds with a name for it.
3. **The three conditions.** Only one side has abstracted proofs; `tensorLeft` is an `abbrev`; the kernel compares the statements of two proofs. Removing any one is enough.
4. **Why it multiplies.** 896 comparisons of two groups of about 800,000 steps each, all from four proofs that something is `0`.
5. **The small reproduction.** Grid and Layers, `Init` only, where a reader can change one word.
6. **The fixes**, with the table of the report and the 700 modules.

We would leave out the traces from `whiskerRight` to `Quot.lift`, the call numbers and hashes, and the two appendices of the report. They can stay in the repository as evidence.

## 2. DCC from Mathlib in one file

**Yes, and in far fewer than 100,000 lines:** [`standalone/DccStandalone.lean`](standalone/DccStandalone.lean) has 2,948 lines and imports only Mathlib.

| | Lines |
| --- | ---: |
| All project modules below DCC (105) | 13,166 |
| Declarations that DCC really uses (174, in 33 modules) | 1,312 |
| The file: these declarations, the `simp` lemmas of the modules, and the `variable`, `open` and `namespace` lines | 2,948 |

- It compiles with Lean 4.33.1 and the Mathlib of the DCC experiments in about 2 minutes, without extra options.
- The slow declaration `realInlineCone` is at the end. `derivedCompletionCone` in the same file is the fast version, with the name. Both behave as in the project:

| Final comparison | Steps, this file | Steps, project | Comparisons, both | Sheaf `homGroup`, both |
| --- | ---: | ---: | ---: | ---: |
| slow, functor written out | 718,647,893 | 718,647,938 | 43,909,377 | 896 |
| fast, functor named | 118 | 118 | 34 | 0 |

- The slow declaration is added with `debug.skipKernelTC`, so that the file compiles. Without that option the kernel check runs.
- A script made the file from 34 modules of the project. It is not polished: it still has the module names as headings and more imports than needed.
- Four results are `sorry`, as in the revision of the project that we used for DCC: K-injective resolutions, the derived monoidal structure, sheafification, and a flat separator. All four are propositions, so they do not add data to the comparison. For a public version one may want to fill them from the current project.
- We did not try to make it shorter by hand.

## 3. Diagnostic scripts

**For the reader, no patched Lean needed**

| File | What it does |
| --- | --- |
| [`standalone/ConversionCost.lean`](standalone/ConversionCost.lean) (new) | `#conversion_cost decl` prints the cost of the final comparison and the abstracted proofs that occur on one side only. It takes any definition; we ran it on Grid and Layers |
| [`prevention/Dcc.lean`](prevention/Dcc.lean) | Checks DCC again with proofs abstracted on both sides, on neither, or in the type only |
| [`prevention/Replay.lean`](prevention/Replay.lean) | Kernel cost of whole modules, for testing a kernel change on a library |

On the reproduction, `#conversion_cost canonicalSections` prints for Layers:

```
abstracted proofs only in the type: []
abstracted proofs only in the value: [canonicalSections._proof_1]
checking the value: 790
final comparison: 79961918 (result: true)
```

**For a kernel trace, with a patched Lean**

| File | What it does |
| --- | --- |
| [`../Anatomy/kernel/`](../Anatomy/kernel/) | General: counts or records every comparison, for any declaration. Patches for 4.33.1 and 4.35.0, with build notes |
| [`proof-families/repro/observer.patch`](proof-families/repro/observer.patch) | Records the comparisons above each `homGroup`, with their cost; can also skip chosen proofs (`KQ_SKIPN`). This gave the numbers of section 3 of the report |
| [`homgroup-provenance/repro/`](homgroup-provenance/repro/) | `parse.py` prints the path from the top to one `homGroup`; `cost.py` splits its cost into operations and laws |

**The second group is not ready for readers.** The patch and scripts contain the names `homGroup` and `realInlineCone` and some call numbers of DCC. For the presentation we suggest one cleaned version: a single patch with the constant to look for as a parameter, and one script that does the grouping of section 4. It would work for DCC and for the reproduction. This is not written yet.

## 4. How we found `homGroup`

1. **Follow the most expensive child** (Tensor, 11 December). From the top we always went to the most expensive comparison below. This led to the first `Quot.lift` and its arguments, and then stopped being useful: no single comparison is expensive. In DCC the most expensive one costs 22 steps by itself.
2. **Group by name instead.** For each comparison we took the constant at the head of the two terms and added up the cost of everything below it. To count nothing twice, a comparison inside another one with the same name was not counted again. One name covered almost everything: `Preadditive.homGroup`, with 98.2% of the calls ([report](../SlowDerivedTensor/EXPERIMENTS-SDT-TENSOR-DOMINANT-COSTS.md)).
3. **Check it on DCC** (16 December). In the four large comparisons of `map`, `homGroup` covers 679,285,312 of 680,131,516 steps ([report](EXPERIMENTS-DCC-INTRINSIC-COST-AND-CONTEXTUAL-REPETITION.md)).
4. **Go upwards** (27 December). For each of the 896 sheaf `homGroup` comparisons we listed what is above it. Every one lies in one of four proofs of the double complex, in the `0` of the statement.
5. **Test the cause.** We let the kernel accept these four proofs without comparing their statements: 143,543 steps instead of 718,647,938, and no sheaf `homGroup` comparison left.

**What is useful elsewhere:**

- When the cost is spread over millions of cheap comparisons, a list of the most expensive ones shows nothing. Add up the cost by name.
- The name tells where the time goes, not why. The reason came from steps 4 and 5.
- Several names on one path all have a high share. `Quot.lift` does too. The useful one is the lowest name that still covers almost everything.

## 5. The fixes

**Kernel**, as separate patches against Lean 4.33.1:

| Patch | Change | DCC (HB) | 699 other modules |
| --- | --- | ---: | ---: |
| [`skip-proof-arguments.patch`](prevention/skip-proof-arguments.patch) | two applications of the same function: skip arguments that are proofs | 3,083,299,367 → 166,475 | −25.5% |
| [`nested-projections.patch`](prevention/nested-projections.patch) | lean4#16973: do not compare whole structures for one field | 3,083,299,367 → 4,533,682 | −5.2% |

We suggest presenting the first as the main fix, together with the argument why it is sound (section 3c of the report) and the remark that the Lean developers have not reviewed it. The two files are the two switches `P` and `N` of [`kernel-switches.patch`](prevention/kernel-switches.patch) without the switches. The numbers were measured with the switches. The separate patches apply and compile, but we did not build a complete Lean from them.

**Mathlib:** `@[reducible] def` for `tensorLeft` and `tensorRight`; an own `def` for the group in `Preadditive.fullSubcategory`.

**In a project:** a name for the functor in the statement.

**Elaborator:** leave a proof alone in the value when it also occurs in the type. This is only an idea; there is no patch.
