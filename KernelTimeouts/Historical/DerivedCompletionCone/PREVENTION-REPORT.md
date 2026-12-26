# How to prevent the DCC kernel blow-up

This answers the five points raised about DCC: is each one right, what fixes it, what we had already covered, and how much of it applies to our reproduction. The fixes were run, on DCC, on a second real case and on the reproduction.

DCC is `HistoricalR2.realInlineCone` (Lean 4.33.1). HB here means the allocation count from `IO.getNumHeartbeats`, for checking the whole declaration in a fresh kernel. **It cannot be compared with the 718,647,936 of our earlier DCC reports.** That number counts kernel steps, which is what `maxHeartbeats` limits. The same check is about 4.3 times larger in the unit used here.

## Summary

**The blow-up needs three things at once.** Removing any one of them is enough.

| | What goes wrong | Where | Your point |
| --- | --- | --- | --- |
| A | The declared type and the value contain different forms of the same proof | Lean elaborator (`abstractNestedProofs`) | 1 |
| B | No ordinary definition stops the comparison, so the kernel opens the monoidal structure and the groups | Mathlib (`tensorLeft`, `fullSubcategory`) | 2, 4, 5 |
| C | For two proofs, the kernel compares the statements they prove, in full | Lean kernel | 3 |

**What we recommend**

1. **Mathlib, small change:** make `tensorLeft` and `tensorRight` `@[reducible] def` instead of `abbrev`. The kernel then compares arguments first, and tactics still unfold them.
2. **Mathlib, small change:** give the group in `Preadditive.fullSubcategory` its own `def`.
3. **Lean kernel, best general fix:** when two applications of the same function are compared, skip the arguments that are proofs. DCC drops from 3.08 billion HB (22 minutes) to 166,475 (well under a second). Over 699 other modules the kernel does 25% less work, and nothing fails.
4. **Do not** ask for "arguments first" on every projection or `abbrev`. It fixes DCC but makes some Mathlib modules tens to over a thousand times slower.

None of these is in Lean 4.37.0-rc2 or current Mathlib as far as we found.

## What each fix does

HB for the whole declaration. The last two columns are the reproduction files in `repro/polished/`.

| Fix | DCC | Grid (900 targets) | Layers (128 targets) |
| --- | ---: | ---: | ---: |
| **None** | 3,083,299,367 | 70,130,385 | 79,962,266 |
| **Point 1:** abstract proofs in type and value | 13,817,154 | 376 | 298 |
| Point 1: abstract in neither | 13,877,506 | 391 | 311 |
| Point 1: abstract in the type only | over 1,500 s | 70,130,262 | 79,962,105 |
| **Point 2:** `@[reducible] def` for `tensorLeft` (reproduction: `def` for the helper) | 13,824,409 | 326,878 | 90,951 |
| **Point 3:** kernel skips proof arguments | 166,475 | 3,855,686 | 1,096,186 |
| **Point 4:** kernel compares arguments of projections first | 84,353 | 1,270,844 | 232,031 |
| **Point 5:** own `def` for the group | 3,433,706 | 2,995,864 | 999,665 |
| Point 5: group written out without `Function.Injective.addGroup` | 2,344,836,777 | does not apply | does not apply |
| Lean issue #16973 (nested projections) | 4,533,682 | 2,582,638 | 880,819 |
| Point 3 and #16973 together | 162,977 | 1,560,965 | 260,135 |

About 13.8 million HB remain in DCC after points 1 and 2. This is a different part of the check (about 1.6 s); we did not trace it. The point 5 and kernel fixes remove most of it too.

**A second real case.** We took the comparison behind SlowDerivedTensor, stated over a general site. It gives the same picture: 113,415 HB with point 3, 189,684 with point 4, 3,173,788 with point 5 and 4,265,343 with #16973. Without a fix it did not finish in 25 minutes.

## The five points

### 1. Why does `abstractNestedProofs` change only one side?

**Correct, and it is what starts the problem.** Lean abstracts proofs only in the value of a definition (`PreDefinition.abstractNestedProofs`). The code has done this since 2020 and we found no stated reason for leaving the type out.

Doing both sides was tried twice, and dropped because other things broke, not because it was unsound:

- [lean4#7180](https://github.com/leanprover/lean4/pull/7180) (February 2025): the Mathlib build failed.
- [lean4#7345](https://github.com/leanprover/lean4/pull/7345) (March 2025): the benchmarks improved, but the build broke. `simp` picked different lemmas, and `rw` failed with "motive is not type correct". It was closed in favour of the less invasive [#5998](https://github.com/leanprover/lean4/pull/5998).

What matters is that both sides agree. Abstracting neither works as well as abstracting both, and abstracting only the type is as bad as abstracting only the value. So another option is to **leave a proof alone in the value when the same proof occurs in the type**. That would not change any statement, which is what broke before. We tested its effect on the kernel only (the row "abstract in neither"); the elaborator change is not written.

### 2. Should `tensorLeft` be a `def`?

**Correct.** `tensorLeft X` is an `abbrev` for `(curriedTensor C).obj X`. The kernel unfolds it on both sides before looking at the arguments, and the whole monoidal structure comes with it.

`@[reducible] def` is enough. In Lean, `abbrev` does two things: it makes tactics unfold the name, and it tells the kernel to unfold it early. `@[reducible] def` keeps the first and drops the second. This is also the fix that was used for SlowDerivedTensor.

You suggested defining `tensorLeft` first and building `curriedTensor` from it. That should help in one more case, when someone writes `(curriedTensor C).obj X` directly. We did not test it.

**The general rule:** an `abbrev` whose body is a field of a large structure should be a `@[reducible] def`. `tensorRight` has the same shape.

### 3. Why does the kernel compare `map_comp`?

**It does not need to.** The `ext` lemma plays no role here, because the kernel does not use lemmas. It compares two `Functor.mk` terms argument by argument, and `map_comp` is one of the arguments.

The kernel never compares the two proofs themselves. It compares the statements they prove (`is_def_eq_proof_irrel`), and here these statements contain the whole composite functor. In DCC, `map_comp` alone takes about 67% of the final comparison.

**This is not needed for soundness, by the following argument.** Both applications are already type-checked, and their other arguments are being compared anyway. If those are equal, the expected types of the proof argument are equal too, so the two proofs are equal by proof irrelevance. The argument is ours and has not been reviewed by the Lean developers.

We patched the kernel this way (about 10 lines). It is the most effective fix we have. A related change, [lean4#15103](https://github.com/leanprover/lean4/pull/15103), avoids reducing the proofs but still compares their statements.

### 4. Why does accessing `whiskerRight` open the monoidal structure?

**Correct.** `whiskerRight` is a structure field applied to arguments. For that form the kernel evaluates the structure at once and continues in the original construction. It does not first check whether the two structures and the arguments agree.

There are two ways to stop this:

- **In Mathlib:** put a `def` above it, so that the comparison never gets there. Point 2 does this for DCC. We did not find or test a separate fix at `whiskerRight` itself.
- **In the kernel:** compare the structure and the arguments first. This works on DCC but **is not safe in general**, see the next section. An earlier attempt, [lean4#9124](https://github.com/leanprover/lean4/pull/9124), was dropped because it broke some Mathlib modules. [#16088](https://github.com/leanprover/lean4/issues/16088) and [#16613](https://github.com/leanprover/lean4/issues/16613) are open.

### 5. Can the group in `fullSubcategory` be changed?

**Yes, but the useful change is a name, not a different formula.** Removing `Function.Injective.addGroup` and writing every field out saves only 24%, and the check still takes 17 minutes.

What works is giving the group its own `def`:

```lean
@[implicit_reducible]
def fullSubcategoryHomGroup (Z : ObjectProperty C) (P Q : Z.FullSubcategory) : AddCommGroup (P ⟶ Q) :=
  { zero := Z.homMk 0
    __ := InducedCategory.homEquiv.addCommGroup }

instance fullSubcategory (Z : ObjectProperty C) : Preadditive Z.FullSubcategory where
  homGroup P Q := fullSubcategoryHomGroup Z P Q
  ...
```

The two groups are then two applications of the same `def`, and the kernel compares `P` and `Q` instead of all fields and laws. The new instance equals the old one by `rfl`.

The kernel side of this point is [lean4#16973](https://github.com/leanprover/lean4/issues/16973): for `(group).zero` it compares the whole groups. The fix proposed there also works on DCC.

## Are the kernel changes safe for the rest of Mathlib?

We replayed the same 700 modules, chosen at random from 3,048 Mathlib and Weil modules in the DCC build, with each patched kernel. The module that DCC's definitions come from happened to be in the sample. It is left out of the first column, because it would flatter the changes.

| Kernel change | Total kernel HB | More than 20% slower | Over 300 s | Slowest case |
| --- | ---: | ---: | ---: | --- |
| **Skip proof arguments (point 3)** | **−25.5%** | **0** | **0** | 1.05 times |
| **#16973** | **−5.2%** | 2 | 0 | 1.24 times |
| Both of the above | −26.6% | 0 | 0 | 1.04 times |
| Arguments first for projections (point 4) | worse | 34 | 5 | 61 times |
| Arguments first for projections, patch from #16088 | worse | 27 | 0 | 1,422 times |
| Arguments first for every `abbrev` | worse | 40 | 5 | 367 times |

"More than 20% slower" counts modules above 200,000 HB, about 420 of them. No module was rejected by any of the kernels.

Comparing arguments first is a bet that they are equal. When they are not, all that work is wasted, and it can be repeated at every level.

## What was covered, and what was open

| Point | Known before this report | New here | Still open |
| --- | --- | --- | --- |
| 1 | The one-sided abstraction, the two proofs that differ, aligning them fixes DCC | Why both sides were not done; "neither" works as well; "type only" is as bad | An elaborator change that leaves shared proofs alone |
| 2 | A regular `tensorLeft` fixes DCC | `@[reducible] def` is enough | Building Mathlib with the change |
| 3 | The cost of `map` and `map_comp` | It can be skipped; tested on DCC and 700 modules | Review by the Lean developers; the full Mathlib build |
| 4 | The traces from `whiskerRight` down | The kernel fix works on DCC but harms other modules | A fix in Mathlib at this place |
| 5 | Where the group and `Function.Injective.addGroup` come from | A named `def` works; removing `Function.Injective.addGroup` does not | Building Mathlib with the change |

## How much applies to our reproduction

| Point | In the reproduction | Same behaviour as DCC? |
| --- | --- | --- |
| 1 | One proof, `StableZero (zerosOf paEval)`, is abstracted in the value only | Yes |
| 2 | `middleObjects` is an `abbrev`; `def` makes it fast | Yes |
| 3 | The statements of the eight group laws are about 90% of a group comparison | Yes, but the statements are group laws. There is no functor and no `map_comp` |
| 4 | The group field applied to arguments (`homGroup X`) is opened in the same way. There is no monoidal structure and no `whiskerRight` | Partly |
| 5 | `homGroup` is opened for every target; a named `def` helps | Yes for the group. `Function.Injective.addGroup` has no counterpart |

So the reproduction shows points 1, 2, 3 and 5, and the kernel rule behind point 4. It does not show the way through `whiskerRight` itself.

## Limits

- The Mathlib changes were tested by swapping the definition in the kernel or in a local copy, not by rebuilding Mathlib. Proofs that rely on the current form may need repair.
- "Abstract in both" and "neither" were made by rewriting the finished declaration, not by changing the elaborator.
- The 700 modules are a sample.

## Files

[`prevention/`](prevention/) has the kernel patch with one switch per change, the DCC, SlowDerivedTensor and reproduction sources, all results, and the per-module numbers.
