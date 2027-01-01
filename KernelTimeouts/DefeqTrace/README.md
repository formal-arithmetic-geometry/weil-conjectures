# Finding out why a kernel comparison is slow

Two files, for any declaration:

- [`defeq-trace.patch`](defeq-trace.patch): a patch for the Lean kernel. It records the comparisons made by `Lean.Kernel.isDefEq`.
- [`defeq_report.py`](defeq_report.py): reads the record and prints where the steps go.

They are the general version of the patch and scripts we used for `derivedCompletionCone` (DCC). They contain no names from DCC. All costs are kernel steps, the unit of `maxHeartbeats`.

## How to use it

**1. Without a patched Lean.** First check that the final comparison (type of the value against the stated type) is the slow part. [`ConversionCost.lean`](../Historical/DerivedCompletionCone/standalone/ConversionCost.lean) does this with the normal Lean:

```lean
import ConversionCost
#conversion_cost myDeclaration
```

It prints the cost of that comparison and the abstracted proofs (`_proof_i`) that occur on one side only. Add a slow declaration with `set_option debug.skipKernelTC true in`, so that only this command runs the check.

**2. Build the patched Lean** and run the same file with it:

```
cd lean4 && git checkout v4.33.1 && git apply defeq-trace.patch     # then build Lean as usual
DEFEQ_TRACE=out/run lean -DmaxHeartbeats=0 MyFile.lean
python3 defeq_report.py out/run.1
```

Each call of `Kernel.isDefEq` that costs at least `DEFEQ_MIN` steps gives files `out/run.1.*`, `out/run.2.*` and so on.

**3. Take the name from table 2 of the report** (see below) and ask where its comparisons come from:

```
DEFEQ_TRACE=out/run DEFEQ_NAME=CategoryTheory.Preadditive.homGroup lean -DmaxHeartbeats=0 MyFile.lean
python3 defeq_report.py out/run.1 --name CategoryTheory.Preadditive.homGroup
```

**4. Test the explanation.** Let the kernel accept the suspected proofs without comparing their statements, and see whether the cost disappears:

```
DEFEQ_TRACE=out/test DEFEQ_SKIP=nameOfProof lean -DmaxHeartbeats=0 MyFile.lean
```

| Variable | Meaning |
| --- | --- |
| `DEFEQ_TRACE` | Start of the file names. Without it nothing is recorded |
| `DEFEQ_MIN` | Record single comparisons from this cost on (default 1000). The tables by name always count everything |
| `DEFEQ_NAME` | Also record every comparison of two terms with this head constant, and all comparisons above it |
| `DEFEQ_STOP` | Stop after this many steps. The files then describe the part that was done. Useful when the full check takes too long |
| `DEFEQ_SKIP` | Parts of names, separated by commas. Accept two proofs without comparing their statements if the name of the first contains one of them. With `$` at the end, the name has to end with that part (`_proof_1$` does not match `_proof_10`). **Changes the check** |
| `DEFEQ_SUBST` | `A:B` unfolds the constant `A` to the value of `B`. This tests another definition of the same type, for example of a Mathlib instance, without rebuilding anything. **Changes the check** |

## What to look for

| Finding | Where it shows |
| --- | --- |
| **A proof was abstracted on one side only** (`abstractNestedProofs`) | Table 3: `myDecl._proof_1 =?= some other proof`. The pair itself can be cheap. It matters because the terms that contain it are no longer literally the same, so the kernel has to go through them |
| **An `abbrev` was unfolded** | Table 1: `unfolds … (abbrev)`. For a normal `def` with equal heads the kernel first compares the arguments and often stops there. For an `abbrev` it unfolds both sides first |
| **A structure field was reached** | Table 1: `S.field.0`, or `arg 11 of S.mk` when two structures are compared field by field |
| **The statements of two proofs were compared** | Table 1: `[statement of the proof]` |
| **One construction takes most of the cost** | Table 2, next section |

## Finding the important points on the way

Most steps of the most expensive path change nothing: one comparison leads to one other, and the cost stays the same. The important points are those where **the cost splits**. This prints only them:

```
python3 defeq_report.py out/run.1 --splits --min 0.1
```

It follows the most expensive part without printing while this part has at least 90% of the cost (`--keep`). Parts below `--min` of the total are left out. For DCC it starts with

```
 99.6%  CategoryTheory.Functor.mk  [comparisons skipped above: 11; last unfolded: CategoryTheory.Functor.obj (abbrev)]
         67% of it: arg 7 of CategoryTheory.Functor.mk, fun
         30% of it: arg 5 of CategoryTheory.Functor.mk, fun
```

and then shows `Eq`, `CategoryStruct.comp` and `Quot.lift`. Arguments 5 and 7 of `Functor.mk` are `map` and `map_comp`. To see what was unfolded just above such a point, look at table 1.

## Finding the construction: how we found `homGroup`

Following the most expensive comparison downwards (table 1) shows how the kernel gets into the problem. It does not show what the time is spent on: after some levels the cost is split over many comparisons, and each is cheap. In DCC the most expensive single one costs 22 steps by itself.

So table 2 adds up the cost by name. For each comparison we take the head constant of the two terms and count everything below it. A comparison inside another one with the same name is not counted again. Then:

1. Many names have a high share, because they lie above the problem.
2. Names with the same share and the same `outermost` count usually lie on one path. Take the deepest of them before the share drops. In DCC this is `Preadditive.homGroup`.
3. Run again with `DEFEQ_NAME` and look at the proofs that the comparisons come from (`--name`).
4. Test it with `DEFEQ_SKIP`.

Step 2 is a rule for reading the table, not a proof. Steps 3 and 4 give the reason.

## Example: DCC

The file is [`DccStandaloneNoSorry.lean`](../Historical/DerivedCompletionCone/standalone/DccStandaloneNoSorry.lean) or [`DccStandalone.lean`](../Historical/DerivedCompletionCone/standalone/DccStandalone.lean), with `import ConversionCost` added and `#conversion_cost realInlineCone` at the end. The numbers below are for the second one; a run takes about 20 minutes and up to 40 GB of memory.

Table 2, shortened:

```
Total: 718,647,893 steps, 43,909,377 comparisons

   share   own      count  outermost  depth  name
  100.0%  0.0%          1          1      3  CategoryTheory.MonoidalCategory.tensorLeft
  100.0%  0.9%    682,453          2      8  CategoryTheory.Functor.obj
   99.9%  0.2%    140,672        896     46  OfNat.ofNat
   99.9%  0.0%      3,584        896     48  CategoryTheory.Limits.HasZeroMorphisms.zero
   99.9%  0.0%      4,480        896     52  CategoryTheory.Preadditive.homGroup
   98.6%  0.3%    101,126      4,080     62  CategoryTheory.CategoryStruct.comp
   97.2% 11.4%  1,921,941     62,328     78  DFunLike.coe
```

With `--name CategoryTheory.Preadditive.homGroup`:

```
896 comparisons (nested ones not counted), 717,735,852 of 718,647,893 steps (99.9%)

  count          cost   share  proof
    224   179,434,284   25.0%  CategoryTheory.Functor.mapBifunctorHomologicalComplexObj._proof_4
    224   179,433,856   25.0%  CategoryTheory.Functor.mapBifunctorHomologicalComplexObj._proof_3
    224   179,433,856   25.0%  CategoryTheory.Functor.mapBifunctorHomologicalComplexObj._proof_2
    224   179,433,856   25.0%  CategoryTheory.Functor.mapBifunctorHomologicalComplexObj._proof_1
```

With `DEFEQ_SKIP` set to these four names, 272,948 steps are left.

[`standalone/diagnostics/`](../Historical/DerivedCompletionCone/standalone/diagnostics/README.md) has all DCC measurements made with this tool, with a script that repeats them.

**A quick example without Mathlib:** the reproductions [Layers](../Historical/DerivedCompletionCone/repro/polished/SlowReproductionLayers.lean) and [Grid](../Historical/DerivedCompletionCone/repro/polished/SlowReproductionGrid.lean) take seconds. The same steps lead to `ZeroDiagram.RawPA.homGroup`, with 98.9% and 96.7% of the cost.

## Limits

- Only `Kernel.isDefEq` is recorded, not the kernel check of a declaration that is added normally. This is why the file calls `#conversion_cost`.
- A run writes one line for each recorded comparison. With `DEFEQ_NAME` set to a very frequent name the file gets large.
- Tested with Lean 4.33.1. The patch also applies to 4.35.0, and the changed files pass the C++ syntax check there, but we did not build that version.
- The heartbeats printed by `#conversion_cost` are a little higher with the trace on. The steps in the report are not affected.
- The older patches in [`../Historical/Anatomy/kernel/`](../Historical/Anatomy/kernel/) record more (reductions, caches, times) and were used for the first reports.
