# How to prevent the DCC kernel blow-up

This report explains what makes the DCC check blow up, what fixes it, and how much of it applies to our reproduction. The fixes were run on DCC, on a second real case and on the reproduction. The main text has the causes and the fixes we recommend. Two further experiments are in the appendices: the order in which the kernel compares projections ([A](#appendix-a-comparing-the-arguments-of-projections-first)), and the explicit `zero` in `Preadditive.fullSubcategory` ([B](#appendix-b-the-explicit-zero-in-preadditivefullsubcategory)).

DCC is `HistoricalR2.realInlineCone` (Lean 4.33.1). **Two units are used, and they cannot be compared with each other:**

- **HB**: the allocation count from `IO.getNumHeartbeats`, for checking the whole declaration in a fresh kernel. DCC needs 3,083,299,367.
- **Steps**: kernel steps, which is what `maxHeartbeats` limits, for the final comparison of the inferred type with the declared type. DCC needs 718,647,938. Section 3 and Appendix B use steps.

**All DCC measurements were repeated on the standalone file without `sorry`, with the same conclusions:** [standalone results](standalone/diagnostics/README.md). The scripts for each section are listed under [Files](#files).

## Summary

**The blow-up needs three things at once.** Removing any one of them is enough.

| | What goes wrong | Where | Section |
| --- | --- | --- | --- |
| A | The declared type and the value contain different forms of the same proof | Lean elaborator (`abstractNestedProofs`) | 1 |
| B | No ordinary definition stops the comparison, so the kernel opens the monoidal structure and the groups | Mathlib (`tensorLeft`, `fullSubcategory`) | 2, 4 |
| C | For two proofs, the kernel compares the statements they prove, in full | Lean kernel | 3 |

**What turns this into a disaster is one small group of proofs.** The double complex behind a tensor product `K ⊗ L` carries four proofs that something is zero: two say `d ≫ d = 0`, two say that a differential is `0` between non-adjacent degrees. In DCC they are compared 896 times in total, and each time the kernel compares two complete groups of morphisms of sheaves. This is 99.9% of the final comparison. Without these four comparisons it takes 143,543 steps instead of 718,647,938. Section 3 has the details.

**What we recommend**

1. **Mathlib, small change:** make `tensorLeft` and `tensorRight` `@[reducible] def` instead of `abbrev`. The kernel then compares arguments first, and tactics still unfold them.
2. **Mathlib, small change:** give the group in `Preadditive.fullSubcategory` its own `def`.
3. **In a project, without changing Lean or Mathlib:** give the functor in the statement a name of its own. This is how our DCC file was repaired originally, and it repairs the cause in section 1.
4. **Lean kernel, best general fix:** when two applications of the same function are compared, skip the arguments that are proofs. DCC drops from 3.08 billion HB (22 minutes) to 166,475 (well under a second). Over 699 other modules the kernel does 25% less work, and nothing fails.

The changes to Lean and Mathlib (1, 2 and 4) are not in Lean 4.37.0-rc2 or current Mathlib as far as we found.

## What each fix does

HB for the whole declaration. The last two columns are the reproduction files in `repro/polished/`.

| Fix | DCC | Grid (900 targets) | Layers (128 targets) |
| --- | ---: | ---: | ---: |
| **None** | 3,083,299,367 | 70,130,385 | 79,962,266 |
| **Section 1:** abstract proofs in type and value | 13,817,154 | 376 | 298 |
| Section 1: abstract in neither | 13,877,506 | 391 | 311 |
| **Section 1:** name the functor in the statement | 13,813,808 | 906 | 1,137 |
| Section 1: abstract in the type only | [3,083,532,627](standalone/diagnostics/README.md) (standalone file) | 70,130,262 | 79,962,105 |
| **Section 2:** `@[reducible] def` for `tensorLeft` (reproduction: `def` for the helper) | 13,824,409 | 326,878 | 90,951 |
| [Own `def` for `uncurry.obj F`](standalone/diagnostics/README.md#uncurryobj-unfolded-before-its-argument-is-compared) in `leftDerived₂` (added later; standalone file) | 27,564,719 | – | – |
| **Section 3:** kernel skips proof arguments | 166,475 | 3,855,686 | 1,096,186 |
| **Section 4:** own `def` for the group | 3,433,706 | 2,995,864 | 999,665 |
| Lean issue #16973 (nested projections) | 4,533,682 | 2,582,638 | 880,819 |
| Skipping proof arguments and #16973 together | 162,977 | 1,560,965 | 260,135 |

About 13.8 million HB remain in DCC after the fixes of sections 1 (both sides, neither, or a name) and 2. This is a different part of the check (about 1.6 s); we did not trace it. The fixes of sections 3 and 4 remove most of it too.

**A second real case.** We took the comparison behind SlowDerivedTensor, stated over a general site. It gives the same picture: 113,415 HB when proof arguments are skipped, 3,173,788 with an own `def` for the group and 4,265,343 with #16973. Without a fix it did not finish in 25 minutes in the project; on the [standalone file](standalone/diagnostics/README.md) it needs 3,067,749,704.

## Causes and fixes

### 1. Why does `abstractNestedProofs` change only one side?

**This is what starts the problem.**

#### What happened in DCC

The declaration was

```lean
def realInlineCone (K : …) : Cone (quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (quotPowCone J I)).extend (ρ_ K).inv
```

1. `tensorLeft K` occurs in the declared type and in the value. It contains the monoidal structure of the derived category, and that contains proofs, for example of `HasSheafify J (ModuleCat R)`.
2. After elaboration both occurrences are the same. Then Lean moves the proofs in the value into auxiliary theorems `realInlineCone._proof_1`, `_proof_2` and so on. The declared type keeps the original proofs.
3. The kernel infers the type of the value and compares it with the declared type. The two functors are now the same up to proofs, but no longer the same term. So the kernel cannot stop at once and has to compare them piece by piece.

The source looks completely harmless: the same expression is written twice, and Lean makes the two copies differ.

#### Why only the value

Lean abstracts proofs only in the value of a definition (`PreDefinition.abstractNestedProofs`). The code has done this since 2020 and we found no stated reason for leaving the type out.

Doing both sides was tried twice, and dropped because other things broke, not because it was unsound:

- [lean4#7180](https://github.com/leanprover/lean4/pull/7180) (February 2025): the Mathlib build failed.
- [lean4#7345](https://github.com/leanprover/lean4/pull/7345) (March 2025): the benchmarks improved, but the build broke. `simp` picked different lemmas, and `rw` failed with "motive is not type correct". It was closed in favour of the less invasive [#5998](https://github.com/leanprover/lean4/pull/5998).

What matters is that both sides agree. Abstracting neither works as well as abstracting both, and abstracting only the type is as bad as abstracting only the value. So another option is to **leave a proof alone in the value when the same proof occurs in the type**. That would not change any statement, which is what broke before. We tested its effect on the kernel only (the row "abstract in neither"); the elaborator change is not written.

In DCC the proofs that differ and matter are two: `realInlineCone._proof_1`, a proof of `HasSheafify J (ModuleCat R)`, and `realInlineCone._proof_3`, a proof of `IsGrothendieckAbelian (ModuleCat R)`. Aligning only one of them saves almost nothing.

#### The fix in our project: name the functor

```lean
def derivedCompletionDiagram (K : …) : ℕᵒᵖ ⥤ DerivedCategory … :=
  quotPowFunctor J I ⋙ tensorLeft K

def derivedCompletionCone (K : …) : Cone (derivedCompletionDiagram J I K) :=
  ((tensorLeft K).mapCone (quotPowCone J I)).extend (ρ_ K).inv
```

**Why it works.** The name moves the functor out of a type and into a value:

1. The body of `derivedCompletionDiagram` is a value, so Lean abstracts its proofs, into `derivedCompletionDiagram._proof_1` and so on.
2. The declared type of the cone now contains only the name and `J`, `I`, `K`. No proof is left there that could stay unabstracted.
3. When Lean abstracts the proofs in the value of the cone, it finds that these theorems already exist and uses them again. The value contains `derivedCompletionDiagram._proof_1`, not a new `derivedCompletionCone._proof_1`.
4. The kernel unfolds the name once and gets the same term on both sides.

So `abstractNestedProofs` still works on values only, but now both copies come from a value.

| Final comparison of DCC | Steps |
| --- | ---: |
| functor written out in the type | 718,647,938 |
| functor named, with `def`, `@[reducible] def` or `abbrev` | **118** |
| control: functor named with `def`, but the proofs in its body left unabstracted | 718,647,942 |
| control: a second declaration states the cone with the functor written out again, and its value is the named cone | 718,647,942 |

- **The name does not work as a barrier.** An `abbrev` is just as good, and the first control shows that a `def` does not help when the proofs differ. What helps is that both sides use the same auxiliary theorems. This is the difference from section 2, where the `def` stops the comparison although the proofs differ.
- **All later statements must use the name.** The second control shows that the full cost returns as soon as one statement writes the functor out again.
- With the name, a file with the two definitions compiles in about 12 s with an unchanged Lean.

#### Where does the comparison stop?

`tensorLeft` is still an `abbrev`, so one may ask whether the kernel still opens everything and is only faster at it. It does not. We recorded all 34 comparisons of the 118 steps:

1. The last one compares `quotPowFunctor J I ⋙ tensorLeft K` with `derivedCompletionDiagram J I K`. The kernel unfolds the name once.
2. Before it unfolds anything else, the kernel always checks whether the two terms are literally the same. Here they are, so it stops.
3. `tensorLeft`, the monoidal structure and the groups are never opened. The trace is the same for `abbrev` and `def`.

The other 33 comparisons are about the category itself. Two proofs still differ there, and both are settled at once by comparing two short statements.

**What if the kernel has to open `tensorLeft`, but no proof differs?** We forced this by writing `id K` for `K` on one side of the diagram's body. The two sides are then no longer literally the same, but all proofs agree.

| Comparison of the two diagrams | Steps | Comparisons | `homGroup` comparisons |
| --- | ---: | ---: | ---: |
| literally the same | 1 | 1 | 0 |
| `K` against `id K`, all proofs agree | 3,652 | 363 | 0 |
| DCC, two proofs differ | 718,647,938 | 43,909,377 | 896 |

In the second row the kernel does unfold `tensorLeft` and compares `obj`, `map` and the functor laws, so an `abbrev` does open more. But each time it reaches the derived tensor functor itself (`totalLeftDerived`), the two sides are literally the same and it stops there. In DCC the two proofs sit inside that functor. The two sides are then not literally the same, and the kernel goes on into the complexes and the groups.

So a mismatch does harm in two ways: it starts the comparison, and it removes the places where the comparison would stop.

### 2. Should `tensorLeft` be a `def`?

**Yes.**

#### What happened in DCC

After section 1 the kernel has `tensorLeft K` on both sides, over two monoidal structures that differ only in proofs. `tensorLeft K` is an `abbrev` for `(curriedTensor C).obj K`.

1. For an `abbrev` the kernel unfolds first and does not look at the arguments. So the name `tensorLeft` is gone at once.
2. `(curriedTensor C).obj K` evaluates to a functor written out field by field: `obj`, `map`, `map_id`, `map_comp`.
3. Each field mentions the tensor product, so the kernel opens the monoidal structure: from the derived category to the homotopy category, then to complexes, and to the double complex behind `K ⊗ L`.
4. There it meets the proofs of section 3 and the groups of section 4.

The kernel never asks the simple question whether the two monoidal structures are equal.

#### How the fix prevents it

With a `def`, the kernel sees the same function on both sides and compares its arguments first. The two monoidal structures are again the same function, applied to arguments that differ only in proofs. For each of these the kernel compares two short statements, such as `HasSheafify J (ModuleCat R)`, which agree. The comparison ends after 535 steps, and no functor, complex or group is opened.

`@[reducible] def` is enough. In Lean, `abbrev` does two things: it makes tactics unfold the name, and it tells the kernel to unfold it early. `@[reducible] def` keeps the first and drops the second. This is also the fix that was used for SlowDerivedTensor.

One could also define `tensorLeft` first and build `curriedTensor` from it. That also covers the case when someone writes `(curriedTensor C).obj X` directly.

**Both changes were tested in Mathlib itself** (Lean 4.33.1). All of Mathlib compiles without further changes, and the unchanged DCC file takes 557 and 607 steps: [results and patches](standalone/diagnostics/README.md#the-fixes-as-changes-in-mathlib).

**The general rule:** an `abbrev` whose body is a field of a large structure should be a `@[reducible] def`. `tensorRight` has the same shape.

### 3. Why does the kernel compare proofs, and which ones matter?

**It does not need to.** The kernel compares two applications of the same constructor argument by argument, and proofs such as `map_comp` are among the arguments. It never compares the two proofs themselves. It compares the statements they prove (`is_def_eq_proof_irrel`), in full.

#### What happened in DCC

Once `tensorLeft` is open, the kernel compares two functors field by field. Take `map_comp`. Its statement `map (f ≫ g) = map f ≫ map g` contains three tensor products of morphisms, each between total complexes. To compare the two statements, the kernel opens these complexes, and each of them has proofs among its own fields, such as `d ≫ d = 0`. Their statements contain morphisms of sheaves and a zero, so the kernel opens the group structure as well, which again has proofs among its fields: the group laws.

So one proof leads to a statement with several objects, each object has more proofs, and the numbers multiply. None of this can change the answer, because two proofs of the same statement are always equal.

To see what this costs, we let a modified kernel accept chosen proofs without comparing their statements. The numbers are steps for the final comparison of DCC. The proofs fall into two groups.

#### 3a. All other proofs: skipping them is an improvement

| Proofs skipped | Steps | Speed-up | Comparisons of sheaf `homGroup`s |
| --- | ---: | ---: | ---: |
| none | 718,647,938 | 1 | 896 |
| compatibility with homotopy (`Quotient.lift._proof_1`) | 461,996,014 | 1.6 | 576 |
| existence of the total complex (`instHasTensorOfHasTensorX`) | 301,661,150 | 2.4 | 376 |
| `map_comp` of the uncurried functor | 237,421,700 | 3.0 | 296 |
| all functor laws (`uncurry`, `map₂HomologicalComplex`, `Quotient.lift₂`) | 73,812,376 | 9.7 | 92 |
| **all proofs outside the double complex**: the rows above and two smaller families | 19,266,396 | 37 | 24 |
| proofs inside the group operations | 124,400,130 | 5.8 | 896 |
| group laws | 96,053,370 | 7.5 | 896 |
| **all proofs inside a group**: the two rows above | 21,188,968 | 34 | 896 |
| **both bold groups together** | 584,434 | 1,230 | 24 |

These proofs make the problem larger, in two independent ways:

- The proofs outside the double complex decide **how often** two double complexes are compared.
- The proofs inside a group decide **how much** one comparison of groups costs.

Rows of the same kind overlap, so their factors cannot be multiplied. The two bold groups are independent, and their factors nearly multiply (37 × 34 ≈ 1,260).

**How the factor 3.0 for `map_comp` fits with its cost.** `map_comp` costs 2.2 times as much as `map`. Skipping it leaves `map` and a small rest, so the whole check becomes about 1 + 2.2 = 3.2 times faster, or 3.0 with the rest included:

| Part of the final comparison | Steps |
| --- | ---: |
| `map` | 218,155,978 |
| `map_comp` | 481,226,499 |
| everything else | 19,265,461 |
| total | 718,647,938 |
| total without `map_comp`, computed | 237,421,439 |
| total without `map_comp`, measured | 237,421,700 |

#### 3b. The four proofs of the double complex: these cause the disaster

`K ⊗ L` is the total complex of a double complex, `Functor.mapBifunctorHomologicalComplexObj`. Four of its proofs state that something is `0`:

| Proof | Statement | Comparisons |
| --- | --- | ---: |
| `_proof_1`, `_proof_2` | the first (second) differential is `0` between non-adjacent degrees | 224 each |
| `_proof_3`, `_proof_4` | `d ≫ d = 0` for the first (second) differential | 224 each |

| Proofs skipped | Steps | Speed-up | Comparisons of sheaf `homGroup`s |
| --- | ---: | ---: | ---: |
| `_proof_1`, `_proof_2` | 359,515,601 | 2.0 | 448 |
| `_proof_3`, `_proof_4` (`d ≫ d = 0`) | 359,405,790 | 2.0 | 448 |
| **all four** | 272,948 | 2,633 | 0 |
| all four and `_proof_5` (the differentials commute) | 143,543 | 5,006 | 0 |

An earlier version of this table gave 143,543 steps for the four proofs. In that run the fifth proof was skipped too.

**Why they are so harmful.**

1. The statement ends in `= 0`. This `0` is a morphism of sheaves, and it gets its meaning from an instance: `HasZeroMorphisms.zero → AddMonoid.toZero → Preadditive.homGroup`.
2. To compare the two zeros, the kernel compares the two complete groups, with every operation and every law. One such comparison costs about 800,000 steps. For `_proof_1`, everything else in the statement costs less than 1,000.
3. Every comparison of one of these proofs does this once: 4 × 224 = 896. There is no other source of sheaf `homGroup` comparisons.
4. The cache does not help. Up to variable names there are only 10 different comparisons, but each time the variables are new.

The fifth proof of the double complex, that the two differentials commute, shows the same from the other side. It is about the same differentials but contains no `0`, and skipping it saves only 0.02%.

These four proofs stay the main cost even when all proofs of 3a are skipped: they then take 96% of the remaining 584,434 steps. So skipping 3a makes the check faster, but the main cost goes away only with 3b. Mathematically, `d ≫ d = 0` is part of the definition of a complex. The kernel pays for it by checking, field by field, that two forms of the same abelian group agree.

#### 3c. The general fix

Skipping the statements of proof arguments covers 3a and 3b at once. **It is not needed for soundness, by the following argument.** Both applications are already type-checked, and their other arguments are being compared anyway. If those are equal, the expected types of the proof argument are equal too, so the two proofs are equal by proof irrelevance. The argument is ours and has not been reviewed by the Lean developers.

**How it prevents the problem in DCC.** The kernel still opens `tensorLeft` and the monoidal structure, but at each level it compares only the data: objects, maps and differentials. These agree quickly. The statements of `map_comp`, of `d ≫ d = 0` and of the group laws are never opened, so nothing multiplies.

We patched the kernel this way (about 10 lines). It is the most effective general fix we have. A related change, [lean4#15103](https://github.com/leanprover/lean4/pull/15103), avoids reducing the proofs but still compares their statements.

### 4. Can the group in `fullSubcategory` be changed?

**Yes.**

#### What happened in DCC

Sheaves are a full subcategory of presheaves, so the group of morphisms between two sheaves comes from `Preadditive.fullSubcategory`. There the group is written directly inside the instance, as a structure with all its fields.

1. In `d ≫ d = 0` the kernel has to compare two zeros. Each is the `zero` field of such a group.
2. To compare the same field of two structures, the kernel first compares the two structures.
3. The group has no name, so both sides unfold to the full list of fields: zero, addition, negation, subtraction, multiples, and every law. The kernel compares all of them.
4. The statement of each law mentions the operations again. One comparison of two groups costs about 800,000 steps, and DCC does 896 of them.

Only `zero` was needed, and the two zeros are obviously equal.

#### How the fix prevents it

**Give the group its own `def`:**

```lean
@[implicit_reducible]
def fullSubcategoryHomGroup (Z : ObjectProperty C) (P Q : Z.FullSubcategory) : AddCommGroup (P ⟶ Q) :=
  { zero := Z.homMk 0
    __ := InducedCategory.homEquiv.addCommGroup }

instance fullSubcategory (Z : ObjectProperty C) : Preadditive Z.FullSubcategory where
  homGroup P Q := fullSubcategoryHomGroup Z P Q
  ...
```

In step 3 the kernel now sees the same function `fullSubcategoryHomGroup` on both sides. It compares `Z`, `P` and `Q`, which agree, and stops. No field and no law is opened. The proofs of section 3 are still compared, but each `= 0` is now cheap. The new instance equals the old one by `rfl`.

Smaller improvements are possible inside the group, without a new name. They are in Appendix B.

The kernel side of this point is [lean4#16973](https://github.com/leanprover/lean4/issues/16973): for `(group).zero` it compares the whole groups. The fix proposed there also works on DCC.

## Are the kernel changes safe for the rest of Mathlib?

We replayed the same 700 modules, chosen at random from 3,048 Mathlib and Weil modules in the DCC build, with each patched kernel. The module that DCC's definitions come from happened to be in the sample. It is left out of the first column, because it would flatter the changes.

| Kernel change | Total kernel HB | More than 20% slower | Over 300 s | Slowest case |
| --- | ---: | ---: | ---: | --- |
| **Skip proof arguments (section 3)** | **−25.5%** | **0** | **0** | 1.05 times |
| **#16973** | **−5.2%** | 2 | 0 | 1.24 times |
| Both of the above | −26.6% | 0 | 0 | 1.04 times |

"More than 20% slower" counts modules above 200,000 HB, about 420 of them. No module was rejected by either change.

## What was covered, and what was open

| Section | Known before the first version | Added since | Still open |
| --- | --- | --- | --- |
| 1 | The one-sided abstraction, the two proofs that differ, aligning them fixes DCC, naming the functor fixes DCC | Why the name works, with two controls; why both sides were not done; "neither" works as well; "type only" is as bad; what the two proofs state | An elaborator change that leaves shared proofs alone |
| 2 | A regular `tensorLeft` fixes DCC | `@[reducible] def` is enough; [Mathlib compiles with the change](standalone/diagnostics/README.md#the-fixes-as-changes-in-mathlib) | – |
| 3 | The cost of `map` and `map_comp` | All 896 group comparisons come from four proofs of the double complex; proof arguments can be skipped, tested on DCC and 700 modules | Review by the Lean developers; the full Mathlib build |
| 4 | Where the group and `Function.Injective.addGroup` come from | A named `def` works | Building Mathlib with the change |
| Appendix A | The traces from `whiskerRight` down | The kernel fix works on DCC but harms other modules | A fix in Mathlib at this place |
| Appendix B | – | Why `zero` is written separately, and what it costs | Building Mathlib with a different group |

## How much applies to our reproduction

There are two reproduction files, Grid and Layers, and a second version of each, `…ZeroInProof`. In the original version the zero map also occurs in the data of the diagram. In the second version it occurs only in the statement `first ≫ second = 0`, as in the double complex of DCC.

| Section | Can the reproduction show it? | Measured |
| --- | --- | --- |
| 1. One-sided abstraction | **Yes.** One proof, `StableZero (zerosOf paEval)`, is abstracted in the value only | aligned: under 400 HB instead of 70 to 80 million; with a name in the statement: 906 and 1,137 |
| 2. `@[reducible] def` instead of `abbrev` | **Yes**, one word (`middleObjects`, `diagrams`) | first table, row "Section 2" |
| 3a. Other proofs are an improvement | **Partly.** Group laws and proofs inside the operations: yes. There are no functors, so `map_comp`, existence and homotopy have no counterpart | table below |
| 3b. `d ≫ d = 0` causes the disaster | **Yes, in the `ZeroInProof` files.** In the original files this proof saves only 1 to 2% | table below |
| 3c. Kernel skips proof arguments | **Yes** | first table, row "Section 3" |
| 4. Own `def` for the group | **Yes.** `Function.Injective.addGroup` has no counterpart | first table, row "Section 4" |
| Lean issue #16973 | **Yes** | first table |
| Effect on 700 modules | **No.** This needs a real library | |
| Appendix A | **Partly.** The same kernel rule, seen on `homGroup X`. There is no monoidal structure and no `whiskerRight` | table in Appendix A |
| Appendix B | **No.** Replacing `zero` in the group of the reproduction changes the cost by less than 1% | |

Steps for the final comparison, when some proofs are not compared:

| Proofs skipped | Grid | Layers | Grid, `ZeroInProof` | Layers, `ZeroInProof` |
| --- | ---: | ---: | ---: | ---: |
| none | 33,882,644 | 46,032,015 | 33,897,044 | 46,034,063 |
| `first ≫ second = 0` and the other proofs of the diagram | 33,227,444 | 45,601,295 | **378,565** | **57,954** |
| group laws | 4,195,244 | 4,225,039 | 4,209,644 | 4,227,087 |
| all proofs inside a group | 1,701,344 | 932,751 | 1,715,744 | 934,799 |

So the `ZeroInProof` files show the same picture as DCC: skipping proofs inside the group makes the check 8 to 49 times faster, and skipping the one proof `= 0` makes it 90 to 794 times faster.

(Corrected: an earlier version said that section 3b has no counterpart in the reproduction. The original files do contain a proof `first ≫ second = 0`, but it is not what makes them slow.)

## Limits

- The Mathlib changes of section 4 and Appendix B were tested by swapping the definition in the kernel or in a local copy, not by rebuilding Mathlib. Proofs that rely on the current form may need repair.
- "Abstract in both" and "neither" were made by rewriting the finished declaration, not by changing the elaborator.
- Section 3 and Appendix B come from a diagnostic kernel. The rows that skip chosen proofs show where the cost is; they are not proposals for Lean.
- The 700 modules are a sample.

## Files

**Scripts for each section.** "Original" is what this report was measured with. "Standalone" is the same experiment on the file without `sorry`; [`run.sh`](standalone/diagnostics/run.sh) runs it, and the [results](standalone/diagnostics/README.md) name the run behind every number.

| Section | Original | Standalone |
| --- | --- | --- |
| Kernel changes (3, 4, Appendix A) | [kernel-switches.patch](prevention/kernel-switches.patch), [Dcc.lean](prevention/Dcc.lean) | [Dcc.lean](standalone/diagnostics/Dcc.lean) |
| 1, abstract proofs | [Dcc.lean](prevention/Dcc.lean) | [Dcc.lean](standalone/diagnostics/Dcc.lean) |
| 1, name the functor | [wrapper/](prevention/wrapper/) | [DccNamedDef.lean](standalone/diagnostics/DccNamedDef.lean), [DccNamedReducibleDef.lean](standalone/diagnostics/DccNamedReducibleDef.lean), [DccNamedAbbrev.lean](standalone/diagnostics/DccNamedAbbrev.lean), [WhereItStops.lean](standalone/diagnostics/WhereItStops.lean) |
| 2, `tensorLeft` | [DccRd.lean](prevention/DccRd.lean) | [DccReducible.lean](standalone/diagnostics/DccReducible.lean), [StepsReducible.lean](standalone/diagnostics/StepsReducible.lean) |
| 3, which proofs matter | [Fam.lean and observer.patch](proof-families/repro/) | [Steps.lean](standalone/diagnostics/Steps.lean), [defeq-trace.patch](../../DefeqTrace/README.md) |
| 4, the group | [DccF.lean](prevention/DccF.lean) | [DccGroup.lean](standalone/diagnostics/DccGroup.lean) |
| Second real case | [Sdt.lean](prevention/Sdt.lean) | [Sdt.lean](standalone/diagnostics/Sdt.lean) |
| Appendix B | [Zero.lean and observer.patch](explicit-zero/repro/) | [Zero.lean](standalone/diagnostics/Zero.lean), [Steps.lean](standalone/diagnostics/Steps.lean) |

What to present, with a one-file version of DCC, diagnostic scripts and the kernel patches as separate files: [PRESENTATION.md](PRESENTATION.md).

Section 1, the name for the functor: [`prevention/wrapper/`](prevention/wrapper/).

[`prevention/`](prevention/) has the kernel patch with one switch per change, the DCC, SlowDerivedTensor and reproduction sources, all results, and the per-module numbers.

Section 3: [`proof-families/`](proof-families/). Appendix B: [`homgroup-data-fields/`](homgroup-data-fields/) and [`explicit-zero/`](explicit-zero/).

## Appendix A. Comparing the arguments of projections first

**This appendix only shows that the order of comparison causes trouble in DCC. We do not propose the change.**

`whiskerRight` is a structure field applied to arguments. For that form the kernel evaluates the structure at once and continues in the original construction. It does not first check whether the two structures and the arguments agree. This is how the comparison gets into the monoidal structure.

We patched the kernel to compare the structure and the arguments first. The effect on DCC is like that of a blocking `def`: the comparison stops before the structure is opened.

| HB | DCC | Second real case | Grid (900 targets) | Layers (128 targets) |
| --- | ---: | ---: | ---: | ---: |
| none | 3,083,299,367 | 3,067,749,704 (standalone file) | 70,130,385 | 79,962,266 |
| `@[reducible] def` for `tensorLeft` (section 2) | 13,824,409 | – | 326,878 | 90,951 |
| arguments of projections first | 84,353 | 189,684 | 1,270,844 | 232,031 |

As a general rule it cannot be used. On the 700 modules:

| Kernel change | Total kernel HB | More than 20% slower | Over 300 s | Slowest case |
| --- | ---: | ---: | ---: | --- |
| Arguments first for projections | worse | 34 | 5 | 61 times |
| Arguments first for projections, patch from #16088 | worse | 27 | 0 | 1,422 times |
| Arguments first for every `abbrev` | worse | 40 | 5 | 367 times |

Comparing arguments first is a bet that they are equal. When they are not, all that work is wasted, and it can be repeated at every level.

An earlier attempt, [lean4#9124](https://github.com/leanprover/lean4/pull/9124), was dropped because it broke some Mathlib modules. [#16088](https://github.com/leanprover/lean4/issues/16088) and [#16613](https://github.com/leanprover/lean4/issues/16613) are open. In Mathlib, a `def` above the projection has the same effect without changing the rule for all other projections. Section 2 does this for DCC. We did not find or test a separate fix at `whiskerRight` itself.

## Appendix B. The explicit `zero` in `Preadditive.fullSubcategory`

Section 4 stops the comparison before the group is opened. This appendix shows that there is also room for improvement inside the group.

```lean
homGroup P Q := {
    -- Note: Add zero field explicitly for a better transparency of definitional properties
    zero := Z.homMk 0
    __ := InducedCategory.homEquiv.addCommGroup }
```

**Why `zero` is written separately.** Since Mathlib PR [#36480](https://github.com/leanprover-community/mathlib4/pull/36480), a full subcategory gets its zero morphisms in two ways, through this group or directly from `C`. The explicit `zero` makes the two agree at the low transparency Lean uses for instances. This helps elaboration, and the kernel pays for it.

**What it costs.** We compared four definitions of the same group. All are equal by `rfl`.

| Definition | One `homGroup` (steps) | Final comparison of DCC (steps) | Speed-up | Keeps the property of the PR |
| --- | ---: | ---: | ---: | --- |
| Mathlib: inherited, `zero := Z.homMk 0` | 801,905 | 718,647,938 | 1 | yes |
| every operation written with `homMk`, nothing inherited | 605,918 | 543,060,591 | 1.3 | yes |
| inherited, `zero` replaced by the same inherited zero | 512,031 | 458,920,834 | 1.6 | no |
| inherited, nothing replaced | 317,881 | 284,996,452 | 2.5 | no |

The extra cost has two parts:

- **The structure, 194,150 steps.** Replacing any field, even by the same value, makes the kernel compare the group laws a second time.
- **The implementation `Z.homMk 0`, 289,874 steps.** The instance behind the numeral `0` contains the group of morphisms of functors, which is then compared as well.

None of these changes reduces the 896 comparisons of section 3b. They only make each one cheaper. An own `def` for the group (section 4) is far more effective and can keep the explicit `zero`.
