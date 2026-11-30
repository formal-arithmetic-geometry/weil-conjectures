# Slow Derived Tensor on sorry-free master (round 15)

Evidence labels: **[M]** direct measurement on current master; **[S]** source/declaration
audit or `#print axioms`; **[C]** fixed-toolchain counterfactual; **[H]** archived historical
measurement; **[I]** inference from the listed evidence; **[U]** unresolved.

## Result and environment

**[M]** The slow conversion does **not** occur on master `ac2b2d63e4a`. The consumer's
compiled proof value passes `Kernel.check` in 2 ms, and the same explicit comparison as the
historical root, `Kernel.isDefEq` of its kernel-inferred type against its stored type, returns
`true` in 2 ms. The operands remain structurally unequal. A fresh copy of the complete
consumer source compiles in 2.34 s; a source-level `ensureHasType` hook on the unchanged
consumer proof reports 3 ms. These are distinct operations, not additive timings.
[`kernel.out`](sdtsf/kernel.out), [`source.out`](sdtsf/source.out),
[`source-hook.out`](sdtsf/source-hook.out).

**[S]** This is the fetched `origin/master` at `ac2b2d63e4a`, Lean `v4.35.0`, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`; the requested `v4.35.0-rc3` was an
earlier master toolchain. The historical consumer was `bdab171985a`, Lean `v4.33.1`,
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. `lake build
WeilConjectures.SixFunctors.Etale.Derived.Tensor` succeeds on this master. [H] The archived
original root took about 62-75 s and roughly 6.24-6.27 million recursive calls in the
focused earlier replays. The round-14 focused explicit Kernel comparison took 144,373 ms
under its different instrumentation and load. There is no v4.35.0 recursive-call counter
in this run, so the current 2 ms result has no call count. [`../EXPERIMENTS-SDT-OCR.md`](EXPERIMENTS-SDT-OCR.md),
[`../EXPERIMENTS-SDT-STM.md`](EXPERIMENTS-SDT-STM.md). [H,M,U]

## Declaration mapping

**[S]** The table maps the historical path to master. All listed master declarations were
checked in [`axioms.lean`](sdtsf/axioms.lean) with `#print axioms`; the output is
[`axioms.out`](sdtsf/axioms.out). Every entry depends only on a subset of `propext`,
`Classical.choice`, `Quot.sound`; `toDerivedMonoidal` has no axioms. In particular none
depends on `sorryAx`.

| Historical role | Master counterpart and disposition | Source location |
| --- | --- | --- |
| Consumer `AlgebraicGeometry.Etale.isLeftDerivedFunctor₂_derivedTensor` | Same name and source statement/proof text; same module, with later additions around it | `SixFunctors/Etale/Derived/Tensor.lean:143` |
| `AlgebraicGeometry.Etale.derivedTensor` | Same name, `@[implicit_reducible] def`, and `curriedTensor _` body | `SixFunctors/Etale/Derived/Tensor.lean:92` |
| `MonoidalCategory.curriedTensor` | Same name, still supplied by Mathlib | `Mathlib/CategoryTheory/Monoidal/Category.lean:823` |
| D/D' alias `DerivedMonoidal` and bridge `toDerivedMonoidal` | Same names and definitions (`DerivedMonoidal L W := D`, wrapper `:= L`) | `FromJoel/CategoryTheory/Monoidal/Derived.lean:36` |
| D' monoidal provider `DerivedMonoidal.instMonoidalCategory` and generic field `HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂` | Same declarations and roles; provider body restated with new `tensorObjAux`, `whiskerLeftAux`, `whiskerRightAux` constants, while the generic field remains | `FromJoel/CategoryTheory/Monoidal/Derived.lean:144,294` |
| Generic D bridge formerly unnamed `MonoidalCategory (DerivedCategory C)` | Named `DerivedCategory.instMonoidalCategory`; same `inferInstanceAs` body | `FromJoel/Algebra/Homology/DerivedCategory/Monoidal.lean:37` |
| Specialized MC-D `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory` and `isLeftDerivedFunctor₂CurriedTensor` | Same names and `inferInstance` bodies | `CategoryTheory/Monoidal/Instances/DerivedCategory.lean:40,45` |
| MC-K shortcut `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures` | Same auto-generated name and instance body | `CategoryTheory/Monoidal/Instances/HomotopyCategory.lean:19` |
| MC-K canonical `HomotopyCategory.MonoidalCategory.instMonoidalCategory` | Same name; body restated from `ofBifunctor` to `ofBifunctorPentagon` | `FromJoel/Algebra/Homology/HomotopyCategory/Monoidal.lean:235` |
| `DerivedCategory.hasDerivedMonoidalCategory` | Same name and statement; historical `sorry` replaced by a K-flat proof | `CategoryTheory/DerivedCategory/HasMonoidalDerivedCategory.lean:86` |
| `Functor.IsLeftDerivedFunctor₂` and `HasLeftDerivedFunctor₂` | Same names, **restated** from `abbrev` to `@[reducible] def` | `FromJoel/CategoryTheory/Functor/Derived/LeftDerivedTwo.lean:63,69` |

**[S]** The consumer's declaration text and `derivedTensor` text are unchanged between
`bdab171985a` and master; additions in that file are other tensor operations. The generic
D bridge was given a stable name; its constructor text did not change. The specialized
MC-D adapter and K shortcut text did not change. The D' provider body, canonical K body,
class provider proof, and derivedness declaration form did change. A former sorried
monoidal-closed instance was also replaced; its separate contribution to instance search
was not measured. [U]

## Root and controls

**[M]** The master source hook sees structurally unequal inferred/expected types, unfolds
`derivedTensor`, and compares same-headed `curriedTensor`, MC-D and MC-K applications. It
does not display `DerivedMonoidal` (D') or `toDerivedMonoidal` in its focused Meta delta
trace. This records the 3 ms source conversion only; it does not prove that no other
reduction anywhere in compilation mentions D'. [`source-hook.out`](sdtsf/source-hook.out).

**[C]** The following controls use the same Lean `v4.35.0` and pinned Mathlib. The
`abbrev` intervention changes only `Functor.IsLeftDerivedFunctor₂` from its master
`@[reducible] def` back to the historical `abbrev`; `HasLeftDerivedFunctor₂` remains the
master definition. The sorry intervention replaces only the body of
`DerivedCategory.hasDerivedMonoidalCategory` with historical `sorry`. Both changes are
compiled in external overlay modules; the consumer is recompiled from its master source.
The root probe always checks that recompiled value and compares its inferred and stored
types. The source timings include fresh module compilation and import work; root timings
exclude import time. [`kernel.lean`](sdtsf/kernel.lean).

| Derivedness head | Provider body | Consumer source wall | `Kernel.check` | Explicit root `Kernel.isDefEq` | Evidence |
| --- | --- | ---: | ---: | ---: | --- |
| `@[reducible] def` | finished | 2.34 s | 2 ms | 2 ms | master [M] |
| `@[reducible] def` | `sorry` | 2.33 s | 1 ms | 2 ms | [`control-def-sorry-source.out`](sdtsf/control-def-sorry-source.out), [`control-def-sorry-kernel.out`](sdtsf/control-def-sorry-kernel.out) [C] |
| historical `abbrev` | `sorry` | 61.25 s | 1 ms | 57,598 ms | [`control-abbrev-sorry-source.out`](sdtsf/control-abbrev-sorry-source.out), [`control-abbrev-sorry-kernel.out`](sdtsf/control-abbrev-sorry-kernel.out) [C] |
| historical `abbrev` | finished | 61.20 s | 1 ms | 57,688 ms | [`control-abbrev-filled-source.out`](sdtsf/control-abbrev-filled-source.out), [`control-abbrev-filled-kernel.out`](sdtsf/control-abbrev-filled-kernel.out) [C] |

**[C]** The sorried-provider overlay was verified by `#print axioms`: after recompilation,
both `derivedTensor` and the consumer gained `sorryAx`.
[`control-def-sorry-axioms.out`](sdtsf/control-def-sorry-axioms.out). The unchanged
compiled master consumer loaded with the sorried provider stayed at 2 ms, but that
intermediate load was not the source-recompiled control and is not used in the table.

**[I]** Filling the provider sorry is neither sufficient to remove nor necessary to
remove this delay in the fixed current environment: the `abbrev` rows are both slow,
and the regular-definition rows are both fast. The single-run 90 ms difference between
the two slow root timings is too small to interpret as a proof-body effect. The old
round-two `@[reducible] def` control also reduced the full consumer to 2 ms under
Lean 4.33.1 and old Mathlib [H], while this round's `abbrev` control is slow under
Lean 4.35.0 and new Mathlib [C]. Thus the Lean/Mathlib upgrade alone is not required
for the fast path and is not sufficient to make an `abbrev` path fast. The version
upgrade, the K canonical constructor change, and the D' provider rewrite may still alter
absolute timings or recursive calls. [`../REPORT.md`](REPORT.md).

**[U]** The v4.35.0 build was not instrumented for recursive Kernel call counts or a
parent-ID trace, so no new 6.27M-call comparison, argument-6 attribution, or Kernel D'
exposure claim is made for master. The master Meta hook stops before D' exposure; the
old round-14 argument-6/D' path applies to the historical slow root. The overlay
`abbrev` root uses the same inferred-versus-stored comparison and is comparably slow,
but its internal path was not traced here. The precise contribution of Lean and Mathlib
changes to the ~57-75 s slow-row variation remains unknown.

## Reproduction and limits

**[M,S]** The worktree was clean before fetch, detached at the fetched master, and left
clean. `LAKE_JOBS=16` was used for the targeted Lake build. All probes, overlay source,
generated objects and transient logs lived outside the worktree. At most two Lean jobs
ran concurrently; each invocation used a 3600 s timeout. Disk use was 88-89% during
the work. The reduced files in `sdtsf/` are individually below 5 MB and contain no
machine address or absolute path. No tracked source, kernel logic, or typeclass search
implementation was changed, and no commit or push was made.

**[U]** A preliminary overlay that mixed a manually rebuilt consumer with a symlinked
repository-built finished provider segfaulted in the standalone `Kernel.check` probe.
Rebuilding that provider inside the `abbrev` overlay yielded the successful 57,688 ms
run above. A redundant manually emitted regular-definition/finished-provider overlay
also segfaulted; the authoritative regular-definition/finished-provider result is the
repository-built master object, whose check and root comparison both succeeded. Those
failed mixed-object attempts are not timing evidence about the library.
