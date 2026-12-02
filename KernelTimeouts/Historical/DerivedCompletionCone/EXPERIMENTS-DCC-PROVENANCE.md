# Derived Completion Cone: expression provenance

## Scope and source correction

This is a Lean 4.33.1 investigation at Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The source baseline is
`9ba4d01f55cd864882a84a5f566d52ef44c2d389`; the control revision is
`fe5f5d78f1cbf7fcd24dd98bc2bbf72e0ffb243b`. The Lean source hash is
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The original module is
`WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs`, with the
eight-binder context `{C}, [Category C], [EssentiallySmall C], J, {R},
[CommRing R], I, K`. Runs used
`-Dbackward.isDefEq.respectTransparency=false -DmaxSynthPendingDepth=3`.
Only the import cone for `Complete.Defs` was built in a detached source tree;
the package checkout was verified at the same Mathlib revision. The
instrumented kernel was the existing read-only READY4.2 observer; no kernel
or typeclass-search semantics were changed. [SOURCE]

There is a correction to the case input. At `9ba4d01f55c`, the committed
`DerivedCategory.derivedCompletionCone` already has the named result type
`Cone (DerivedCategory.derivedCompletionDiagram J I K)`. Its real body is
`((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (rho_ K).inv`.
The `fe5f5d78f1c` revision retains that named type and changes the cone body.
The archived slow declaration is the separate `HistoricalR2.inlineCone :=
sorry` diagnostic, not the committed cone. A prior WIP source has inline cone
text inside a block comment, not an active declaration. The real-body test
below is an explicitly labelled inline-type overlay of the `9ba4d01f55c`
body. [SOURCE]

## Verified comparison boundary

The archived diagnostic's actual final inferred-versus-declared Kernel root
is MDA root 1849, call 1. Its complete printed operands are
[`mda/pair-1.json.gz`](mda/pair-1.json.gz); the archived audit records 36
minimal proof positions in
[`mda/proof-position-exprs.txt`](mda/proof-position-exprs.txt).
The fresh diagnostic extraction reproduced the first path and generated
declarations in [`dccprov/diagnostic-first-pair.txt`](dccprov/diagnostic-first-pair.txt).
The archive's free-variable names differ from this new file's hygienic names;
the path, heads, application arities, and proposition types were re-anchored,
not declared byte-identical across files. [KERNEL-ENTRY][COMPILED]

For the real-body inline overlay, a normal observed check reached final root
1843 and ended with `(kernel) deterministic timeout`. Its two observer runs
made exactly 12,024,329 recursive calls; root wall timers were 187.964 s and
160.044 s. The preceding root 1842 completed in 2.096 s in the first run.
These figures are separate from the archived diagnostic's 12,220,822 calls.
The root-filtered capture covers the first 1,190 calls (3,000 raw events),
not the full recursive tree. Root 1843 call 4 compares
`realInlineCone._proof_2` with
`isGrothendieckAbelian_sheaf_of_essentiallySmall`; through its proposition
type and `sheafIsAbelian`, call 10 compares `realInlineCone._proof_1` with
`hasSheafify_of_essentiallySmall`, and call 11 compares their `HasSheafify`
propositions. See [`real-kernel-entry.jsonl`](dccprov/real-kernel-entry.jsonl)
and [`real-kernel-summary.txt`](dccprov/real-kernel-summary.txt).
The separately skipped-Kernel extraction retains the full raw `Expr` trees
and matches these heads and paths. The C++ observer records heads, paths,
hashes, and parent calls, not a lossless serialization of root 1843's full
operands. [KERNEL-ENTRY][COMPILED]

## Pair ledger

The full ledger, with side, path, full expression and inferred-type references,
source site, supplying operation, context, and evidence status, is
[`dccprov/pair-ledger.tsv`](dccprov/pair-ledger.tsv).

| Pair | Boundary and zero-based path | Inferred/value side | Declared/type side | Status |
| --- | --- | --- | --- | --- |
| P1-D | Diagnostic root 1849; `root/body` seven times, then `/domain/fn/arg/arg` | `inlineCone._proof_1` / 6 args | `hasSheafify_of_essentiallySmall` / 8 args | Archived entry and fresh structural extraction |
| P1-R | Real root 1843, call 10; same enclosing path | `realInlineCone._proof_1` / 6 args | same sheafification instance / 8 args | Actual descent plus full extraction |
| P2-R | Real entry extraction; `root/body` eight times, then `/arg/arg/fn/arg` | `monoidalCategoryOfMonoidalClosedBraidedCategory` / 10 args | same head / 10 args | Complete applications; actual descendant reachability not established |
| P3-R | P2-R flattened `arg9` | `realInlineCone._proof_12` / 6 args | `DerivedCategory.hasDerivedMonoidalCategory` / 10 args | Complete proof applications and types |

P1-R's two proposition types are structurally identical complete
`HasSheafify J (ModuleCat R)` applications. P2-R has identical universes
`[succ u, succ u, succ (succ u)]` and equal arguments 0 (`Sheaf`) and 1
(the sheaf category instance). Arguments 2-9 differ structurally. The
complete inferred Types of the outer P2 applications are structurally
different. P3-R's two proposition Types are also structurally different;
they are applications of `Functor.HasDerivedMonoidalCategory` containing
different proof-bearing support expressions. All full argument spines and
Types are in [`real-monoidal-pair.txt`](dccprov/real-monoidal-pair.txt).
[COMPILED]

## Construction chains

**P1, the first proof family.** The `K : DerivedCategory Sh` binder requires
the category/abelian/derived-category structure of `Sh := Sheaf J (ModuleCat
R)`. The `sheafIsAbelian` instance creates a `HasSheafify J (ModuleCat R)`
subgoal. In the original declaration environment, the trace lists the
available sheafification candidates and selects
`GrothendieckTopology.hasSheafify_of_essentiallySmall`; the same complete
eight-argument application appears on the declared side. It uses
`ModuleCat.moduleCategory`, `ModuleCat.abelian`,
`instIsGrothendieckAbelianModuleCat`, and the local `Category C` and
`EssentiallySmall C` hypotheses. This requirement belongs to the binder
domain, before the inline tensor use. The trace repeats `HasSheafify`
searches, so no particular numeric metavariable ID is assigned to this
specific final occurrence. [`diagnostic-source-trace-key.txt`](dccprov/diagnostic-source-trace-key.txt)
and [`real-source-trace-key.txt`](dccprov/real-source-trace-key.txt).
[SOURCE][ELAB-SYNTH][UNKNOWN]

The value's lambda binder domain instead contains the generated application
`realInlineCone._proof_1 C instCategory instEssentiallySmall J R instCommRing`.
Its stored theorem has exactly those six parameters, result
`HasSheafify J (ModuleCat R)`, and a body applying the declared-side
sheafification instance with its eight arguments. Substituting its actual
six arguments into that body and beta-reducing gives the declared-side proof
application by structural equality (`PAIR_EXPANDED_BODY_MATCH=true`). The
same generated shape occurs in the archived diagnostic. The pinned
`PreDefinition.abstractNestedProofs` processes non-theorem values before
declaration creation; `Meta.AbstractNestedProofs.visit` traverses lambda
binder domains and replaces nontrivial proof applications by auxiliary
theorems. This accounts for the generated constant in the stored value, but
the exact original pre/post transformation event was not logged. See
[`real-first-pair.txt`](dccprov/real-first-pair.txt) and
[`real-generated-proofs.txt`](dccprov/real-generated-proofs.txt).
[COMPILED][SUBSTITUTION][ABSTRACTION][UNKNOWN]

**P2/P3, derived monoidality.** The declared inline `Functor.comp` contains
`tensorLeft K`. Mathlib's `tensorLeft` is an abbreviation of
`(curriedTensor D).obj K` and requires `[MonoidalCategory D]` for
`D := DerivedCategory Sh`. The declaration trace creates that class goal,
lists `DerivedCategory.instMonoidalCategory_weilConjectures` and
`DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory`, and
selects the latter. Its source telescope has ten arguments; argument 9 is
the `Qh.HasDerivedMonoidalCategory` premise. Search selects
`DerivedCategory.hasDerivedMonoidalCategory` for that premise, with the
sheaf monoidal, closed, preadditive, braided, and flat-resolution support
shown in the full application. The real-body trace also shows a cached
monoidal answer and a later fresh monoidal subgoal under
`MonoidalCategoryStruct`; the exact search result ID feeding the final
value-side provider occurrence was not tagged. [SOURCE][ELAB-SYNTH][UNKNOWN]

At the final extracted Type pair, P2 is the same provider head on both
sides, with the same universes. P3 is the unequal proof at its argument 9:
the value side contains generated `realInlineCone._proof_12`, while the
declared side contains the concrete `DerivedCategory.hasDerivedMonoidalCategory`
application. `_proof_12` has six abstract section parameters; its stored
body applied to those exact arguments beta-reduces to the complete declared
proof application (`MC_ARG_EXPANDED_BODY_MATCH=true`). This is structural
alignment after an explicit substitution, not an independent DefEq test or
an observed Kernel reduction. The other unequal provider arguments are
retained in the capture, without claiming one of them owns the timeout.
[COMPILED][SUBSTITUTION][ABSTRACTION]

The responsible representation mechanism for these two verified proof
pairs is value-side nested-proof abstraction after elaboration. The
class searches on the declared and real value paths select the same
named providers in this environment; this is not a canonical-versus-shortcut
candidate-set difference. Proof abstraction creates the different heads;
the dependent proposition Types carry further unequal support expressions.
This establishes provenance of the pairs, not a causal allocation of the
12-million-call cost. [SOURCE][COMPILED][ELAB-SYNTH][SUBSTITUTION]

## Controls and frontier

The two after-the-fact expansion checks are bounded [SUBSTITUTION/REPLAY]
controls. Both are structurally equal after substituting the real auxiliary
declaration's actual universe and term arguments. They do not alter the
original definition, so no performance cut is claimed. Existing named
diagram and shared-local-instance controls are kept as historical
[CONTROL] results in `REPORT.md`; they change the root representation or
telescope and were not rerun here. The first `HasSheafify` proposition
comparison is cheap in the archived audit; it is a provenance anchor, not
evidence that this proof alone causes the expensive descendant tree.

The remaining edges are precise. No active committed inline cone declaration
exists at the specified `9ba4d01f55c` revision, so its genuine historical
source-to-Kernel conversion cannot be recovered there. The real-body
inline-type overlay supplies a new actual Kernel root and matching extracted
proof pairs, but root 1843's full C++ entry operands were not serialized
losslessly; its first 1,190 calls were observed. The pre- and post-
`abstractNestedProofs` expressions, per-proof replacement map, and
syntax-ref-to-final-metavariable mapping were not captured on the actual
declaration path. A baseline-preserving source-level single-argument
replacement, and an actual Kernel descendant linking P3 to a measured
exclusive cost share, are also absent. Those records are needed for any
stronger claim about distinct requirement transfers or a cost-causing leaf.
[UNKNOWN]

## Artifacts

All reduced captures and five observational probe sources are under
[`dccprov/`](dccprov/). Complete extraction output, elaborator traces,
root-filtered and unfiltered Kernel events, and the two recovered MDA
inputs are stored separately as compressed files. Their names and SHA-256
checksums are in [`CAPTURE-SHA256.tsv`](CAPTURE-SHA256.tsv), where `archive/`
denotes the separate full-capture archive. Every archived file is below
5 MB, and the repository copy is below 50 MB. Nothing was committed or
pushed.
