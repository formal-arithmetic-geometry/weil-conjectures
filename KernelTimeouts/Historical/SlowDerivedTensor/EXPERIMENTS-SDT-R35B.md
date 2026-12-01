# Round 35 B: specialized fields and DerivedMonoidal exposure

Evidence labels: **[K35]** executed Kernel event; **[L35]** exhaustive expression-lineage scan; **[V34]** prior compiled-value replay; **[G]** observation boundary. Exact expression IDs and complete event records are in the [lossless DAG](sdtr35/DAG-MANIFEST.md). All call IDs use explicit type-conversion root 540.

## Specialized fields

**[K35]** `tensorObj` projects at call 48, returning checked/stored `_aux_1` applications (hashes `1049406585`/`3123447159`) that call 49 compares. Each application has 13 arguments: 11 provider arguments followed by two object arguments. Child 52 compares argument 10, the identical `DerivedCategory.hasDerivedMonoidalCategory` application (`P_D`, hash `1863750268` on both sides). Arguments 0-5 have equal side hashes; proof arguments 6-9 have different hashes; argument 10 is equal; object arguments 11-12 differ. Their full expressions and universe levels are in [call 49](sdtr35/data/call-49.raw.gz) and the [provider table](sdtr35/data/provider-args.tsv). No delta event unfolds `_aux_1` itself, hence no beta substitution of its generic arguments executes. The exact stopping point is the compared specialized application.

**[K35]** `whiskerLeft` projects at call 509, returning `_aux_3` applications compared at call 510. `whiskerRight` projects at call 542, returning `_aux_5` applications compared at call 543. Each has 15 arguments: the same eleven side-specific provider arguments 0-10 as `_aux_1`, then four whisker arguments. Each comparison succeeds; neither auxiliary is delta unfolded. The Kernel order is tensor, left, right. [Calls 509/510](sdtr35/data/call-509.raw.gz), [call 510](sdtr35/data/call-510.raw.gz), [calls 542/543](sdtr35/data/call-542.raw.gz), [call 543](sdtr35/data/call-543.raw.gz), [provider table](sdtr35/data/provider-args.tsv).

**[K35,L35]** The three fields share their first eleven provider arguments, including the identical argument-10 provider on both sides, but the trace does not expose a generic derivedness field from any of them. Each field is reached sequentially through the same surrounding `MC-D` structure; no executed reduction of one specialized auxiliary exposes another. The canonical K name can appear transiently in a returned lambda body or actual inferred type during the provider projection, without becoming a compared operand. [Lineage scan](sdtr35/data/lineage-final.raw.gz), [event graph](sdtr35/KERNEL-EVENT-GRAPH.md).

## D' boundary

**[L35]** The complete scan covers 8,090,168 compared operands on each side, 5,757,257 comparison-level reduction results on each side, 29,128,403 intermediate reduction results, and 15,851,803 actual inferred-type returns. There are zero nested occurrences of `DerivedMonoidal`, `DerivedMonoidal.instMonoidalCategory`, `DerivedMonoidal.tensorObjAux`, `DerivedMonoidal.whiskerLeftAux`, `DerivedMonoidal.whiskerRightAux`, or `toDerivedMonoidal` in all four classes. Consequently no first actual D' or MC-D' expression, inferred-type exposure, or compared operand exists in this measured conversion. [Lineage scan](sdtr35/data/lineage-final.raw.gz), [lossless DAG](sdtr35/DAG-MANIFEST.md).

**[V34,G]** The specialized auxiliary declarations' *compiled values* reference their generic counterparts. That is a declaration dependency, not a reduction in this conversion. The missing next operation would be delta unfolding of `_aux_1`, `_aux_3` or `_aux_5`; the trace compares their matching specialized heads and arguments successfully before such an unfold. [Round 34 compiled-value report](EXPERIMENTS-SDT-R34B.md), [full event stream](sdtr35/DAG-MANIFEST.md).

## Compared pairs selected for this stage

Every row has exact operands in the [DAG capture](sdtr35/DAG-MANIFEST.md), with a readable slice linked separately.

| Evidence | Root call and compared pair | Result | Readable capture |
|---|---|---|---|
| [K35] | 48: `MC-D.tensorObj` projection | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 48](sdtr35/data/call-48.raw.gz) |
| [K35] | 49: paired `_aux_1` applications | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 49](sdtr35/data/call-49.raw.gz) |
| [K35] | 52: shared provider argument 10 | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 52](sdtr35/data/call-52.raw.gz) |
| [K35] | 509: `whiskerLeft` projection | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 509](sdtr35/data/call-509.raw.gz) |
| [K35] | 510: paired `_aux_3` applications | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 510](sdtr35/data/call-510.raw.gz) |
| [K35] | 542: `whiskerRight` projection | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 542](sdtr35/data/call-542.raw.gz) |
| [K35] | 543: paired `_aux_5` applications | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 543](sdtr35/data/call-543.raw.gz) |
