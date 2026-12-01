# Round 34: Causal chain and controls

Evidence labels: **[S]** pinned source; **[R]** raw Expr; **[M]** actual Meta source trace; **[K]** Kernel event/replay; **[V]** compiled value and beta replay; **[T]** independent STM replay; **[D]** aligned DefEq test; **[N]** bounded negative; **[G]** unresolved edge. Full pairs and their lossless captures are in the [10,204-row appendix](sdtr34/COMPARED-PAIRS.md).

## Chronology

```text
[S,R] direct expected Type: IsLeftDerivedFunctor₂ (curriedTensor D) (μNatTrans Qh) W W
      source elaboration / instance synthesis
[R]   stored expected: MC-D twice, K shortcut twice
[R]   proof application: DerivedCategory.isLeftDerivedFunctor₂CurriedTensor C
      Meta.inferType; Kernel.check (separate observations)
[R]   inferred Type: MC-D twice, K shortcut twice
      actual Meta DefEq at trace line 14519
[M]   delta IsLeftDerivedFunctor₂ (14528)
      nested Meta DefEq / projection reduction
[M]   tensorObj -> MC-D.toMonoidalCategoryStruct.1 (14583-14584)
      projection reduction / Meta delta
[M]   DerivedCategory.instMonoidalCategory._aux_1 (14590-14592)
[V]   compiled _aux_1 body: DerivedMonoidal.tensorObjAux
      [G] no observed comparison of D' or MC-D' head

[S,R] original proof application
      compiled declaration application, not an observed conversion edge
[V]   adapter -> generic bridge -> generated proof -> D' derivedness helper
      beta substitution
[V]   generic field/10, argument 4 = MC-K-canonical
      inferType of compiled proof application
[V]   HasLeftDerivedFunctor₂/9, source argument 6 = Functor.comp/8
      aligned local-context Kernel DefEq, separate from original conversion
[D]   source DefEq STM F_L = true; source DefEq STM F_R = true
[T]   STM F_L canonical K, STM F_R shortcut K
```

**[M,K,V]** The first original comparison demand on the MC-D implementation is the target `tensorObj` projection, followed by a delta call on `_aux_1`. The corresponding Kernel replay has its own call-48/49 lineage; neither event ID is reused as an STM bound. The compiled `_aux_1` value names the generic D' tensor helper, establishing a demanded compiled implementation, while an exact post-delta D' operand was not serialized. [Meta trace](sdtr34/data/meta-trace.out.gz), [Kernel pair](sdtbs/data/pair-D540-c49-enter-0.txt.gz), [compiled auxiliary](sdtr34/data/B-specialized-aux1-value.raw.gz).

**[V,G]** The original proof's imported compiled value reaches the generic derivedness field and fixes its K argument to canonical. That edge is proven by declaration applications and beta substitution. No source Meta or Kernel comparison was observed unfolding that proof value to the field; the arrow from the type-conversion branch to the generic-proof branch is therefore deliberately absent. [Compiled chain](sdtr34/data/compiled34.out), [beta replay](sdtr34/data/match34.out), [Meta trace](sdtr34/data/meta-trace.out.gz).

**[D,T,N]** The first verified expression-level meeting with STM is the aligned **DefEq comparison** of the compiled original field's source with STM's sources. Neither pair is structurally identical. The STM canonical/shortcut pair itself was not generated as a paired operand by the original direct conversion: the original raw Types have shortcut/shortcut, and STM's right shortcut source comes from its separate D' provider replay. [Aligned sources](sdtr34/data/C-specialized-source.raw.gz), [STM source pair](sdtr34/data/stm-source-left.raw.gz), [comparison](sdtr34/data/match34.out).

## Controls

| Control | Result and limit |
| --- | --- |
| [S,R,K] A: direct baseline | `curriedTensor D` is the expected functor; both shortcut instances remain. Fresh `Kernel.check` 3 ms and explicit DefEq `true` in 87,444 ms; prior same-hash indexed replay recorded 8,090,168 calls. [source](sdtr34/probes/Direct.lean), [fresh result](sdtr34/data/kernel34.out), [prior index](sdtbs/data/direct-index.err). |
| [S,K] B: regular definition / abbreviation | Existing fixed-toolchain control: regular `@[reducible] def` with finished provider had 2 ms explicit Kernel DefEq; historical `abbrev` overlay with finished provider had 57,688 ms. This control concerns the outer definition boundary and is not the direct round-34 source trace. [control report](EXPERIMENTS-SDT-SF.md). |
| [V,M] C: provider value replay | MC-D's compiled `inferInstance` value selects `DerivedCategory.instMonoidalCategory/11`; its tensor auxiliary body names `DerivedMonoidal.tensorObjAux`. The original Meta trace separately shows actual demand on that auxiliary. The compiled field-proof chain is a value replay, not evidence that conversion unfolded it. [audit](sdtr34/data/compiled34.out), [trace](sdtr34/data/meta-trace.out.gz). |
| [T,D] D: STM reference replay | Pinned STM source extraction gives canonical-left/shortcut-right `Functor.comp` functors; aligned comparisons against the compiled original field source are structural `false/false`, Kernel DefEq `true/true`. [STM log](sdtr34/data/stm34.out), [aligned log](sdtr34/data/match34.out). |

## Evidence limits

**[G]** The source trace lacks the lossless `ensureHasType` entry stack, complete metavariable assignments, and local-instance array. It prints the two outer Type comparisons and their nested operations, while the raw stored/inferred Types were captured after elaboration. [A report](EXPERIMENTS-SDT-R34A.md).

**[G,N]** Neither the source Meta trace nor the prior complete compared-head Kernel observer establishes an actual comparison headed by D', MC-D', `DerivedMonoidal.instMonoidalCategory`, or the generic derivedness field. The negative is bounded to printed Meta events and the Kernel compared-head observer; transient nested expressions remain outside it. [B report](EXPERIMENTS-SDT-R34B.md).

**[G]** The fresh explicit Kernel replay returned `true`, but did not emit anatomy counters despite the observational executable. The 8,090,168-call figure belongs to the separate prior indexed root with matching source and Expr hashes. [Fresh output](sdtr34/data/kernel34.out), [prior root](sdtbs/data/direct-index.err).

**[S]** No Kernel conversion rule, reducibility hint, provider declaration, or typeclass policy was changed. The isolated worktree was removed after resolving its path; no commit or push was made. Disk returned to 89% after cleanup. [Status and provenance](sdtr34/STATUS.md).
