# Slow Derived Tensor, round 40: instance requirement chains

## 1. Executive summary

The objects here are `K = HomotopyCategory C (ComplexShape.up ℤ)`, `D = DerivedCategory C`, `Qh = DerivedCategory.Qh`, and `W = HomotopyCategory.quasiIso C (ComplexShape.up ℤ)`. Evidence labels are **[SOURCE]** original syntax, **[ELAB-SYNTH]** original elaboration/search trace, **[ASSIGNMENT]** original metavariable assignment, **[COMPILED]** OLean Expr, **[SUBSTITUTION]** checked replay in an aligned local context, **[CONTROL]** disposable elaboration, and **[UNKNOWN]** an unobserved edge. Trace line numbers refer to the complete compressed traces indexed below.

On the left, the section variable `Qh.HasDerivedMonoidalCategory W` first demands `MonoidalCategory K` when its type is checked. The canonical `HomotopyCategory.MonoidalCategory.instMonoidalCategory/19` wins in the original bridge module. The variable's type is elaborated again when later declarations include it; the final bridge proposition has a separate K search for `Functor.LaxMonoidal.μNatTrans Qh`, also choosing canonical/19. On the right, the analogous searches occur in the adapter module, which imports the shortcut registration; they choose `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures/8`. [SOURCE, ELAB-SYNTH, ASSIGNMENT: `EVENT-LEDGER.tsv`]

The written target `curriedTensor D` independently demands `MonoidalCategory D`: specialized `DerivedCategory.instMonoidalCategory/11` on the left and wrapper `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory/10` on the right. Each D provider takes the already present local `Qh.HasDerivedMonoidalCategory W` binder as its class premise; the bounded D searches show no new K subgoal. The `μNatTrans` D metavariable is assigned through dependent unification with the target's D application, then a D request reports a cached answer. The source `curriedTensor K` in the proposition is inferred from the source functor type associated with `μNatTrans`; there is no third K search in either original proposition command. [ELAB-SYNTH, ASSIGNMENT: `EVENT-LEDGER.tsv`; CONTROL: `C1-SUMMARY.tsv`]

The wrapper D's value contains the **same complete specialized D/11 application** as the bridge application inferred in the adapter body after opening and substituting the adapter binders: all 11 arguments and universes are structurally equal. The outer D applications and the K applications differ structurally across sides. The specialized provider's expected class domain mentions canonical K, while the supplied adapter class binder mentions shortcut K; these domains are structurally different and type-correctly definitionally equal. [SUBSTITUTION: `alignment.out`, `align-local-context.raw.zst`]

## 2. Baseline and exact declarations

The worktree used Lean v4.35.0, Weil revision `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3`, and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The Round 38/39 `abbrev IsLeftDerivedFunctor₂` restoration and both shortcut registrations were retained. The bridge is `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso` in `FromJoel/Algebra/Homology/DerivedCategory/Monoidal.lean`; the adapter is `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor` in `CategoryTheory/Monoidal/Instances/DerivedCategory.lean`. Their original commands, imports, section variables, proof bodies, and order are the Round 39 [bridge source](sdtr39/bridge-source.lean) and [adapter source](sdtr39/adapter-source.lean). [SOURCE]

Both use generic `C`, never the final sheaf specialization. The bridge has a local `MonoidalCategory C` plus tensor-existence hypotheses and no shortcut K registration in its import environment. The adapter has `IsGrothendieckAbelian C`, local `HasColimitsOfSize C`, `MonoidalClosed C`, `BraidedCategory C`, and the shortcut K registration. Its wrapper D instance is available before its proposition declaration. `bridge-availability.out` records that shortcut K and wrapper D are absent at the bridge control site. [SOURCE, CONTROL]

The four traced declarations are `DerivedCategory.instMonoidalCategory` (bridge source lines 37-39), `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso` (45-53), `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory` (adapter source 40-41), and `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor` (45-48). The module import cone was built with `LAKE_JOBS=16`. The unmodified Type and value raw Exprs of these declarations, and the selected opened K/D/proposition occurrences, compare byte for byte with the Round 39 raw captures; this comparison is between compiled declarations, so it does not equate free-variable IDs across independent replays. [COMPILED: `baseline-comparison.tsv`, `baseline/`]

## 3. Experiment A: original requirements and assignments

The observer uses Lean 4.35.0's `Lean.Elab.BuiltinCommand.elabVariable`, `Lean.Elab.Command.runTermElabM`, `Lean.Elab.Binders` binder elaboration, `Lean.Elab.Term.TermElabM.registerSyntheticMVar`/`synthesizeInstMVarCore`, `Lean.Elab.SyntheticMVars`, `Lean.Meta.SynthInstance`, and `Lean.Meta.ExprDefEq` assignment tracing. It enables built-in trace classes in disposable copies of the **exact** Round 39 commands; it makes no synthesis or unification call in the live baseline merely to print a result. See `observer.patch`, `bridge-baseline-trace.lean`, and `adapter-baseline-trace.lean`. [SOURCE, ELAB-SYNTH]

The section-variable command checks its binder type, including the implicit class argument 4 of `Qh.HasDerivedMonoidalCategory W`. Later commands re-elaborate section variables in their own term elaboration state, rather than just reusing an earlier fixed K expression. Bridge K search/assignment pairs appear at trace lines 852/4625, 5629/9402, and 36492/40265. Adapter pairs appear at 944/1046, 1925/2027, and 97110/97212. Within each later proposition command the binder K and `μNatTrans` K are different metavariables: bridge `?m.36`/`?m.66`, adapter `?m.22`/`?m.52`. IDs are local to those commands. [ELAB-SYNTH, ASSIGNMENT: `EVENT-LEDGER.tsv`, `bridge-events.txt`, `adapter-events.txt`]

The bridge proposition's target D search starts at line 40479 and assigns `?m.50` specialized D at 40889. The adapter starts at 97425 and assigns `?m.36` wrapper D at 97522. The class premise is a local binder at these searches. In the wrapper's **value**, a separate D goal at adapter line 2244 selects the specialized provider, assigning `?m.37` at 95002; this is not a K goal under that D request. The bridge's `instMonoidalCategory` value instead asks for `MonoidalCategory (DerivedMonoidal Qh W)` and selects `DerivedMonoidal.instMonoidalCategory` at bridge line 14229. These value goals differ from `MonoidalCategory D`. [ELAB-SYNTH, ASSIGNMENT]

In the proposition Type, target D constrains the `μNatTrans` D argument through assignments `?m.69` at bridge line 41477 and `?m.55` at adapter line 98121. The inferred source-functor metavariable is then assigned the `postcompose₂.obj Qh` application to `curriedTensor K` (`?m.61` at bridge 41481, `?m.47` at adapter 98126). K synthesis for `μNatTrans` starts at 41495/98140 and assigns `?m.66` canonical/19 at 45273 or `?m.52` shortcut/8 at 98247. The later D requests at 45281/98255 report cached results. The source tensor at proposition `arg11.arg5` is inferred from this dependent source-functor type; no separate source-tensor syntax occurs in these proposition commands. [ASSIGNMENT, ELAB-SYNTH, COMPILED]

The proof values have distinct `IsLeftDerivedFunctor₂` searches: the bridge's `inferInstanceAs` resolves the derived-monoidal proof at line 59031; the adapter's `inferInstance` resolves its D proof to the bridge application at 98967. They are not monoidal K/D searches. The event ledger retains command, phase, local goal, result, and exact trace line; `SITE-MAP.tsv` adds source spans, actual application arguments, and section context/universes. The excerpts retain candidate failures, recursive premises, pending processing, and before/after assignments. [ELAB-SYNTH: `EVENT-LEDGER.tsv`, `SITE-MAP.tsv`, `bridge-events.txt`, `adapter-events.txt`]

## 4. Experiment B: requirement graphs and alignment

Each arrow below has a row in `DEPENDENCY-LEDGER.tsv`; dotted uncertainty is written explicitly instead of inferred from ordering. [SOURCE, ASSIGNMENT, COMPILED]

```text
LEFT:  variable Qh.HasDerivedMonoidalCategory W --binder arg4 search--> canonical K/19
       binder 10 -----------------------------------------------> specialized D/11 arg10
       written curriedTensor D --fresh D search---------------> specialized D/11 arg10.arg2
       target D --dependent assignment-------------------------> μNatTrans arg5 specialized D/11
       μNatTrans Qh --fresh K search---------------------------> μNatTrans arg2 canonical K/19
       μNatTrans source functor type ---------------------------> arg11.arg5.arg2 canonical K/19

RIGHT: variable Qh.HasDerivedMonoidalCategory W --binder arg4 search--> shortcut K/8
       binder 9 -----------------------------------------------> wrapper D/10 arg9
       wrapper D value --fresh D search + local binder-------> inner specialized D/11 arg10
       written curriedTensor D --fresh D search---------------> wrapper D/10 arg10.arg2
       target D --dependent assignment-------------------------> μNatTrans arg5 wrapper D/10
       μNatTrans Qh --fresh K search---------------------------> μNatTrans arg2 shortcut K/8
       μNatTrans source functor type ---------------------------> arg11.arg5.arg2 shortcut K/8
```

The two K searches within each proposition command are independent *requests* with different metavariable IDs and no observed direct assignment between them; their final results agree because the available candidate set and context agree. The D target and D μ arguments have different metavariable IDs but a concrete dependent-unification assignment connects them. The source tensor K is a dependent transfer from `μNatTrans`'s inferred source functor, not an independent search. The later D synthesis logs a cached result, not a shared metavariable; its exact cache key/answer pointer is not exposed. [ASSIGNMENT, CONTROL, UNKNOWN]

| Corresponding result in opened propositions | Structural equality across sides | Type-correct DefEq replay | Construction alignment |
|---|---|---|---|
| Class binder K, left binder 10 arg4 / right binder 9 arg4 | No: canonical/19 vs shortcut/8 | Yes for K applications | Same binder-type elaboration mechanism; different import candidates and result |
| Source tensor K, `arg11.arg5.arg2` | No: canonical/19 vs shortcut/8 | Yes | Same inference from μ source type; different K result |
| μ K, `arg14.arg2` | No: canonical/19 vs shortcut/8 | Yes | Separate K search on both sides; different result |
| Target D, `arg10.arg2` | No: specialized/11 vs wrapper/10 | Yes | Fresh D search on both sides; different available provider |
| μ D, `arg14.arg5` | No: specialized/11 vs wrapper/10 | Yes | Dependent assignment and later cache report on both sides |
| Adapter wrapper's inner specialized D vs bridge inferred specialized D | **Yes**, all 11 arguments, levels `[w,v,u]` | Yes | Deeper provider application after binder substitution; not the outer D search result |

The adapter wrapper's inner specialized D has the same 11 arguments as the inferred Type of the actual bridge proof used in the adapter value, in a common opened context. The four support arguments at positions 6-9, including generated proof declarations, agree structurally. Its argument 10 is the local class binder. The provider's expected class domain embeds canonical K while that binder's domain embeds shortcut K: unequal Exprs, definitionally equal types. This checks the actual dependent-premise boundary without inspecting later reduction. The shortcut's internal canonical K application is likewise a separate construction level and is not identified with event 7787's left occurrence. [SUBSTITUTION: `alignment.out`, `align-left-d.raw.zst`, `align-inner-d.raw.zst`, `align-expected-class.raw.zst`, `align-supplied-class.raw.zst`]

## 5. Experiment C: isolation and explicit controls

The five C1 commands are separate `#check` elaborations at the original position on each side. Each command reconstructs the section binder and starts a fresh term elaboration state, so its binder K demand is counted separately; the local class premise remains available for D. The table counts *new goals* within the indicated probe command, not all nested synthesis calls. [CONTROL: `C1-SUMMARY.tsv`, `bridge-c1.lean`, `adapter-c1.lean`]

| Probe, each side | K new goals | D new goals | Observation |
|---|---:|---:|---|
| Class-binder type | 2 | 0 | binder reconstruction plus tested class type; same side-specific K head |
| Target tensor | 1 | 1 | binder K plus D provider; no K child of D |
| `μNatTrans Qh` | 2 | 1 | binder K and source K; D from μ expected type |
| Standalone source `curriedTensor K` | 2 | 0 | additional K request exists when asked separately; this is counterfactual |
| Whole proposition Type | 2 | 1 | binder K and μ K; no third source K search |

For C2, each control is a disposable copy of the original module at its original declaration position. `Term.elabToSyntax` supplies a captured complete Expr at exactly the selected `@curriedTensor` or `@Functor.LaxMonoidal.μNatTrans` argument, then the proposition is elaborated; `Meta.check` and a temporary Kernel declaration check run in a nonpersistent environment. The baseline reference OLean is loaded read-only, and binder free variables are substituted in order. Source, controls, logs, and complete proposition Exprs are indexed below. [CONTROL]

| Fixed site | Left with exact left baseline | Right with exact right baseline | Right with transported left result |
|---|---|---|---|
| Class-binder K (`HasDerivedMonoidalCategory.arg4`) | Type and value remain baseline | Type and value remain baseline | Inapplicable at original binder site: transported canonical K includes wrapper-generated `_proof_3` not declared yet |
| Target tensor D (`curriedTensor.arg2`) | Other K/D occurrences retain baseline | Other K/D occurrences retain baseline | μ D becomes exact left specialized D; binder and source/μ K stay shortcut |
| μ source K (`μNatTrans.arg2`) | Other K/D occurrences retain baseline | Other K/D occurrences retain baseline | Source tensor K becomes exact left canonical K; binder K stays shortcut; D stays wrapper |
| μ target D (`μNatTrans.arg5`) | Other K/D occurrences retain baseline | Other K/D occurrences retain baseline | μ D becomes exact left specialized D; target D remains wrapper; their Exprs differ but type-check |
| Both μ K and D | Other occurrences retain baseline | Other occurrences retain baseline | Not needed for single-factor inference |

The fixed class-binder controls replace only that binder's K application; they compile full modules with original final Type/value structurally identical to baseline. A separate source-tensor C2 site was omitted because the original source has no such independently elaborated argument. The adapter's transported K/D come from the actual bridge argument in its compiled proof value, opened under adapter binders; no new `inferInstance` supplies the fixed site. The bridge environment lacks the shortcut K and wrapper D, so reverse cross-side controls are inapplicable without changing imports. [CONTROL, SUBSTITUTION]

At the adapter's generated local `HasColimitsOfSize` support constant, the copied probe filename changes a generated declaration name. Therefore the Kernel gate for captured right K must run with the probe at the original module path; the capture and report explicitly retain this filename identity boundary. `C2-SUMMARY.txt` records the gate outcome for each control. [CONTROL]

These controls establish that fixing target D transfers to μ D, and fixing μ K transfers to the inferred source tensor K, while the binder K remains separately selected in the right cross-K control. They do not prove absence of every possible postponed constraint; the original trace plus these single-site controls bound that conclusion to the tested proposition and contexts. The cross-side class-binder intervention cannot be isolated as a single factor in the original adapter environment. [CONTROL, UNKNOWN]

## 6. Experiment D: correspondence to event 7787

The adapter value is `inferInstance/2`: argument 0 is the required proposition and argument 1 is the actual bridge application. Its argument 1 inferred Type and argument 0 correspond to the two Round 38 event-7787 propositions. Round 39 established that correspondence from compiled declarations and the opened application; Round 40 rechecked the unmodified Exprs against those captures. The exact internal Kernel caller frame remains uncaptured. [COMPILED: `baseline-comparison.tsv`; SUBSTITUTION: `alignment.out`]

| Role | Left root-2181 node | Right root-2181 node | Expr path |
|---|---:|---:|---|
| Proposition | 30296 | 30352 | root |
| Target tensor | 29962 | 4910 | `arg10` |
| D application | 29961 | 4665 | `arg10.arg2` |
| Source functor | 30237 | 4939 | `arg11` |
| Source tensor | 30236 | 4938 | `arg11.arg5` |
| K application | 30235 | 4651 | `arg11.arg5.arg2` |

The μ K/D paths are `arg14.arg2` and `arg14.arg5`. Round 38's node table is in `sdtr38/data/adapter-first-pair-nodes.tsv`. Control propositions have no historical node/event ID. Root 2181 checks `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor`; the final `Round17.directTensorControl` root 556 has shortcut K on both sides with differing support arguments and is a separate consumer. [COMPILED]

## 7. Conclusions

Observed interference is **dependent transfer**, from target D to μ D and from μ source K to the inferred source tensor K, plus reuse of a cached D answer after dependent assignment. The class-binder K and μ K are separate search goals in both original proposition commands, and C1/C2 show that changing μ K can change source K without changing the class-binder K. D-provider searches consume a local class premise; no direct K child goal occurs inside the bounded searches. Thus the presence of a K-bearing class domain in D/11 does not establish that D created the K search. [ASSIGNMENT, ELAB-SYNTH, CONTROL]

[UNKNOWN] The trace does not identify the exact cache-entry object or prove the internal identity/alias relationship between the μ K metavariable and every dependent source-functor subexpression. It does not cover all postponed constraint internals. The cross-side class-binder K control is ill staged before the adapter's support proof exists, so it cannot establish a counterfactual result at that site. These limits do not affect the recorded final Exprs or the direct assignment edges.

## 8. Cost-analysis handoff

For subsequent work, the relevant raw entry paths are proposition root, target `arg10`/D `arg10.arg2`, source `arg11`/tensor `arg11.arg5`/K `arg11.arg5.arg2`, and μ instances `arg14.arg2`/`arg14.arg5`. The right wrapper D includes an inner specialized D whose full application aligns with the left specialized D after binder substitution; the outer D and K applications differ. This round stops at construction and event-7787 correspondence. [COMPILED, SUBSTITUTION]

## 9. Artifacts and reproduction

Reduced evidence is in `sdtr40/`. The principal indexes are [event ledger](sdtr40/EVENT-LEDGER.tsv), [dependency ledger](sdtr40/DEPENDENCY-LEDGER.tsv), [source-site map](sdtr40/SITE-MAP.tsv), [C1 counts](sdtr40/C1-SUMMARY.tsv), [C2 outcomes](sdtr40/C2-SUMMARY.txt), [raw Expr index](sdtr40/RAW-INDEX.tsv), [baseline byte comparison](sdtr40/baseline-comparison.tsv), and [archive SHA-256 manifest](sdtr40/CAPTURE-SHA256.tsv). Complete compressed Expr captures indexed there include the [bridge proposition](sdtr40/baseline/r39-bridge-type-prop.raw.zst), [adapter proposition](sdtr40/baseline/r39-adapter-type-prop.raw.zst), [adapter's opened bridge Type](sdtr40/baseline/r39-adapter-open-bridge-inferred-prop.raw.zst), [adapter's opened required Type](sdtr40/baseline/r39-adapter-open-expected-prop.raw.zst), [aligned local context](sdtr40/alignment/align-local-context.raw.zst), [aligned inner D](sdtr40/alignment/align-inner-d.raw.zst), and [transported μ K control](sdtr40/controls/adapter-c2-left-mu-k-prop.raw.zst). The archive manifest lists every complete trace, each below 5 MB.

The focused trace excerpts are [bridge](sdtr40/bridge-events.txt) and [adapter](sdtr40/adapter-events.txt); the alignment replay output is [here](sdtr40/alignment.out). The observer is [this patch](sdtr40/observer.patch) applied to the original Round 39 files. Reproduction sources are [bridge baseline](sdtr40/bridge-baseline-trace.lean), [adapter baseline](sdtr40/adapter-baseline-trace.lean), [bridge C1](sdtr40/bridge-c1.lean), [adapter C1](sdtr40/adapter-c1.lean), [bridge C2](sdtr40/bridge-c2.lean), [adapter C2](sdtr40/adapter-c2.lean), [bridge class](sdtr40/bridge-class.lean), [adapter class](sdtr40/adapter-class.lean), [adapter cross-class](sdtr40/adapter-class-other.lean), [alignment](sdtr40/Probe40Align.lean), and [bridge availability](sdtr40/bridge-availability.lean) with its [result](sdtr40/bridge-availability.out).

Reproduce on the pinned revisions with the Round 39 abbreviation patch, build only `WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory` with `LAKE_JOBS=16`, and run the probe sources in the corresponding original module environments. Compile the adapter C2 source at the original adapter module path so its generated local-instance name matches the captured application; restore the original file after the disposable run. `bridge-c2.lean` has no filename-generated support-name dependency. The full trace archive is external to this repository; `CAPTURE-SHA256.tsv` identifies it. No Kernel/typeclass behavior or final project declaration was changed.
