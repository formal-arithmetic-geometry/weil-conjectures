# Round 37 provenance

**[COMPILED]** The [probe source](probes/Probe37.lean) imported the pinned [Direct consumer](probes/Direct.lean), read compiled declaration Types and values, and ran under the observational Lean v4.35.0 build. Its raw Expr output is `Lean.Expr.repr`; [probe log](data/probe.out) records heads, levels, hashes, paths, and ten local binders. [Full-capture checksums](CAPTURE-SHA256.tsv) cover the archived 53-expression set; the 48 reduced, report-linked captures are in `data/`.

**[COMPILED,SUBST]** Source-declaration dependency graph:

```text
Direct consumer value: DerivedCategory.isLeftDerivedFunctor₂CurriedTensor/10
  -> adapter compiled value: inferInstance/2
  -> specialized generic bridge/11
  -> generated bridge proof/11
  -> DerivedMonoidal derivedness/10
  -> generated helper/10
  -> bifunctor-counit proof/10
  -> argument 9: generic curriedTensor_hasLeftDerivedFunctor₂/10
  -> inferred Type source argument 6: Functor.comp/8
  -> Functor.comp.arg6.curriedTensor.arg2: canonical/19
```

**[COMPILED,SUBST]** The full edges are [Direct proof](data/r37-direct-proof-app.raw.zst), [adapter](data/r37-adapter-applied.raw.zst), [bridge](data/r37-bridge-app.raw.zst), [bridge proof](data/r37-bridge-proof-app.raw.zst), [D' proof](data/r37-dprime-proof-app.raw.zst), [helper](data/r37-helper-app.raw.zst), [bifunctor proof](data/r37-bifunctor-proof-app.raw.zst), [field](data/r37-field-app.raw.zst), and [source](data/r37-source-comp.raw.zst).

**[COMPILED,SUBST]** Provider-to-K-argument graph:

```text
generic bridge compiled with canonical K/19
  -> concrete field [C := K] [D := DerivedCategory] [MonoidalCategory K := canonical]
  -> curriedTensor K source uses the same canonical application

adapter Type/value compiled with shortcut K/8
  -> Direct inferred Type shortcut K/8
Direct expected Type elaborated with shortcut K/8

historical STM right D' target-provider replay -> shortcut K/8
  [UNKNOWN] no original Direct construction edge for this STM right source
```

**[REPLAY]** The last graph edge about STM is historical only. [STM source captures](../sdtr34/data/stm-source-left.raw.gz), [right](../sdtr34/data/stm-source-right.raw.gz), [historical log](../sdtr34/data/stm34.out), and [round-36 original-root lineage](../sdtr36/DAG-MANIFEST.md) keep the evidence classes separate.

**[RECONSTRUCTED]** The generic bridge module imports the canonical homotopy monoidal module and precedes the shortcut module in the import graph; the adapter module imports the shortcut. This is a source/import reconstruction of available candidates, not an original `[SYNTH]` trace. [Generic source](probes/GenericDerivedCategoryMonoidal.lean), [adapter source](probes/DerivedCategory.lean), [shortcut source](probes/HomotopyCategory.lean).

**[COMPILED]** No Kernel DefEq semantics, reducibility hint, or typeclass-search policy was edited. The worktree was removed after verifying its resolved path; the archive retains the full captures. [Patch](probes/r36-abbrev.patch), [status](STATUS.md).
