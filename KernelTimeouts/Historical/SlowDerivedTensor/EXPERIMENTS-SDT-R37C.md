# Round 37 C: first K head divergence

**[COMPILED]** MC-K-canonical is `HomotopyCategory.MonoidalCategory.instMonoidalCategory/19`, with complete level and support arguments preserved in the [concrete field argument](sdtr37/data/r37-field-arg-4.raw.zst). Its own [compiled Type](sdtr37/data/r37-canonical-type.raw.zst) has 19 binders and its [compiled value](sdtr37/data/r37-canonical-value.raw.zst) constructs the monoidal instance. The first concrete canonical application on the verified Direct proof path is already in the separately compiled generic bridge [Type](sdtr37/data/r37-bridge-type.raw.zst) and [value](sdtr37/data/r37-bridge-value.raw.zst); beta replay carries it through [bridge application](sdtr37/data/r37-bridge-app.raw.zst) into field argument 4. [Fresh replay log](sdtr37/data/probe.out).

**[RAW,COMPILED]** MC-K-shortcut is `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures/8`. Its complete application is present in the Direct stored Type at `root.body` repeated ten times, then `.arg11.arg5.arg2`; the inferred Type has the same head with different support/universe arguments. The adapter Type/value separately fix shortcut applications. [Stored K](sdtr37/data/r37-direct-stored-K.raw.zst), [inferred K](sdtr37/data/r37-direct-inferred-K.raw.zst), [adapter Type K](sdtr37/data/r37-adapter-type-K.raw.zst), [adapter value K](sdtr37/data/r37-adapter-value-K.raw.zst), [path log](sdtr37/data/probe.out).

**[COMPILED]** The shortcut's [compiled Type](sdtr37/data/r37-shortcut-type.raw.zst) has eight binders. Its [compiled value](sdtr37/data/r37-shortcut-value.raw.zst) contains a local graded `HasTensor` witness, `inferInstance` terms, generated proof constants, and a nested canonical provider call. The [shortcut source](sdtr37/probes/HomotopyCategory.lean) has the two `inferInstance` commands. A canonical call within the shortcut body does not change the outer shortcut application's declaration head.

**[RECONSTRUCTED]** The generic bridge is compiled in the FromJoel derived-category monoidal module, which imports the FromJoel homotopy monoidal module; its import chain does not register the later shortcut declaration. The adapter is compiled in the shortcut derived-category module, which imports the shortcut homotopy module. This explains the different elaborated declaration heads as distinct compilation contexts. The actual historical typeclass search trace, candidate priorities, and chosen-candidate event were not captured; the selection mechanism beyond compiled results remains reconstructed. [Generic source](sdtr37/probes/GenericDerivedCategoryMonoidal.lean), [adapter source](sdtr37/probes/DerivedCategory.lean), [shortcut source](sdtr37/probes/HomotopyCategory.lean), [bridge](sdtr37/data/r37-bridge-type.raw.zst), [adapter](sdtr37/data/r37-adapter-type.raw.zst).

**[SUBST]** The generic field's local `[MonoidalCategory C]` binder becomes the previously fixed canonical application by applying the compiled proof declarations. This is beta substitution, not a fresh Kernel instance search. [Field Type](sdtr37/data/r37-field-type.raw.zst), [field application](sdtr37/data/r37-field-app.raw.zst), [argument 4](sdtr37/data/r37-field-arg-4.raw.zst), [probe source](sdtr37/probes/Probe37.lean).

**[UNKNOWN]** There is no last agreement and first K2 divergence along a single verified Direct compared-operand lineage: the Direct root is shortcut/shortcut, and the canonical field path is a compiled proof-value replay. The first cross-path K2 comparison is between independently compiled expressions, not a witnessed reduction event. [Root lineage](sdtr36/DAG-MANIFEST.md), [stored K](sdtr37/data/r37-direct-stored-K.raw.zst), [field K](sdtr37/data/r37-source-k.raw.zst).

```text
[COMPILED] generic bridge Type/value: canonical/19
    -> [SUBST] compiled proof applications -> field argument 4: canonical/19

[COMPILED] adapter Type/value: shortcut/8
    -> [RAW] Direct stored Type: shortcut/8
    -> [COMPILED] Direct inferred Type: shortcut/8

[UNKNOWN] no original Direct expression-transfer edge pairs these branches as K2 operands
```

## Stage C compared pairs

| Evidence | Pair | Finding | Lossless capture |
|---|---|---|---|
| [COMPILED] | Bridge canonical / adapter shortcut | Different compiled declaration contexts | [bridge](sdtr37/data/r37-bridge-type.raw.zst), [adapter](sdtr37/data/r37-adapter-type.raw.zst) |
| [RAW,COMPILED] | Direct stored/inferred K | Same shortcut head, K1 support difference | [stored](sdtr37/data/r37-direct-stored-K.raw.zst), [inferred](sdtr37/data/r37-direct-inferred-K.raw.zst) |
| [SUBST] | Bridge K / concrete field K | Canonical retained through application | [bridge](sdtr37/data/r37-bridge-value.raw.zst), [field](sdtr37/data/r37-field-arg-4.raw.zst) |
