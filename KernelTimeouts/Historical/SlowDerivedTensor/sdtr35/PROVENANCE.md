# Round 35 provenance and evidence ledger

## Evidence labels

| Label | Meaning | Primary artifact |
|---|---|---|
| [S35] | Pinned source, toolchain and isolated build | [Direct source](data/Direct.lean), [replay source](data/Kernel35.lean), [observer source](data/type_checker.cpp) |
| [K35] | Event emitted during the actual explicit Kernel type conversion, root 540 | [lossless DAG](DAG-MANIFEST.md), [parented JSON stream](DAG-MANIFEST.md) |
| [L35] | Exhaustive nested-expression scan within specified root-540 event classes | [lineage capture](data/lineage-final.raw.gz), [DAG](DAG-MANIFEST.md) |
| [R34] | Round 34 initial raw expression or aligned operand | [Round 34 captures](../sdtr34/) |
| [V34] | Round 34 compiled proof-value replay, distinct from actual conversion | [Round 34 C](../EXPERIMENTS-SDT-R34C.md) |
| [G] | Explicit boundary or unclosed transfer edge | [execution map](../EXPERIMENTS-SDT-R35D.md) |

## Reproduction and controls

**[S35]** The direct source is the round-34 direct consumer, SHA-256 `941730067661777abf9b433a8f657a0964c4dc8c45d5a6a985653378f2113d09`, on Weil revision `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3`, Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean v4.35.0. Both shortcut MonoidalCategory instances remain. The only source overlay restores `IsLeftDerivedFunctor₂` to `abbrev`. [Direct source](data/Direct.lean), [overlay diff](data/overlay.diff), [overlaid file](data/LeftDerivedTwo.lean), [Round 34 setup](../EXPERIMENTS-SDT-R34A.md).

**[S35,K35]** The three root hashes match round 34 exactly: stored `2598789972`, inferred `2428420326`, proof `844185037`. `Kernel.check` succeeds. The plain conversion is `true` in 66,914 ms and 8,090,168 calls; the full JSON observer returns `true` in 153,606 ms; the final structural observer returns `true` in 224,884 ms with the same hashes and calls. The differing elapsed times are observer overhead. [Plain](data/root-counter.out), [JSON](data/root-trace.out), [structural](data/dag-final-replay.out).

**[K35]** The JSON event stream has 21,937,593 events and explicit coverage `8,090,168 / 8,090,168` traced calls; the DAG has entry/exit parity and its final `S` record reports the same call count. [Manifest](DAG-MANIFEST.md).

**[R34]** With both shortcuts present, the historical baseline kernel type check was 58.5 s and 8,090,168 calls. Removing either shortcut made synthesis fail at the default 20,000-heartbeat limit, so those removals are controls, not the fixed cell. [RMS](../EXPERIMENTS-SDT-RMS.md).

**[R34]** In a separate outer-definition control, regular `@[reducible] def` plus a finished provider converted in 2 ms, while the historical abbreviation cell took 57,688 ms. That control does not change this direct root. [R34X](../EXPERIMENTS-SDT-R34X.md), [SF](../EXPERIMENTS-SDT-SF.md).

## Boundary and trace interpretation

**[K35]** `E`/`X` records are actual recursive comparison entry/exit; `R` comparison-level reduction, `I` inner reducer before/after, `T` actual `infer_type_core` return, `C` delta eligibility check, `H` fetched reducibility hint and `M` comparison mode. Nodes encode exact Lean expression constructors, universes, binder information, literals and projection structure names. [Schema](DAG-MANIFEST.md), [observer source](data/type_checker.cpp).

**[L35,G]** The bounded negative for D', generic auxiliaries and the generic derivedness field is based on scanning all recorded operand, reduction and actual inferred-type expressions, including nested lambda bodies and application arguments. Compiled declaration values are a separate evidence class. [Lineage](data/lineage-final.raw.gz), [Round 34 B/C](../EXPERIMENTS-SDT-R34B.md).

**[G]** The observer does not record elaborator search decisions or invent inferred types for expressions that the Kernel never infers. The source elaboration result, proof check and explicit type conversion are reported as separate operations. [Replay source](data/Kernel35.lean).
