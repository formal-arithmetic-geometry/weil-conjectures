# Round 37 D: curried pair verification

**[REPLAY]** The historical reference `F_L/F_R` is the round-34 STM source pair, not a pair extracted from the Direct proof. Both complete raw `Functor.comp/8` applications are [F_L](sdtr34/data/stm-source-left.raw.gz) and [F_R](sdtr34/data/stm-source-right.raw.gz). Their common `Functor.comp` universe spine is `[u+1, max (u+1) u', max (u+1) u', max (u+1) u', max (u+1) u', max (u+1) u']`; the recorded Expr hashes differ (`1349303915` versus `3170921700`). [Historical capture log](sdtr34/data/stm34.out).

**[COMPILED,SUBST]** The only Direct-proof `Functor.comp` source freshly verified in this round is `F_C`, from the concrete generic field Type. Its complete application, inferred and Kernel-checked type, and eight arguments are linked below. It has `curriedTensor K` at `Functor.comp.arg6` and canonical K at `Functor.comp.arg6.curriedTensor.arg2`. [Full source](sdtr37/data/r37-source-comp.raw.zst), [checked type](sdtr37/data/r37-source-checked-type.raw.zst), [K argument](sdtr37/data/r37-source-k.raw.zst), [probe log](sdtr37/data/probe.out).

| Evidence | `F_C` argument | Head | Lossless capture |
|---|---:|---|---|
| [SUBST] | 0 | `HomotopyCategory/5` | [arg 0](sdtr37/data/r37-source-arg-0.raw.zst) |
| [SUBST] | 1 | `instCategoryHomotopyCategory/5` | [arg 1](sdtr37/data/r37-source-arg-1.raw.zst) |
| [SUBST] | 2 | `Functor/4` target functor category | [arg 2](sdtr37/data/r37-source-arg-2.raw.zst) |
| [SUBST] | 3 | `Functor.category/4` | [arg 3](sdtr37/data/r37-source-arg-3.raw.zst) |
| [SUBST] | 4 | `Functor/4` target functor category | [arg 4](sdtr37/data/r37-source-arg-4.raw.zst) |
| [SUBST] | 5 | `Functor.category/4` | [arg 5](sdtr37/data/r37-source-arg-5.raw.zst) |
| [SUBST] | 6 | `curriedTensor K/3`, canonical K/19 | [arg 6](sdtr37/data/r37-source-arg-6.raw.zst) |
| [SUBST] | 7 | `Functor.obj/6` of D' transport | [arg 7](sdtr37/data/r37-source-arg-7.raw.zst) |

**[REPLAY]** For the historical STM pair, `Functor.comp.arg6.curriedTensor.arg2` is the exact K2 path: left canonical/19 and right shortcut/8. The historical capture also records different transport hashes at argument 7 (`1685275461` versus `3199664278`) and different `toDerivedMonoidal` hashes (`12101` versus `2816966171`), despite equal wrapper-beta `Qh` results. Therefore changing K alone cannot make the full raw pair structurally equal. [Left K](sdtr34/data/stm-k-left.raw.gz), [right K](sdtr34/data/stm-k-right.raw.gz), [left transport](sdtr34/data/stm-transport-left.raw.gz), [right transport](sdtr34/data/stm-transport-right.raw.gz), [left toDerivedMonoidal](sdtr34/data/stm-q-left.raw.gz), [right toDerivedMonoidal](sdtr34/data/stm-q-right.raw.gz), [log](sdtr34/data/stm34.out).

**[REPLAY]** The prior STM pair comparison returned Kernel DefEq `true` in 146 ms; the prior aligned comparisons of `F_C` to STM left and right returned structural `false/false` and Kernel DefEq `true/true`. The two STM sources were inferred from proof Types, but no separate `Kernel.check` of each historical source was recorded. [STM comparison](sdtr34/data/stm34.out), [aligned comparison](sdtr34/data/match34.out), [historical proof Types](sdtr34/data/stm-proof-type-left.raw.gz), [right proof Type](sdtr34/data/stm-proof-type-right.raw.gz).

**[UNKNOWN]** A complete eight-argument structural diff of historical `F_L/F_R` and type checking of both in their original aligned local context were not freshly run, because that would re-use the disallowed STM probe. The verified Direct proof contains only `F_C`, not an original `F_R`; therefore the requested Direct-provenance validation of the pair fails. [Direct compiled source](sdtr37/data/r37-source-comp.raw.zst), [Root 540 negative scan](sdtr36/DAG-MANIFEST.md).

## Stage D compared pairs

| Evidence | Pair | Result | Lossless capture |
|---|---|---|---|
| [REPLAY] | Historical STM `F_L/F_R` | Structural different; Kernel DefEq true in historical replay | [left](sdtr34/data/stm-source-left.raw.gz), [right](sdtr34/data/stm-source-right.raw.gz), [result](sdtr34/data/stm34.out) |
| [REPLAY] | Direct `F_C` / STM left | Structural false; Kernel DefEq true in aligned replay | [Direct](sdtr34/data/C-specialized-source.raw.gz), [left](sdtr34/data/C-aligned-stm-left.raw.gz), [result](sdtr34/data/match34.out) |
| [REPLAY] | Direct `F_C` / STM right | Structural false; Kernel DefEq true in aligned replay | [Direct](sdtr34/data/C-specialized-source.raw.gz), [right](sdtr34/data/C-aligned-stm-right.raw.gz), [result](sdtr34/data/match34.out) |
