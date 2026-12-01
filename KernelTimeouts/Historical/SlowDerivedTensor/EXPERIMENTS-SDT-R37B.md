# Round 37 B: target provider to K argument

**[COMPILED,SUBST]** The verified Direct proof lineage applies `Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂/10`. Its arguments 0-3 are `K`, `D`, `Category K`, `Category D`; argument 4 is MC-K-canonical/19; argument 5 is `Qh`; argument 6 is `quasiIso`; argument 7 is the localization instance; argument 8 is `ContainsIdentities`; argument 9 is `DerivedCategory.hasDerivedMonoidalCategory/10`. The complete application is [field](sdtr37/data/r37-field-app.raw.zst), with [Type](sdtr37/data/r37-field-type.raw.zst) and [value declaration](sdtr37/data/r37-field-value.raw.zst).

| Evidence | Argument | Head | Lossless capture |
|---|---:|---|---|
| [SUBST] | 0 | `HomotopyCategory/5` | [arg 0](sdtr37/data/r37-field-arg-0.raw.zst) |
| [SUBST] | 1 | `DerivedCategory/4` | [arg 1](sdtr37/data/r37-field-arg-1.raw.zst) |
| [SUBST] | 2 | `instCategoryHomotopyCategory/5` | [arg 2](sdtr37/data/r37-field-arg-2.raw.zst) |
| [SUBST] | 3 | `instCategoryDerivedCategory/4` | [arg 3](sdtr37/data/r37-field-arg-3.raw.zst) |
| [SUBST] | 4 | MC-K-canonical/19 | [arg 4](sdtr37/data/r37-field-arg-4.raw.zst) |
| [SUBST] | 5 | `DerivedCategory.Qh/4` | [arg 5](sdtr37/data/r37-field-arg-5.raw.zst) |
| [SUBST] | 6 | `HomotopyCategory.quasiIso/6` | [arg 6](sdtr37/data/r37-field-arg-6.raw.zst) |
| [SUBST] | 7 | localization instance/4 | [arg 7](sdtr37/data/r37-field-arg-7.raw.zst) |
| [SUBST] | 8 | `ContainsIdentities/4` | [arg 8](sdtr37/data/r37-field-arg-8.raw.zst) |
| [SUBST] | 9 | `DerivedCategory.hasDerivedMonoidalCategory/10` | [arg 9](sdtr37/data/r37-field-arg-9.raw.zst) |

**[COMPILED,SUBST]** The field declaration's source expression uses its local `[MonoidalCategory C]` binder. The concrete application substitutes the already compiled canonical K expression at argument 4; the resulting source is [Functor.comp](sdtr37/data/r37-source-comp.raw.zst) with [curriedTensor K](sdtr37/data/r37-source-arg-6.raw.zst) at `arg6` and the [D' transport](sdtr37/data/r37-source-arg-7.raw.zst) at `arg7`. Its target category argument is `D`, while `D'` occurs in the `whiskeringRight`/`toDerivedMonoidal` representation. [Field declaration Type](sdtr37/data/r37-field-type.raw.zst), [target provider Type](sdtr37/data/r37-target-type.raw.zst), [target provider value](sdtr37/data/r37-target-value.raw.zst).

**[COMPILED]** The Direct expected Type's `MC-D` is the shortcut `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory/10`. Its compiled `inferInstance` value selects the specialized `DerivedCategory.instMonoidalCategory/11`; that specialized value contains a canonical K application and its tensor auxiliary delegates to `DerivedMonoidal.tensorObjAux`. This is the actual target-provider route for the Direct Type, while the generic `DerivedMonoidal.instMonoidalCategory/10` is a separate provider declaration. [MC-D Type](sdtr34/data/B-mcd-type.raw.gz), [MC-D value](sdtr34/data/B-mcd-value.raw.gz), [specialized value](sdtr34/data/B-specialized-value.raw.gz), [tensor auxiliary](sdtr34/data/B-specialized-aux1-value.raw.gz), [generic D' provider](sdtr34/data/B-dprime-provider-value.raw.gz).

**[REPLAY]** The historical STM left source came through the specialized `DerivedCategory.instMonoidalCategory._aux_1/11` target tensor field; its right source came through the generic `DerivedMonoidal.tensorObjAux/10` target tensor field. Those are the target-provider paths of the separate equality probe, as recorded in [STM field log](sdtr34/data/stm34.out), [left field](sdtr34/data/stm-field-left.raw.gz), and [right field](sdtr34/data/stm-field-right.raw.gz). They are not two verified Direct proof lineages.

**[RECONSTRUCTED]** The difference between `D` and `D'` in the historical equality probe selected different target representations, but the verified Direct field's target category is `D` and its K argument is already canonical in the bridge path. The Direct stored Type and adapter instead contain shortcut K. Thus a D-versus-D' target-provider cause for a K2 pair in the original Direct conversion is unsupported. [Direct field](sdtr37/data/r37-field-app.raw.zst), [stored K](sdtr37/data/r37-direct-stored-K.raw.zst), [adapter K](sdtr37/data/r37-adapter-type-K.raw.zst).

## Stage B compared pairs

| Evidence | Pair | Finding | Lossless capture |
|---|---|---|---|
| [REPLAY] | Historical target tensor fields | Specialized D auxiliary / generic D' auxiliary | [left](sdtr34/data/stm-field-left.raw.gz), [right](sdtr34/data/stm-field-right.raw.gz) |
| [COMPILED] | Direct MC-D wrapper / generic D' provider | Distinct compiled target providers; only the first is selected in the Direct expected Type | [MC-D value](sdtr34/data/B-mcd-value.raw.gz), [D' value](sdtr34/data/B-dprime-provider-value.raw.gz) |
| [COMPILED] | Direct field K / direct stored K | Canonical / shortcut in different construction paths | [field](sdtr37/data/r37-field-arg-4.raw.zst), [stored](sdtr37/data/r37-direct-stored-K.raw.zst) |
