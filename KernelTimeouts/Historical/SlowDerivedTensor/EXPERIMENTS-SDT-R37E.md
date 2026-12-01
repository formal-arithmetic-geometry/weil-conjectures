# Round 37 E: curried instance controls

**[UNKNOWN]** Stage E requires both `F_L` and `F_R` to be established along the original Direct proof lineages before either one-factor substitution. The fresh compiled replay yields only canonical `F_C`; the Direct stored and inferred Types and the full original Root 540 lineage yield shortcut/shortcut K1, while the historical K2 `F_L/F_R` belongs to a separate STM equality probe. [Compiled source](sdtr37/data/r37-source-comp.raw.zst), [Direct stored Type](sdtr37/data/r37-direct-type.raw.zst), [Direct inferred Type](sdtr37/data/r37-direct-inferred-type.raw.zst), [round-36 Root 540 lineage](sdtr36/DAG-MANIFEST.md), [historical STM pair](sdtr34/data/stm-source-left.raw.gz), [right](sdtr34/data/stm-source-right.raw.gz).

**[UNKNOWN]** E1 (replace only the right source K instance by canonical) and E2 (replace only the left source K instance by shortcut) were not run as Round 37 controls: the referenced right and left sources are not a verified Direct pair. Running either would be a new STM counterfactual and would violate the plan's ban on using STM or an independently authored equality probe. No type-checking, structural equality, or Kernel DefEq control result is claimed. [Stage A provenance](EXPERIMENTS-SDT-R37A.md), [round-36 conditional-control decision](EXPERIMENTS-SDT-R36E.md).

**[REPLAY]** The only relevant prior comparison is historical: the STM raw `F_L/F_R` pair was Kernel DefEq `true`, while its argument-7 transport and `toDerivedMonoidal` subexpressions had different Expr hashes. This comparison is evidence about the historical pair, not a one-factor intervention. [Historical log](sdtr34/data/stm34.out), [left transport](sdtr34/data/stm-transport-left.raw.gz), [right transport](sdtr34/data/stm-transport-right.raw.gz).

## Stage E compared pairs

| Evidence | Pair | Use | Lossless capture |
|---|---|---|---|
| [REPLAY] | Historical STM `F_L/F_R` | Baseline only; no new substitution | [left](sdtr34/data/stm-source-left.raw.gz), [right](sdtr34/data/stm-source-right.raw.gz) |
| [RAW,COMPILED] | Direct stored/inferred Type | Actual original K1 baseline | [stored](sdtr37/data/r37-direct-type.raw.zst), [inferred](sdtr37/data/r37-direct-inferred-type.raw.zst) |
