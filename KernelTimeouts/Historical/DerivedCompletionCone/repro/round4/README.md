# Round 4: inline group, zero, law and map

`Round4.lean` imports only `Init` and is accepted by stock Lean 4.33.1. `#print axioms` reports only core `Quot.sound` through function extensionality; no custom axiom or unchecked declaration is used. `paEval.homGroup X Y` has an **inline `G` structure literal**. The endpoint pair comes naturally from `CH.X` with the abstracted P1 proof in its `ZM` argument. The receiver `paEval` is fixed. `instPABuild` supplies the endpoint construction, while `paEval` supplies the measured group.

| Step | Stock isolated final-conversion HB, inclusive | Live observer child |
| --- | ---: | --- |
| 4a whole group | 1,537 | `PA.homGroup → G.mk`, 631 → 601 observer HB |
| 4b `.zero` | 1,469 | `G.zero → PA.homGroup → G.mk` |
| 4c original `ZM.zero` equality | 400 | `pointwise` regular head closes early |
| 4c evaluated-group zero equality | 1,596 | `Eq → G.zero → PA.homGroup → G.mk` |
| 4d proof-bearing `Frag` | 1,561 | `Frag.mk`, including its law proof type |
| 4e `innerF.map` | 1,753 | `InnerF.map → Frag.mk → G.zero → G.mk` |

The `.zero` comparison still reaches the complete inline group constructor. The `Frag` proof is compared by proof irrelevance only after its statement is checked for definitional equality. The original `ZM.zero` equality is retained as a negative control: `instPABuild.homGroup` uses the named ordinary `pointwise` definition, which closes by endpoint arguments before its laws. This is the same regular-head decision seen in Round 2's DP case. The reported stock HB are fresh-checker `Kernel.isDefEq` probes of stored inferred and declared types, not declaration-check HB. Observer child costs are inclusive; they are not summed with their parents.

## Scaling

`Scale.lean` imports only `Init` and is accepted by the stock kernel. It compares a fixed inline group receiver at structurally different but definitionally equal, hand-made endpoints. `G4`, `G8` and `G12` extend the previous law record, with distinct `Fin n` parameters in the added law statements. This is a **separate calibration** from natural proof abstraction.

| Explicit law fields | 2 | 4 | 8 | 12 |
| --- | ---: | ---: | ---: | ---: |
| Stock isolated group-pair HB | 1,205 | 2,136 | 4,260 | 6,439 |

For the two-law group, one transparent transported wrapper costs 2,846 HB and two nested wrappers cost 3,468 HB. The increments over zero and one wrapper are 1,641 and 622 HB. Growth over 2/4/8/12 laws is roughly linear in this construction. The transport measurements do not support a multiplicative claim; they show additional work with a smaller second increment. Left/left starts at 17 HB in the cold harness run, right/right is 1 HB, and repeating the original two-law pair in a fresh checker remains 1,205 HB. The first left/left includes one-time checker startup; it is not a same-checker warm control.

Question for Nailin: should more algebraic transport layers be added? I choose to stop at two measured layers because the requested trend is already visible without a timeout, and proceed to the integrated outer object field.
