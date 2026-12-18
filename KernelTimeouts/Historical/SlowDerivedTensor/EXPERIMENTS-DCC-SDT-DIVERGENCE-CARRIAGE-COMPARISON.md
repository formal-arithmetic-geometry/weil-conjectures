# DCC and SDT: divergence carriage comparison

The two experiments use pinned source and fresh consumer `.olean` files, stop at the first fully applied six-argument `Quot.lift`, and preserve distinct boundary mechanisms. See `../DerivedCompletionCone/EXPERIMENTS-DCC-DIVERGENCE-CARRIAGE-TO-QUOT-LIFT.md` and `EXPERIMENTS-SDT-DIVERGENCE-CARRIAGE-TO-QUOT-LIFT.md` for full per-lane evidence.

| Question | DCC | SDT M0 | SDT full Tensor |
| --- | --- | --- | --- |
| Initial mismatch | `_proof_1`/`hasSheafify...` at 589988; `_proof_3`/ModuleCat provider at 607907 | `IsRightCancelAdd...`/`_proof_2` at object-field 69 | Same earlier SDT family, but `_proof_2` absent on selected first-lift route |
| Boundary and map path | `tensorLeft` 35 -> nested `Functor.mk.map` 589656 | `Functor.uncurry.obj` 40 -> `Functor.mk.map` 56065 | `Functor.uncurry.obj` 93 -> `Functor.mk.map` 56093 |
| Lift suffix | `Functor.map` 1766346 -> `NatTrans.app` 1766459 -> `.proj` 1766460 -> lift 1766461 | 224336 -> 224449 -> 224450 -> 224451 | 224474 -> 224590 -> 224591 -> 224592 |
| Value-side occurrence | Exact DCC proof-family subexpressions in lifting lambda and respect proof; implicit parameters of argument 5 also differ | Right `_proof_2` in lifting lambda and respect proof, but source edge to event 69 unresolved | No divergent `_proof_2` occurrence |
| Type carriage | Type-valued arguments 0/2; dependent Types of 1/3/4/5 | Type-valued 0/2; dependent Types of 1/3/4; absent from 5 | No `_proof_2` Type occurrence |
| Route influence | No valid proof-only counterfactual isolates it | Prior cold alignment is at another site; no first-lift counterfactual | Same limit |
| Whiskers | 58 left/47 right, all map siblings | 28 left/32 right, all map siblings | 33 left/32 right, all map siblings |
| Fresh replay | Byte-identical first-lift argument streams | Byte-identical | Byte-identical |
| Provenance verdict | Map-branch carriage observed at actual arguments, with some reduction-origin edges still missing | Exact occurrence at first lift; initial-to-map carriage unresolved | No `_proof_2` carriage to first lift |

In each lane the exact `NatTrans.app` receiver is a side-specific `Functor.map` term, and the following `NatTrans.proj` is field 0 of a recorded `CategoryTheory.NatTrans` projection on a distinct serialized `Functor.map` major. Its lazy reduction reaches `Quot.liftOn` and then the first lift. The receiver hashes and full-expression SHA-256 are in each lane's `dcar/*-nattrans-identity.tsv`; full before/after terms are in the archive.

The published event JSONL files are compact indexes because the full selected terms exceed the 5 MB per-file publication limit. Full terms, inferred Types, local contexts, and reduction snapshots are retained under `dcar-archive/`, with checksums in both case `dcar/CAPTURE-SHA256.tsv` files. The observer did not establish complete subterm origin for all intermediate beta, zeta, and iota reductions. Therefore neither lane has a valid intervention proving necessity or a quantified proof-irrelevance route effect. No conclusion here concerns `Quot.lift` implementation, `map_comp` internals, or quotient bodies.
