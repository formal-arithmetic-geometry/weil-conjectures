# Round 34 A: Original direct type-checking inputs

Evidence labels: **[S]** pinned source; **[R]** raw stored or inferred `Expr`; **[M]** actual source elaboration trace; **[K]** Kernel replay; **[G]** missing observation. The [compared-pair appendix](sdtr34/COMPARED-PAIRS.md) lists every captured pair and its lossless operands.

## Direct declaration and boundary

**[S]** The exact direct source is [Direct.lean](sdtr34/probes/Direct.lean), SHA-256 `941730067661777abf9b433a8f657a0964c4dc8c45d5a6a985653378f2113d09`. It compiled on pinned `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3` with Lean v4.35.0 and both shortcut monoidal instances. Its target is explicitly `curriedTensor (DerivedCategory (Sheaf X.smallEtaleTopology A))`; its value is `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor (Sheaf X.smallEtaleTopology A)`. The target has no `derivedTensor` wrapper. [Compilation record](sdtr34/STATUS.md).

**[R]** The complete unchanged declaration `ConstantInfo.type` is [A-expected](sdtr34/data/A-expected.raw.gz); the actual elaborated proof value is [A-proof](sdtr34/data/A-proof.raw.gz). Fresh [Meta.inferType](sdtr34/data/A-meta-inferred.raw.gz) and [Kernel.check](sdtr34/data/A-kernel-inferred.raw.gz) return structurally identical Types, distinct from the stored expected Type. The root hashes are expected `2598789972`, inferred `2428420326`, proof `844185037`; these match the prior indexed direct root. [Probe log](sdtr34/data/probe34.out).

**[R]** The ten binder domains are structurally identical on both sides, including binder information. The domains, names and binder kinds are saved individually as `A-binder-{0..9}-{expected,inferred}.raw.gz` and indexed in the [appendix](sdtr34/COMPARED-PAIRS.md). In order they are `A : Type u'`, `Category A`, `Abelian A`, `IsGrothendieckAbelian A`, `MonoidalCategory A`, `MonoidalPreadditive A`, `SymmetricCategory A`, `X : Scheme`, `MonoidalClosed A`, and `Abelian.HasFunctorialFlatResolution A`. [Probe log](sdtr34/data/probe34.out).

**[R]** The result on each side is a complete `CategoryTheory.Functor.IsLeftDerivedFunctor₂/21` application. The expected universe vector begins with five copies of `max (u + 1) u'`; the inferred vector begins with five copies of `max (max (max u' (u + 1)) u) (u + 1)`. All ten universe levels and all 21 unmodified arguments are in [expected body](sdtr34/data/A-body-expected.raw.gz) and [inferred body](sdtr34/data/A-body-inferred.raw.gz). [Probe log](sdtr34/data/probe34.out).

**[R]** The argument inventory below records the exact position and structural result. Every row is backed by `sdtr34/data/A-arg-N-{expected,inferred}.raw.gz`; the [appendix](sdtr34/COMPARED-PAIRS.md) links both full expressions for every row.

| Arguments | Role | Structural result |
| --- | --- | --- |
| [R] 0-1 | two K source categories | unequal |
| [R] 2-4 | three D target categories | equal |
| [R] 5-6 | two K category instances | unequal |
| [R] 7-9 | three D category instances | unequal |
| [R] 10 | `curriedTensor D` | unequal |
| [R] 11 | source `Functor.obj` containing `curriedTensor K` | unequal |
| [R] 12-13 | two `Qh` applications | unequal |
| [R] 14 | `Functor.LaxMonoidal.μNatTrans Qh` | unequal |
| [R] 15-16 | two `quasiIso` applications | unequal |
| [R] 17-18 | two localization instances | unequal |
| [R] 19-20 | two `ContainsIdentities` instances | unequal |

## Provider occurrences

**[R]** Each complete Type contains two `curriedTensor/3` occurrences: ordinal 0 is the target D tensor at proposition argument 10, whose argument 2 is MC-D; ordinal 1 is the source K tensor inside proposition argument 11, whose argument 2 is MC-K-shortcut. Each also contains one `μNatTrans/8` at proposition argument 14; its K instance is argument 2 and target MC-D is argument 5. The complete application pairs are [target tensor](sdtr34/data/A-tensor-0-inferred.raw.gz), [source tensor](sdtr34/data/A-tensor-1-inferred.raw.gz), [μ](sdtr34/data/A-mu-0-inferred.raw.gz), [MC-D](sdtr34/data/A-mcd-0-inferred.raw.gz), and [K shortcut](sdtr34/data/A-k-shortcut-0-inferred.raw.gz), with expected counterparts indexed in the [appendix](sdtr34/COMPARED-PAIRS.md). [Probe log](sdtr34/data/probe34.out).

**[R]** The raw occurrence counts on both sides are MC-D `2`, MC-K-shortcut `2`, MC-K-canonical `0`, exact D' `0`, MC-D' `0`, and `toDerivedMonoidal` `0`. MC-D and K applications are fully elaborated providers, not instance metavariables. The matching K shortcut applications differ in their colimit-support argument 3: inferred selects `DerivedCategory.instHasColimitsOfSize_weilConjectures`, expected selects `CategoryTheory.Sheaf.instHasColimitsOfSize`; seven other actual K arguments match structurally. [Occurrence log](sdtr34/data/probe34.out), [K raw pair](sdtr34/data/A-k-shortcut-0-inferred.raw.gz), [prior argument audit](sdtbs/data/round18.out).

**[M]** In the actual traced declaration elaboration, two outer source-level comparisons begin at decompressed trace lines `14519` and `38254`; each compares the pretty-printed direct `IsLeftDerivedFunctor₂` propositions and unfolds that head at lines `14528` and `38263`. This is a Meta trace, separate from the explicit Kernel replay. [Full trace](sdtr34/data/meta-trace.out.gz).

**[K]** A fresh `Kernel.check` succeeded in 3 ms; explicit `Kernel.isDefEq` of the checked and stored Types returned `true` in 87,444 ms. The existing indexed replay of these same three expression hashes recorded 8,090,168 recursive Kernel calls; its root ID is not reused as a Meta event ID. [Fresh replay](sdtr34/data/kernel34.out), [prior indexed root](sdtbs/data/direct-index.err).

**[G]** The built-in Meta trace prints operands and nested calls but does not serialize the exact `ensureHasType` stack frame, local-instance array, or complete metavariable assignment map at entry. The stored and inferred raw Types are post-elaboration `Expr`s; the two pretty-printed source comparisons cannot be promoted to a lossless pre-check mvar-state capture. The gap is the entry to `Term.ensureHasType`, before its `isDefEq (inferType e) expectedType` call. [Trace](sdtr34/data/meta-trace.out.gz), [Lean source audit in provenance](sdtr34/PROVENANCE.md).
