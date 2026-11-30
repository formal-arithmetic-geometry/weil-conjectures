# Expression provenance, live

Evidence labels: [Direct raw inspection], [Actual Kernel event], [Compiled declaration audit], [Independent replay], [Inference], [Unknown].

| Side | Boundary and role | Exact expression reference | Transfer | Next role |
| --- | --- | --- | --- | --- |
| Stored | Direct declaration type, outer `IsLeftDerivedFunctor₂/21`, argument 11 nested source tensor | `round17-stored.raw.gz`; indexed in `round17.out` | [Direct raw inspection] elaborated declaration, before reduction | `curriedTensor K` argument 2, shortcut/8 |
| Checked | Kernel-inferred proof type, same outer and tensor roles | `round17-inferred.raw.gz`; indexed in `round17.out` | [Direct raw inspection] Kernel inference after `Kernel.check` | `curriedTensor K` argument 2, shortcut/8 |
| Stored | Raw μ argument 2 | `round17-stored.raw.gz` | [Direct raw inspection] already inserted at elaboration | shortcut/8 |
| Checked | Raw μ argument 2 | `round17-inferred.raw.gz` | [Direct raw inspection] already in inferred proof type | shortcut/8 |

| First paired application | Checked | Stored | Status |
| --- | --- | --- | --- |
| Raw source `curriedTensor K` argument 2 | shortcut/8, levels `[u + 1, max (max u' (u + 1)) u]` | shortcut/8, levels `[u + 1, max (u + 1) u']` | [Direct raw inspection] first K1 witness at initial boundary; support-argument audit pending |
| First K2 pair in Direct | [Unknown] | [Unknown] | No verified primary-root pair |

[Direct raw inspection, round 18] The shortcut/8 actual arguments 0, 1, 2, 4, 5, 6 and 7 are structurally identical across the two sides. Argument 3, the formal `[HasColimitsOfSize.{0,0} A]` support, is stored `CategoryTheory.Sheaf.instHasColimitsOfSize/7` and checked `DerivedCategory.instHasColimitsOfSize_weilConjectures/4`. Complete expressions and the eight instantiated formal domain heads are in `round18.out`. The stored tensor K argument equals its μ K argument structurally, as does the checked pair. The paired shortcuts' universes and instantiated formal domain expressions differ syntactically. The point of argument insertion is in the elaborated direct declaration/proof type, before explicit DefEq; the source search event remains unknown.

[Compiled declaration audit, prior rounds] The generic/target bridge stores canonical applications independently of the canonical application in the shortcut's compiled body. The current direct raw types display neither canonical nor D'. [Unknown] Neither canonical origin is mapped into a direct-root source tensor yet. The prior direct call-48 projection exposes `_aux_1`; a targeted full capture and argument substitution are pending.

[Source audit, round 18] The specialized derived-category module declares a local `HasColimitsOfSize.{0,0} C` instance via `hasColimitsOfSizeShrink C` before `isLeftDerivedFunctor₂CurriedTensor`. [Inference] This is a plausible source for the checked-side `DerivedCategory.instHasColimitsOfSize_weilConjectures` argument, but the exact instance-search event and compiled application substitution have not been captured. The stored-side Sheaf provider is already in the direct declaration type. No Kernel reduction is needed to create this raw difference.

[Actual Kernel event, prior direct control] Direct root 1085 call 48 projects `tensorObj` to `_aux_1`; call 49 compares the auxiliary applications. Call 52 compares the same `DerivedCategory.hasDerivedMonoidalCategory` head on both sides. These records are head/parent/operation evidence; complete matched argument expressions and a transfer from raw shortcut argument 3 remain [Unknown]. This root ID belongs only to the prior direct-control run.
