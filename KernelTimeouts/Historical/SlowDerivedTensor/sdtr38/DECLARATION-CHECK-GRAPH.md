# Round 38 declaration-check graph

**[COMPILED, RECONSTRUCTED, KERNEL-CHECK]** Arrows show the compiled proof-value application chain reconstructed in Stage A; each box's actual Kernel check was traced in its defining module. Root ranges and complete trace links are in [Stage B](../EXPERIMENTS-SDT-R38B.md).

```mermaid
flowchart TD
  Field["Generic field: roots 14400-14532"]
  Bifunctor["Bifunctor counit: roots 9338-9894"]
  Helper["D' helper: roots 39462-39680"]
  Dprime["D' derivedness: roots 39681-39889"]
  Proof["Generated bridge proof: roots 18045-18690"]
  Bridge["Specialized bridge: roots 18691-19337"]
  Adapter["Adapter: roots 1692-2182"]
  Direct["Direct consumer: roots 1-556"]
  Field --> Bifunctor --> Helper --> Dprime --> Proof --> Bridge --> Adapter --> Direct
```

**[KERNEL-CHECK]** Each target module was compiled from its original source with Lake's generated module setup. The exact [generic module](probes/GenericDerivedMonoidal.lean), [bridge module](probes/SpecializedBridge.lean), [adapter module](probes/DerivedCategoryShortcut.lean), and [Direct module](probes/Direct.lean) preserve the direct-import graph. [Runner](probes/trace_decls.sh), [observer](probes/observer-r38.patch).

**[KERNEL-DEFEQ]** Earlier target checks have zero cross-source entries; the adapter value check first has them at root 2181. Adapter root 2182 and Direct root 556 return to shortcut/shortcut. [Adapter scan](data/adapter-scan.json), [Direct scan](data/direct-scan.json).
