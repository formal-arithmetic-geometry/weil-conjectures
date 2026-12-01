# Removing the shortcut `MonoidalCategory` instances (partial, stopped on request)

Setup: direct `curriedTensor` consumer, sorry-free root (master `22d4af49a07`) with `IsLeftDerivedFunctor₂` restored to `abbrev`, Lean v4.35.0.
- H: the `MonoidalCategory` shortcut on `HomotopyCategory (Sheaf X.smallEtaleTopology A) (ComplexShape.up ℤ)`.
- D: the `MonoidalCategory` shortcut on `DerivedCategory (Sheaf X.smallEtaleTopology A)`.

Local level (`attribute [-instance]` in the probe only), default limits [direct measurement]:

| Removed | Result |
|---|---|
| none (baseline) | elaborates; kernel type checking 58.5 s; explicit DefEq `true`, 8,090,168 recursive calls |
| H | fails: `failed to synthesize MonoidalCategory (HomotopyCategory …)`, synthInstance timeout at 20,000 heartbeats (each search about 4 s) |
| D | fails: `failed to synthesize MonoidalCategory (DerivedCategory …)`, same timeout |
| H and D | fails on `MonoidalCategory (DerivedCategory …)`, same timeout |

Without the shortcuts, instance search does not find the canonical instances within the default budget. So the kernel question does not arise at default limits.

Two follow-ups were started but stopped unfinished at Nailin's request (Zulip #4398: keep both shortcuts):
- retries with unbounded synthesis;
- the source-level removal.

Probe sources and outputs are in `sdtrms/`: `Direct-<cell>.lean` and `direct-<cell>.out`. Cell `both` is the baseline with both shortcuts present; `neither` has both removed.
