# Round 2: outer head and projection controls

`Round2.lean` imports only `Init`. Stock Lean 4.33.1 accepts AP, DP, AI, DI and the aligned control. `#print axioms` reports no axioms. The discrepancy is manually supplied as `mc proofA` versus `mc proofB`; it is calibration, not proof abstraction. The two elaborated provider applications are structurally different and definitionally equal. All four variants use the same provider pair, object argument and dependent `Tag` result.

```lean
abbrev leftAP [m : MC Nat] (K : Nat) : F Nat := (family m).atObj K
def leftDP [m : MC Nat] (K : Nat) : F Nat := (family m).atObj K

def demoAP (K : Nat) : Tag (@leftAP (mc proofA) K) :=
  pack (@leftAP (mc proofB) K)
def demoDP (K : Nat) : Tag (@leftDP (mc proofA) K) :=
  pack (@leftDP (mc proofB) K)
```

AI and DI substitute the actual selected `F` constructor fields for `(family m).atObj K`; their bodies are literally matched, as are AP and DP's. The selected map has type `(x y : Nat) → Tag (obj x)`.

| Stock kernel isolated comparison | HB, inclusive |
| --- | ---: |
| `mc proofA` versus `mc proofB` | 47 |
| AP/DP selected indices at `K = 7` | 245 / 16 |
| AI/DI selected indices at `K = 7` | 168 / 16 |
| Stored definition final conversion, AP/DP | 266 / 38 |
| Stored definition final conversion, AI/DI | 189 / 38 |
| Stored definition final conversion, aligned AP | 4 |
| AP repeat in a new checker | 245 |

The final-conversion rows use `Kernel.check` to infer the stored value's type, then a fresh `Kernel.isDefEq` on that type and the declared type. They are **isolated probe HB**, not the original declaration-check HB. Probe elapsed nanoseconds are recorded by `harness/Probe2.lean` separately from Lean elaboration. The repeat is another cold checker, so it is not a cache-warm measurement.

The observer trace of the actual AP declaration comparison has `leftAP` at 144 inclusive observer HB, then `F.mk`, then the `obj` and `map` fields. The corresponding DP child costs 26 observer HB and compares `mc proofB` with `mc proofA`; proof irrelevance resolves the differing proof argument. For AI, the `F.mk` branch is still visited, so removing the family projection saves work but does not remove the abbreviation effect. DI takes the same argument route as DP. AP's projection therefore adds cost (266 versus 189 stock probe HB), while the head change supplies the larger AP/DP separation. Observer inclusive child costs are not added to stock probe costs.

Question for Nailin: is the `F.mk` field selection the intended small boundary? I proceed with it because the actual parent/child route and the matched controls establish the decision change. The next step is replacing the manual proof pair with ordinary synthesis and value-side abstraction.
