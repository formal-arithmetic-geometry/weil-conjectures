# Slow Derived Tensor: STM source-instance replay on the sorry-free root

## Evidence and scope

**[A]** is the current-master abbreviation replay in
[`sdtstm2/abbrev.out`](sdtstm2/abbrev.out) and
[`sdtstm2/abbrev-counters.txt`](sdtstm2/abbrev-counters.txt).
**[D]** is the regular `@[reducible] def` replay in
[`sdtstm2/regular.out`](sdtstm2/regular.out) and
[`sdtstm2/regular-counters.txt`](sdtstm2/regular-counters.txt).
**[P]** is the exact probe in [`sdtstm2/probe.lean`](sdtstm2/probe.lean).
**[H]** is the pinned historical STM extraction in
[`sdtstm/source-transport.txt`](sdtstm/source-transport.txt) and
[`EXPERIMENTS-SDT-STM.md`](EXPERIMENTS-SDT-STM.md).
**[B]** is the independent consumer Root-B evidence in
[`EXPERIMENTS-SDT-KIA.md`](EXPERIMENTS-SDT-KIA.md) and
[`sdtide5/control-a-counters.txt`](sdtide5/control-a-counters.txt).
**[U]** denotes an unverified correspondence. [A,D,P,H,B]

The root is detached current master `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3`
with the finished `DerivedCategory.hasDerivedMonoidalCategory` proof. The abbreviation
run imports the previously compiled overlay that restores only
`Functor.IsLeftDerivedFunctor₂` to `abbrev`; the regular run imports master directly.
Both use Lean 4.35.0 and the existing observational instrumented binary. The probe
does not change a repository source declaration, typeclass search, or Kernel DefEq.
Its scratch equality uses the original STM `debug.skipKernelTC` setup, then explicitly
calls `Kernel.check` on that equality's compiled proof before extraction. [A,D,P]

## Answer: yes

The **same declaration pair** still appears at the same source-bifunctor position:
left canonical `HomotopyCategory.MonoidalCategory.instMonoidalCategory`, right shortcut
`instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures`. This holds under both the
`abbrev` overlay and regular `def`. These are concrete compiled `Expr` heads, not
freshly inferred instances in the probe. [A,D,H]

| mode | `F_L`: `curriedTensor K` instance | `F_R`: `curriedTensor K` instance |
|---|---|---|
| current `abbrev` | `HomotopyCategory.MonoidalCategory.instMonoidalCategory/19` at levels `[max (u + 1) u', 0, u + 1]` | `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures/8` at levels `[u + 1, max (u + 1) u']` |
| current regular `def` | same canonical head, arity, levels | same shortcut head, arity, levels |
| historical STM | canonical `/11`, levels `[max (succ u) u', 0, succ u]` | shortcut `/0`, levels `[succ u, max (succ u) u']` |

The historical and current compiled spines have different explicit argument counts,
but the two named instance providers and their left/right roles agree. [A,D,H]

## Extraction path

The probe repeats STM's compiled-term route: `Kernel.check` of the scratch
`tensorObj` equality proof; twelve proposition binders; each `tensorObj` provider's
field; weak-head normalization of that field; two lambda binders; the bifunctor
proof's inferred proposition; then its argument 6. The extra field normalization is
needed here because the current right field starts at
`CategoryTheory.DerivedMonoidal.tensorObjAux` while the left starts at
`DerivedCategory.instMonoidalCategory._aux_1`. [A,D,P]

The selected argument 6 on each side is `CategoryTheory.Functor.comp/8`:

```lean
F_L = curriedTensor K ⋙ (Functor.whiskeringRight K K D').obj Q_L
F_R = curriedTensor K ⋙ (Functor.whiskeringRight K K D').obj Q_R
```

Here `K` is the etale-sheaf `HomotopyCategory`, `D'` is
`DerivedMonoidal DerivedCategory.Qh (HomotopyCategory.quasiIso ...)`, and each `Q`
is the corresponding `toDerivedMonoidal` application. The exact compiled instance
path on both sides is
`proof.type.arg6 / Functor.comp.arg6 / MonoidalCategory.curriedTensor.arg2`;
`Functor.comp.arg7` is the transported `Functor.obj/6` factor. The printed source
syntax and these heads are in both new output files. [A,D,P]

## Cost and control

Each current row is an independent run. Current times are the probe's elapsed time
around `Kernel.isDefEq`; calls come from the instrumented Kernel's root counter.
The historical uncurried time is STM's trace-root wall time. All comparisons
returned `true`. [A,D,H,P]

| mode | direct source `F_L`/`F_R` | uncurried source pair |
|---|---:|---:|
| current `abbrev` | 172 ms; 28,230 calls | 50,702 ms; 6,200,398 calls |
| current regular `def` | 170 ms; 28,230 calls | 51,372 ms; 6,200,398 calls |
| historical STM | 372 ms; 28,223 calls | 72,354 ms; 6,239,463 calls |

The current instrumented Kernel's internal uncurried-root wall times were
45,448.937 ms (`abbrev`) and 46,103.987 ms (`def`); these exclude the probe's
surrounding elapsed overhead. The historical times and calls used pinned Lean
4.33.1 with different instrumentation and are context, not a controlled speed
ratio. [A,D,H]

The regular `def` **does not remove the STM source mismatch**: its extracted pair
and focused uncurried cost are identical in recursive calls. Its *outer consumer*
Root-B comparison remains fast (3 ms, 412 calls in the prior control) because that
comparison takes a different route through `IsLeftDerivedFunctor₂`; the explicit
STM extraction still reaches the deep pair. The abbreviation outer Root-B control
was slow (66,416 ms stock; 8,090,218 instrumented calls). [A,D,B]

## Root-B correspondence and limits

The prior complete Root-B head log has no directly paired `curriedTensor K` head
that identifies this STM pair, and its paired `Functor.comp` at call 6,199,767 has
different arguments. This round did not establish a nested occurrence or event
identity between the independent STM comparison and Root B. The first Root-B
canonical/shortcut source-tensor divergence, if any, remains **unknown**. [B,U]

All retained evidence files are below 5 MB. The scratch worktree was clean after
the runs; no commit or push was made. Disk usage stayed at 89%, and no raw trace
was retained. [A,D,P]
