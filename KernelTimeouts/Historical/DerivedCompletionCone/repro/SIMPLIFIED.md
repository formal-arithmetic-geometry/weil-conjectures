# The example with only the forward diagram

**Removing the coordinate choice keeps the delay.** [TargetsForwardAbbrev.lean](simplified/TargetsForwardAbbrev.lean) and [TargetsForwardDef.lean](simplified/TargetsForwardDef.lean) use one family of diagrams and an ordinary operation, `DiagramFamily.objects`, that forgets the arrows. They differ in one word. At 321 targets they compile in 1.43 s and 0.51 s, against 1.55 s and 0.53 s for the earlier graph pair measured in the same run. `reverseFamily`, `CoordinateOrder`, `present` and every `order` argument are gone.

`import Init`, stock Lean 4.33.1, one thread, default options, AMD EPYC 9K84. No `sorry`; axioms are `propext` and `Quot.sound`. The earlier pair in [visible-delay](visible-delay/) is unchanged and remains the reference.

```diff
< abbrev middleObjects (Y : SH) [ZM Y] : Objects Y :=
> def middleObjects (Y : SH) [ZM Y] : Objects Y :=
    (forwardFamily Y).objects
```

## P0

| Targets | `abbrev` / `def` HB | Aligned HB | Conversion ms | Whole file ms | Paired difference ms |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 29,491 / 766 | 7 | 2.33 / 0.09 | not measured in pairs | |
| 16 | 462,855 / 5,731 | 7 | 36.4 / 0.5 | 525 / 489 | 37 |
| 160 | 4,623,084 / 53,395 | 7 | 427.5 / 4.2 | 919 / 499 | 419 |
| 321 | 9,274,499 / 106,686 | 7 | 934.5 / 8.2 | 1,426 / 507 | 920 |
| 512 | 14,792,664 / 169,907 | 7 | 1,526.4 / 13.0 | 2,023 / 519 | 1,503 |
| 1,024 | 29,584,791 / 339,379 | 7 | 3,257.9 / 26.5 | 3,767 / 544 | 3,224 |

HB and conversion times are medians of three fresh processes after a warm-up. Whole-file times are medians of five fresh runs, alternating the two versions. The gap grows by 28,560 HB per target, against 31,255 for the graph pair.

**Matched control.** With `⟨(forwardFamily Y).middle⟩` in place of `(forwardFamily Y).objects`, 16 targets cost 9,608 / 5,731 HB and 321 cost 184,392 / 106,686. So the generic operation is what keeps the effect.

**Quick observer count.** The `abbrev` version makes 16 costly group comparisons at 16 targets and 321 at 321 targets, all distinct. The direct projection makes none. The first changed comparison: `DiagramFamily.objects` is a regular definition applied to a family, so the kernel compares the two families themselves. In the direct version the projection reduces to `product K.B Y` first, and the families never meet.

## P1, on the P0 version

| Edit | 16 targets, `abbrev` / `def` HB | 321 targets, `abbrev` / `def` HB | Costly group comparisons at 16 | Result |
| --- | ---: | ---: | ---: | --- |
| None (P0) | 462,855 / 5,731 | 9,274,499 / 106,686 | 16 | Recommended |
| P1a: no `PA Y` class | 73,311 / 5,533 | 966,677 / 102,828 | only the first target is costly | Loses most of the growth |
| P1b: generic `FiniteProduct` | 462,677 / 5,553 | 9,270,661 / 102,848 | 16 | Works, same growth |

**P1a.** One target still costs 29,377 / 748 HB, but each further target adds only 2,610 HB. The whole file at 321 targets took 635 ms against 558 ms (single runs), so the contrast is no longer clear. Without the class, the group structure `paEval.homGroup X Y` no longer sits behind an instance that depends on `Y`. The likely reason is the reuse of an earlier reduction seen in Step 2; this was not traced here. Keep `PA Y`. The observer counts comparisons of `RawPA.homGroup`, a head that does not appear in this variant, so its costly comparison was read off from the single-target cost and the 15 early zero maps.

**P1c.** Raw HB for `abbrev`/`def` on each of the two definitions:

| | `middleObjects` as `abbrev` | `middleObjects` as `def` |
| --- | ---: | ---: |
| `Sections` as `abbrev`, 16 targets | 462,855 | 5,731 |
| `Sections` as `def`, 16 targets | 76 | 76 |
| `Sections` as `abbrev`, 321 targets | 9,274,499 | 106,686 |
| `Sections` as `def`, 321 targets | 76 | 76 |

The outer definition matters just as much: as a `def`, `Sections` closes the whole comparison at its own arguments, for any number of targets. The delay needs both to be `abbrev`.

## Dependence on the size

Stock HB for the forward pair. The slopes are constant from 16 to 1,024 targets: 28,891 HB per target for `abbrev` and 331 for `def`.

| Size | `abbrev` | `def` | Costly group comparisons, `abbrev` |
| --- | ---: | ---: | ---: |
| `1` | 29,491 | 766 | 1 |
| `16` | 462,855 | 5,731 | 16 |
| free `n` | 29,518 | 783 | 1 |
| `n + 1` | 58,931 | 1,625 | 2 |
| `n + 4` | 145,997 | 2,990 | 5 |
| `n + 8` | 262,056 | 4,810 | 9 |

With a numeral, the recursor behind `Sections` computes and exposes one concrete factor per step. With a free `n` it is stuck on both sides. The kernel then compares the two `Nat.rec` terms argument by argument, and the successor case is compared once, for a bound index. For `n + k`, the `k` successors compute and the stuck remainder adds that one generic comparison. Sources for `n` and `n + 4` are in [simplified/size](simplified/size/).

## P2

- A single `abbrev sampleSize : Nat` used in both places works: it costs 1 HB more at every size measured, and changing that numeral changes the cost as expected (462,856 HB at 16, 9,274,500 at 321). The main pair keeps the literal.
- The main files now open with a short explanation of the graph, the finite product and the one-word comparison.

## Deferred

Clearer names for `SH`, `G`, `PA` and `ZM`; sharing the duplicated laws of `SH` and `G`; the detailed mechanism of P1a.

## Recommendation

Use the P0 pair at 321 targets. It has one diagram, one operation and one keyword to explain. It gives up about 0.1 s of the 1.0 s difference. If the finite product should be reusable, P1b can replace the hand-written recursion at no cost.

## The part that changed

```lean
-- A complex A → B → Y.
structure Complex (Y : SH) [ZM Y] where
  A : SH
  B : SH
  d : Hom A B
  e : Hom B Y
  zero_composite : compose d e = ZM.zero A

-- Precomposing the first arrow of a complex keeps the composite zero.
theorem Complex.precompose_zero {Y : SH} [ZM Y] (K : Complex Y) (W : SH) (f : Hom W K.A) :
    compose (compose f K.d) K.e = ZM.zero W := by
  calc
    compose (compose f K.d) K.e = compose f (compose K.d K.e) := rfl
    _ = compose f (ZM.zero K.A) := by rw [K.zero_composite]
    _ = ZM.zero W := ZM.precompose W K.A f

-- (product, identity and pair as before)

-- A diagram X → M → Y with zero composite.
structure TwoStep (X M Y : SH) [ZM Y] where
  first : Hom X M
  second : Hom M Y
  zero_composite : compose first second = ZM.zero X

-- A choice of such a diagram A → M → Y for every complex A → B → Y.
structure DiagramFamily (Y : SH) [ZM Y] where
  middle : Complex Y → SH
  diagram : (K : Complex Y) → TwoStep K.A (middle K) Y

-- The map a ↦ (d a, 0) into B × Y, followed by the projection to Y.
abbrev forwardFamily (Y : SH) [ZM Y] : DiagramFamily Y where
  middle K := product K.B Y
  diagram K := {
    first := pair K.d (ZM.zero K.A)
    second := ⟨fun q ↦ q.2, rfl, by intro _ _; rfl, by intro _; rfl⟩
    zero_composite := rfl }

-- The graph b ↦ (b, e b) of the second arrow.
def Complex.graph {Y : SH} [ZM Y] (K : Complex Y) : Hom K.B (product K.B Y) :=
  pair (identity K.B) K.e

-- Composing d with the graph gives the first arrow of the forward diagram, because d ≫ e = 0.
theorem Complex.d_graph {Y : SH} [ZM Y] (K : Complex Y) :
    compose K.d K.graph = ((forwardFamily Y).diagram K).first := by
  apply Hom.ext
  funext a
  exact congrArg (Prod.mk (K.d.toFun a)) (congrArg (fun f ↦ f.toFun a) K.zero_composite)

-- The second projection of the graph is e.
theorem Complex.graph_second {Y : SH} [ZM Y] (K : Complex Y) :
    compose K.graph ((forwardFamily Y).diagram K).second = K.e :=
  Hom.ext rfl

-- An object for every complex over Y, and a choice of element in each of them.
structure Objects (Y : SH) [ZM Y] where
  obj : Complex Y → SH

structure Section {Y : SH} [ZM Y] (T : Objects Y) where
  value : ∀ K : Complex Y, (T.obj K).Carrier

def zeroSection {Y : SH} [ZM Y] (T : Objects Y) : Section T :=
  ⟨fun K ↦ (T.obj K).zero⟩

-- Forgetting the arrows: the middle objects of a family of diagrams.
def DiagramFamily.objects {Y : SH} [ZM Y] (F : DiagramFamily Y) : Objects Y :=
  ⟨F.middle⟩

-- The middle objects B × Y of the standard diagrams.  The two versions of this file differ only in the next keyword.
abbrev middleObjects (Y : SH) [ZM Y] : Objects Y :=
  (forwardFamily Y).objects

-- The product of the section spaces for the targets Y 0, ..., Y (n-1).
abbrev Sections (Y : Nat → SH) [∀ i, ZM (Y i)] : Nat → Type 1
  | 0 => PUnit
  | n + 1 => Sections Y n × Section (middleObjects (Y n))

def zeroSections (Y : Nat → SH) [∀ i, ZM (Y i)] : (n : Nat) → Sections Y n
  | 0 => ⟨⟩
  | n + 1 => (zeroSections Y n, zeroSection _)

end ZeroDiagram

open ZeroDiagram

-- Evaluating the zero sections of the first two targets.
example (Y : Nat → SH) (K : Complex (Y 1)) :
    (zeroSections Y 2).2.value K = ((middleObjects (Y 1)).obj K).zero := rfl

-- The zero sections over the first 321 targets.
def canonicalSections (Y : Nat → SH) : Sections Y 321 :=
  zeroSections Y 321

#print axioms canonicalSections
```

## Files

`measure_targets.py --stem TargetsForward 16 321` gives the paired file times (`file-times.csv`, with the graph pair in `file-times-reference.csv`). Conversion data are in `conversion.jsonl`, measured with `visible-delay/harness/conversion.py`; observer counts are in `observer.txt`. `variants/` holds the other versions, at 16 targets.
