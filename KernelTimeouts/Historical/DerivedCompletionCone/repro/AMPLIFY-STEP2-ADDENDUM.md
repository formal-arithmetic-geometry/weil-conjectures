# Step 2 pilot, addendum: why the first layouts did not grow, and a compact construction that does

This continues [AMPLIFY-STEP2-PILOT.md](AMPLIFY-STEP2-PILOT.md). In that pilot no layout produced a second expensive comparison. The reason is identified below, and a compact construction with one expensive group comparison per step is measured at 1, 2, 4, 8 and 16 steps. Files are in [amplify2/targets](amplify2/targets/). Stock Lean 4.33.1, `import Init`, default limits, no `sorry`; axioms are `propext` and `Quot.sound`. The 10M example is not built. Nothing is claimed about the original DCC declaration beyond "this mechanism can occur".

## Why changing the endpoints is not enough

In the pilot all blocks use the same zero-map instance, on each side of the comparison one term `instZM (instPABuild proof)`. The trace shows two different routes.

- **First request for a zero map.** The kernel unfolds `ZM.zero` one step at a time. It stops at `G.zero` applied to the two unreduced group structures, and compares the whole structures, with all their laws. This is the expensive comparison.
- **Later requests with the same instance.** The reduction of that instance to `ZM.mk ...` is now in the kernel's reduction cache. The projection reduces at once, through every layer down to the zero map itself. The kernel compares two zero maps and never compares the groups.

So the cost is paid once per distinct **instance term**, not once per pair of endpoints. Repeated or varied endpoints both fail for this reason.

**Test.** `IndexedRich.lean` and `IndexedFour.lean` are the pilot's explicit both-varying layout with one change: the classes carry an index, so block `i` uses its own instance term. This index is a calibration device with no mathematical content.

| Blocks | Rich `abbrev` / `def` HB | Four `abbrev` / `def` HB | Expensive group pairs |
| ---: | ---: | ---: | ---: |
| 1 | 33,722 / 111 | 16,723 / 111 | 1 |
| 2 | 67,010 / 168 | 33,033 / 168 | 2 |
| 4 | 133,579 / 264 | 65,660 / 264 | 4 |
| 8 | 266,723 / 456 | 130,917 / 456 | 8 |

Without the index, eight blocks cost 34,562 HB with one expensive pair.

## Compact construction

The instance now depends on something meaningful, the **target object**. `PA Y` is an additive structure on all maps into `Y`, and `ZM Y` gives the zero maps into `Y`. For a complex `A → B → Y`, the diagram `A → A × Y → Y` includes `A` as `(a, 0)` and projects to `Y`; its composite is the zero map into `Y`. The coordinates can also be written in the other order. The declaration takes a sequence of targets `Y 0, Y 1, ...` and gives the zero section of the middle objects over the first `n` of them, by recursion on `n`. Only the numeral changes between sizes, and no block is written out by hand. The eight-law algebra, the automatic proof abstraction and the `abbrev`/`def` control are those of Step 1.

`Group pairs` counts comparisons of two group structures (`RawPA.homGroup`); every one of them is expensive, and all are distinct. `Early` counts zero-map comparisons that closed without comparing groups: each diagram asks for its zero map twice and the second request takes the cached route. `Equal` counts comparisons of structurally identical terms. These are observer counts; the observer does not say which individual cache entry answered a request. HB and times are stock medians of three fresh processes. Observer cost of one group pair: 12,085–12,104 (Rich), 5,151–5,170 (Four).

| Algebra | Targets | Group pairs | Distinct expensive | Early | Equal | `abbrev` HB | `def` HB | Aligned HB | `abbrev` ms | File ms, `abbrev` | File ms, `def` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Rich | 1 | 1 | 1 | 1 | 562 | 31,806 | 787 | 9 | 2.59 | 203 | 203 |
| Rich | 2 | 2 | 2 | 2 | 1098 | 62,991 | 1,122 | 9 | 4.98 | 203 | 203 |
| Rich | 4 | 4 | 4 | 4 | 2170 | 125,368 | 1,792 | 9 | 9.84 | 203 | 204 |
| Rich | 8 | 8 | 8 | 8 | 4314 | 250,116 | 3,132 | 9 | 20.07 | 203 | 204 |
| Rich | 16 | 16 | 16 | 16 | 8602 | 499,595 | 5,812 | 9 | 40.52 | 304 | 204 |
| Four | 1 | 1 | 1 | 1 | 280 | 15,179 | 787 | 9 | 1.26 | 203 | 203 |
| Four | 2 | 2 | 2 | 2 | 534 | 29,752 | 1,122 | 9 | 2.42 | 203 | 203 |
| Four | 4 | 4 | 4 | 4 | 1042 | 58,912 | 1,792 | 9 | 4.68 | 203 | 203 |
| Four | 8 | 8 | 8 | 8 | 2058 | 117,224 | 3,132 | 9 | 9.33 | 204 | 203 |
| Four | 16 | 16 | 16 | 16 | 4090 | 233,835 | 5,812 | 9 | 18.57 | 203 | 204 |

**Slope.** With `D` = `abbrev` minus `def`, each new target adds **30,851 HB** with the eight-law algebra and **14,242 HB** with the four-law algebra. Growth is linear to within a few HB. The ratio of the slopes is 2.17, and the ratio of the single-target gaps is 2.16. So the cost of one comparison and the number of comparisons scale independently.

**Prediction for 10M.** The slow conversion grows by 31,186 HB per target, so 10M raw HB needs about **321 targets**, and about 0.8 s of conversion time. The `def` control should then be near 107,987 HB. This is an extrapolation from 16 to 321; whether the recursion needs any option at that size has not been tested.

**What still grows in the control.** The `def` version also opens the recursion, which costs 335 HB per target. It never compares groups.

## Correction to the pilot report

The "self-pairs" there are comparisons of the constant `G.mk` with itself while two applications of `G.mk` are compared. They are not repeated endpoint pairs. From the second block on, the arguments of `G.mk` are compared directly from the `RawPA.homGroup` step, so `G.mk` visits undercount the expensive comparisons once there is more than one. The counts here therefore use `RawPA.homGroup`. In the pilot's own layouts this changes nothing: there was one expensive comparison.

## The construction

The definitions before this point (`SH`, `Hom`, `G`, `paEval`, `StableZero`) are those of `NaturalRich.lean`. `product`, `identity` and `pair` are also unchanged. Full source: [TargetsRich.lean](amplify2/targets/TargetsRich.lean).

```lean
-- An additive structure on all maps into Y, whose zero maps are stable under precomposition.
class PA (Y : SH) where
  homGroup : (X : SH) → G (Hom X Y)
  stable : ∀ (W X : SH) (f : Hom W X), compose f (homGroup X).zero = (homGroup W).zero

-- The pointwise structure on maps into Y, with the proved stability.
instance instPABuild {Y : SH} [StableZero (zerosOf paEval)] : PA Y where
  homGroup X := paEval.homGroup X Y
  stable W X := StableZero.precompose (z := zerosOf paEval) W X Y

-- The zero maps into Y, as used by diagrams.
class ZM (Y : SH) where
  zero : (X : SH) → Hom X Y
  precompose : ∀ (W X : SH) (f : Hom W X), compose f (zero X) = zero W

instance instZM {Y : SH} [p : PA Y] : ZM Y where
  zero X := (p.homGroup X).zero
  precompose := p.stable

-- A complex A → B → Y.
structure Complex (Y : SH) [ZM Y] where
  A : SH
  B : SH
  d : Hom A B
  e : Hom B Y
  zero_composite : compose d e = ZM.zero A

-- The coordinatewise product of pointed additive objects.
def product (X Y : SH) : SH where
  Carrier := X.Carrier × Y.Carrier
  zero := (X.zero, Y.zero)
  add a b := (X.add a.1 b.1, Y.add a.2 b.2)
  neg a := (X.neg a.1, Y.neg a.2)
  zero_add := by
    intro ⟨a, b⟩
    simp [X.zero_add, Y.zero_add]
  add_zero := by
    intro ⟨a, b⟩
    simp [X.add_zero, Y.add_zero]
  add_assoc := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    simp [X.add_assoc, Y.add_assoc]
  add_comm := by
    intro ⟨a, b⟩ ⟨c, d⟩
    simp [X.add_comm, Y.add_comm]
  neg_add := by
    intro ⟨a, b⟩ ⟨c, d⟩
    simp [X.neg_add, Y.neg_add]
  add_neg := by
    intro ⟨a, b⟩
    simp [X.add_neg, Y.add_neg]
  neg_zero := by simp [X.neg_zero, Y.neg_zero]
  neg_neg := by
    intro ⟨a, b⟩
    simp [X.neg_neg, Y.neg_neg]
  interchange := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ ⟨g, h⟩
    simp [X.interchange, Y.interchange]

def identity (X : SH) : Hom X X := ⟨id, rfl, by intro _ _; rfl, by intro _; rfl⟩

def pair {X A B : SH} (f : Hom X A) (g : Hom X B) : Hom X (product A B) :=
  ⟨fun x ↦ (f.toFun x, g.toFun x), by
      change (f.toFun X.zero, g.toFun X.zero) = (A.zero, B.zero)
      rw [f.map_zero, g.map_zero], by
      intro x y
      change (f.toFun (X.add x y), g.toFun (X.add x y)) =
        (A.add (f.toFun x) (f.toFun y), B.add (g.toFun x) (g.toFun y))
      rw [f.map_add, g.map_add], by
      intro x
      change (f.toFun (X.neg x), g.toFun (X.neg x)) =
        (A.neg (f.toFun x), B.neg (g.toFun x))
      rw [f.map_neg, g.map_neg]⟩

-- A diagram X → M → Y with zero composite.
structure TwoStep (X M Y : SH) [ZM Y] where
  first : Hom X M
  second : Hom M Y
  zero_composite : compose first second = ZM.zero X

-- A choice of such a diagram A → M → Y for every complex A → B → Y.
structure DiagramFamily (Y : SH) [ZM Y] where
  middle : Complex Y → SH
  diagram : (K : Complex Y) → TwoStep K.A (middle K) Y

-- The inclusion a ↦ (a, 0) into A × Y, followed by the projection to Y.
abbrev forwardFamily (Y : SH) [ZM Y] : DiagramFamily Y where
  middle K := product K.A Y
  diagram K := {
    first := pair (identity K.A) (ZM.zero K.A)
    second := ⟨fun q ↦ q.2, rfl, by intro _ _; rfl, by intro _; rfl⟩
    zero_composite := rfl }

-- The same diagram with the coordinates in the other order.
abbrev reverseFamily (Y : SH) [ZM Y] : DiagramFamily Y where
  middle K := product Y K.A
  diagram K := {
    first := pair (ZM.zero K.A) (identity K.A)
    second := ⟨fun q ↦ q.1, rfl, by intro _ _; rfl, by intro _; rfl⟩
    zero_composite := rfl }

def present {Y : SH} [ZM Y] (swap : Bool) (forward reverse : DiagramFamily Y) : DiagramFamily Y :=
  if swap then reverse else forward

-- An object for every complex over Y, and a choice of element in each of them.
structure Objects (Y : SH) [ZM Y] where
  obj : Complex Y → SH

structure Section {Y : SH} [ZM Y] (T : Objects Y) where
  value : ∀ K : Complex Y, (T.obj K).Carrier

def zeroSection {Y : SH} [ZM Y] (T : Objects Y) : Section T :=
  ⟨fun K ↦ (T.obj K).zero⟩

-- The middle objects of the chosen diagrams.  The one-keyword control is `middleObjectsDef`.
abbrev middleObjects (swap : Bool) (Y : SH) [ZM Y] : Objects Y :=
  ⟨(present swap (forwardFamily Y) (reverseFamily Y)).middle⟩

def middleObjectsDef (swap : Bool) (Y : SH) [ZM Y] : Objects Y :=
  ⟨(present swap (forwardFamily Y) (reverseFamily Y)).middle⟩

-- Sections over the first n targets Y 0, ..., Y (n-1).
abbrev Sections (swap : Bool) (Y : Nat → SH) [∀ i, ZM (Y i)] : Nat → Type 1
  | 0 => PUnit
  | n + 1 => Sections swap Y n × Section (middleObjects swap (Y n))

abbrev SectionsDef (swap : Bool) (Y : Nat → SH) [∀ i, ZM (Y i)] : Nat → Type 1
  | 0 => PUnit
  | n + 1 => SectionsDef swap Y n × Section (middleObjectsDef swap (Y n))

def zeroSections (swap : Bool) (Y : Nat → SH) [∀ i, ZM (Y i)] : (n : Nat) → Sections swap Y n
  | 0 => ⟨⟩
  | n + 1 => (zeroSections swap Y n, zeroSection _)

def zeroSectionsDef (swap : Bool) (Y : Nat → SH) [∀ i, ZM (Y i)] : (n : Nat) → SectionsDef swap Y n
  | 0 => ⟨⟩
  | n + 1 => (zeroSectionsDef swap Y n, zeroSection _)

end ZeroDiagram

-- One size; only the numeral changes.
def exampleSlow (swap : Bool) (Y : Nat → SH) : Sections swap Y 16 := zeroSections swap Y 16
def exampleFast (swap : Bool) (Y : Nat → SH) : SectionsDef swap Y 16 := zeroSectionsDef swap Y 16
```

## Commands

From `amplify2/targets/`: `python3 generate_targets.py 1 2 4 8 16`, `python3 generate_indexed.py`, `python3 measure.py`, and `OBS=<observer build> python3 observe.py`. Data: `targets.csv`, `observer.csv`.
