# Round 6: a zero section of product diagrams

## The construction

A pointed additive object has a zero, addition, and two laws. Function spaces between such objects inherit these operations pointwise. Zero maps evaluate to zero and remain zero after precomposition. A zero chain has two composable arrows with zero composite; the stability theorem says this remains true when its first arrow is precomposed.

Given two endpoint chains, the middle object may be presented as `X × Y` or `Y × X`. The first arrow pairs the identity of `X` with the zero map, while the second arrow projects onto `Y`. Their composite is zero. A Boolean chooses the coordinate presentation, and the final declaration asks for the canonical zero section of the resulting family of middle objects. This is a useful section because every middle object has a distinguished zero. Neither arrow is copied from the equation in its law.

The candidate below imports `Init` only and checks with Lean 4.33.1 at default heartbeat limits. It has no `sorry`, custom axiom, or unchecked declaration. `#print axioms` gives `[propext, Quot.sound]` for `canonicalSection`; `CH.precompose_zero` has no axioms. `Classical.choice` is gone. `SH`, `G`, `PA`, `ZM`, and `CH` are abbreviated mathematical names, but no definition in the candidate exists solely to induce a comparison. The separate regular control changes only `abbrev middleObjects` to `def middleObjects`; their bodies are byte-identical.

## Full Candidate

```lean
import Init

namespace ZeroDiagram

-- A pointed additive object, with the laws needed for pointwise maps.
structure SH where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

-- Morphisms here are functions; no additivity is required.
structure Hom (X Y : SH) where
  toFun : X.Carrier → Y.Carrier

def compose {X M Y : SH} (f : Hom X M) (g : Hom M Y) : Hom X Y :=
  ⟨fun x ↦ g.toFun (f.toFun x)⟩

-- An additive structure on a type of morphisms.
structure G (A : Type) where
  zero : A
  add : A → A → A
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

-- Pointwise additive structures on all function spaces.
structure RawPA where
  homGroup : (X Y : SH) → G (Hom X Y)

-- Such a structure together with stability of its zero maps.
class PA where
  homGroup : (X Y : SH) → G (Hom X Y)
  stable : ∀ (W X Y : SH) (f : Hom W X),
    compose f (homGroup X Y).zero = (homGroup W Y).zero

-- The pointwise construction, kept visible in the field.
def paEval : RawPA where
  homGroup X Y := {
    zero := ⟨fun _ ↦ Y.zero⟩
    add f g := ⟨fun x ↦ Y.add (f.toFun x) (g.toFun x)⟩
    zero_add := by
      intro f
      cases f with
      | mk f =>
        congr 1
        funext x
        exact Y.zero_add (f x)
    add_assoc := by
      intro f g h
      cases f with
      | mk f =>
        cases g with
        | mk g =>
          cases h with
          | mk h =>
            congr 1
            funext x
            exact Y.add_assoc (f x) (g x) (h x)
  }

-- The zero maps selected by a pointwise additive structure.
def zerosOf (p : RawPA) (X Y : SH) : Hom X Y := (p.homGroup X Y).zero

-- A zero-map family evaluates to the distinguished zero everywhere.
class PointwiseZero (z : (X Y : SH) → Hom X Y) : Prop where
  eval_zero : ∀ (X Y : SH) (x : X.Carrier), (z X Y).toFun x = Y.zero

instance : PointwiseZero (zerosOf paEval) where
  eval_zero := by intro X Y x; rfl

-- Precomposition preserves such a zero-map family.
class StableZero (z : (X Y : SH) → Hom X Y) : Prop where
  precompose : ∀ (W X Y : SH) (f : Hom W X), compose f (z X Y) = z W Y

instance (z : (X Y : SH) → Hom X Y) [PointwiseZero z] : StableZero z where
  precompose := by
    intro W X Y f
    cases h : z W Y with
    | mk g =>
      apply congrArg Hom.mk
      funext x
      calc
        (z X Y).toFun (f.toFun x) = Y.zero := PointwiseZero.eval_zero X Y (f.toFun x)
        _ = g x := by
          have hg := PointwiseZero.eval_zero W Y x (z := z)
          rw [h] at hg
          exact hg.symm

-- Build the stable pointwise structure from the proved stability theorem.
instance instPABuild [StableZero (zerosOf paEval)] : PA where
  homGroup := paEval.homGroup
  stable := StableZero.precompose (z := zerosOf paEval)

-- The zero-morphism interface used by diagrams.
class ZM where
  zero : (X Y : SH) → Hom X Y
  precompose : ∀ (W X Y : SH) (f : Hom W X), compose f (zero X Y) = zero W Y

instance instZM [p : PA] : ZM where
  zero X Y := (p.homGroup X Y).zero
  precompose := p.stable

-- A three-object chain whose two arrows have zero composite.
structure CH [ZM] where
  X : Nat → SH
  d0 : Hom (X 0) (X 1)
  d1 : Hom (X 1) (X 2)
  zero_composite : compose d0 d1 = ZM.zero (X 0) (X 2)

theorem CH.precompose_zero [ZM] (K : CH) (W : SH) (f : Hom W (K.X 0)) :
    compose (compose f K.d0) K.d1 = ZM.zero W (K.X 2) := by
  calc
    compose (compose f K.d0) K.d1 = compose f (compose K.d0 K.d1) := rfl
    _ = compose f (ZM.zero (K.X 0) (K.X 2)) := by rw [K.zero_composite]
    _ = ZM.zero W (K.X 2) := ZM.precompose W (K.X 0) (K.X 2) f

-- The coordinatewise product of pointed additive objects.
def product (X Y : SH) : SH where
  Carrier := X.Carrier × Y.Carrier
  zero := (X.zero, Y.zero)
  add a b := (X.add a.1 b.1, Y.add a.2 b.2)
  zero_add := by
    intro ⟨a, b⟩
    simp [X.zero_add, Y.zero_add]
  add_assoc := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    simp [X.add_assoc, Y.add_assoc]

def identity (X : SH) : Hom X X := ⟨id⟩

def pair {X A B : SH} (f : Hom X A) (g : Hom X B) : Hom X (product A B) :=
  ⟨fun x ↦ (f.toFun x, g.toFun x)⟩

-- A two-step diagram with zero composite.
structure TwoStep [ZM] (X M Y : SH) where
  first : Hom X M
  second : Hom M Y
  zero_composite : compose first second = ZM.zero X Y

-- A family of diagrams indexed by their two endpoint chains.
structure DiagramFamily [ZM] where
  middle : CH × CH → SH
  diagram : (p : CH × CH) → TwoStep (p.1.X 0) (middle p) (p.2.X 1)

-- Present the middle object as X times Y.
abbrev forwardFamily [ZM] : DiagramFamily := {
  middle := fun p ↦ product (p.1.X 0) (p.2.X 1)
  diagram := fun p ↦ {
    first := pair (identity (p.1.X 0)) (ZM.zero (p.1.X 0) (p.2.X 1))
    second := ⟨fun q ↦ q.2⟩
    zero_composite := rfl
  }
}

-- Present the same endpoint data with coordinates in the other order.
abbrev reverseFamily [ZM] : DiagramFamily := {
  middle := fun p ↦ product (p.2.X 1) (p.1.X 0)
  diagram := fun p ↦ {
    first := pair (ZM.zero (p.1.X 0) (p.2.X 1)) (identity (p.1.X 0))
    second := ⟨fun q ↦ q.1⟩
    zero_composite := rfl
  }
}

def present [ZM] (reverseOrder : Bool) (forward reverse : DiagramFamily) : DiagramFamily :=
  if reverseOrder then reverse else forward

-- Fix the left chain to obtain a family of middle objects.
structure Outer [ZM] where
  obj : CH → SH

-- A section chooses an element of every middle object.
structure Section [ZM] (T : Outer) where
  value : ∀ Y : CH, (T.obj Y).Carrier

-- Every family of pointed objects has its canonical zero section.
def zeroSection [ZM] (T : Outer) : Section T :=
  ⟨fun Y ↦ (T.obj Y).zero⟩

-- Choose the coordinate presentation for each pair of endpoint chains.
abbrev middleObjects [ZM] (reverseOrder : Bool) (K : CH) : Outer :=
  ⟨fun Y ↦ (present reverseOrder forwardFamily reverseFamily).middle (K, Y)⟩

-- The canonical section of the middle objects of the chosen diagrams.
def canonicalSection (reverseOrder : Bool) (K : CH) : Section (middleObjects reverseOrder K) :=
  zeroSection (middleObjects reverseOrder K)

#print axioms ZeroDiagram.canonicalSection
#print axioms ZeroDiagram.CH.precompose_zero

end ZeroDiagram
```

## Feedback A

The zero-section consumer replaces the indexed `Tag` without a forced equality. In the single-proof control, the declared type contains the synthesized `instGood (Envelope Nat)` application inside its `ZM` argument. The value-side inferred type contains `slow._proof_1 : Good (Base (Envelope Nat))`, whose printed value is that same application. Stock final-conversion probes, after a throwaway call, give 2,290 HB for the abbreviation and 67 HB for the regular definition; replacing the auxiliary by its value gives 8 HB in each. The observer's first different decision is under `Section`: `leftAP` unfolds its object field, while `leftDP` compares its arguments. The abbreviation route reaches the whole `U`, then `Frag.mk`, `G.zero`, `G.mk`, and both algebra-law statements. Thus the object branch still reaches the whole input record.

The stronger unbundled result type, `∀ Y, ((middleObjects order K).obj Y).Carrier`, also retains the full route. It costs 4,203 HB with either outer keyword: projection bypasses the helper-head distinction. The observer enters through `SH.Carrier` and `Outer.proj` rather than the bundled `Section` head. Thus it is a valid section expression, but a negative control for the head contrast.

## Feedback B

With a variable order, `present order forwardFamily reverseFamily` leaves the object projection stuck. The observer requests both whole family records, including their diagram fields. With `false` or `true`, it selects the appropriate `product` field directly. In the integrated diagram source, variable order costs 4,167/63 HB (`abbrev`/`def`), fixed `false` costs 769/55, and fixed `true` costs 768/55. The fixed-order observer traces have `DiagramFamily.middle → product → CH.X` and no whole-family comparison. The branches differ in coordinate order: `ProjectionSamples.lean` checks by `rfl` that the forward projection takes the second coordinate of `(x, zero x)` and the reverse projection takes the first coordinate of `(zero x, x)`.

## Feedback C

The shortest retained full-route source is the candidate printed above. Before abstraction, the use-site stability proof is `instStableZeroOfPointwiseZero (zerosOf paEval)` on both sides. After value-side abstraction, the inferred type contains `canonicalSection._proof_1 : StableZero (zerosOf paEval)` while the declared type retains that application. The stock final-conversion costs are 4,167/63 HB. Replacing this auxiliary in the harness with its printed value leaves 8/8 HB and makes the expressions structurally identical. The observer separately verifies `Section → middleObjects → DiagramFamily.middle → whole reverseFamily/forwardFamily → TwoStep.mk → pair → ZM.zero → G.zero → PA.proj → RawPA.homGroup → G.mk → law statements`. Its root inclusive counts are 1,860/66 observer HB for the abbreviation and regular control, separate from stock probes. The regular helper stops at its arguments, including the one synthesized proof. The source contains no measurement code.

## Variant Results

All HB entries are inclusive stock final-conversion costs from a fresh `Kernel.isDefEq` checker, after a throwaway probe. Observer frame counts are a separate unit and are not added to these entries. `Good` means the Round 5 placeholder proof; `Stable` means `StableZero (zerosOf paEval)`. In every nonlocal row, the same proof application occurs in the declared and pre-abstraction inferred terms; the post-abstraction inferred term names an auxiliary theorem. Alignment substitutes its original value only in the harness.

| Variant pair | Proof before → after abstraction | Stock HB abbrev / def | Deepest verified comparison | First missing edge | Aligned HB |
| --- | --- | ---: | --- | --- | ---: |
| SingleProof | `instGood` → `slow._proof_1` | 2302 / 81 | `U → Frag.mk → G.mk` | none | 10 |
| Section | `instGood` → `slow._proof_1` | 2290 / 67 | `U → Frag.mk → G.mk` | none | 8 |
| Presentation, variable | `instGood` → `slow._proof_1` | 2715 / 77 | whole `V`, `U`, then `G.mk` | none | 9 |
| NaturalDiagram | `instGood` → `slow._proof_1` | 1317 / 77 | whole families, named `forward`/`reverse` | `TwoStep.mk` hidden by named definitions | 9 |
| InlineDiagram | `instGood` → `slow._proof_1` | 2986 / 77 | `TwoStep.mk`, law's `Eq` composite | law does not request `G.zero` | 9 |
| ZeroCoordinate | `instGood` → `slow._proof_1` | 3400 / 77 | `Hom.toFun → SH.zero` | `G.mk` bypassed by field selection | 9 |
| PairedDiagram | `instGood` → `slow._proof_1` | 4045 / 77 | `pair → G.zero → G.mk` and laws | none | 9 |
| Stable | `StableZero` → `slow._proof_1` | 4043 / 75 | `G.mk` and laws | proof still unused by provider | 9 |
| StableUsed | `StableZero` → `slow._proof_1` | 4043 / 75 | `G.mk` and laws | none; provider uses proof | 9 |
| ZeroClass | `StableZero` → `slow._proof_1` | 4183 / 75 | `ZM.zero → G.mk` and laws | none | 9 |
| Chain | `StableZero` → `slow._proof_1` | 4239 / 75 | `ZM.zero → G.mk` and laws | none | 9 |
| Shared | `StableZero` → `slow._proof_1` | 4239 / 75 | `ZM.zero → G.mk` and laws | none | 9 |
| NoForwarder | `StableZero` → `slow._proof_1` | 4172 / 66 | `ZM.zero → G.mk` and laws | none | 8 |
| NoIndex | `StableZero` → `slow._proof_1` | 4167 / 63 | `ZM.zero → G.mk` and laws | none | 8 |
| Natural / Regular | `instStableZeroOfPointwiseZero` → `canonicalSection._proof_1` | **4167 / 63** | `reverseFamily → TwoStep.mk → G.mk` and laws | none | **8 / 8** |
| OrdinaryZero / OrdinaryZeroRegular | same application → `forwardFamily._proof_1` | 2415 / 63 | `TwoStep.mk → pair` | ordinary `ordinaryZero` closes at arguments | 8 |
| AbbrevZero / AbbrevZeroRegular | same application → `forwardFamily._proof_1` | 4103 / 63 | `pair → ordinaryZero → G.mk` and laws | none | 8 |
| NamedAlgebra / NamedAlgebraRegular | same application → `canonicalSection._proof_1` | 2699 / 63 | `ZM.zero → RawPA.homGroup` | named `pointwise` closes at arguments | 8 |
| Unbundled / UnbundledRegular | same application → `canonicalSection._proof_1` | 4203 / 4203 | `Outer.proj → G.mk` and laws on both heads | helper-head contrast bypassed | 11 |
| LocalInstance / LocalInstanceRegular | same local variable → no auxiliary | 7 / 7 | structurally equal before conversion | synthesized application absent | 7 |
| FixedOrder / FixedOrderRegular, `false` | same application → `canonicalSection._proof_1` | 769 / 55 | `DiagramFamily.middle → product` | whole-family edge absent | 7 |
| FixedOrder / FixedOrderRegular, `true` | same application → `canonicalSection._proof_1` | 768 / 55 | `DiagramFamily.middle → product` | whole-family edge absent | 7 |

The class projection in the candidate is essential to this route. Changing the zero-map call in the diagram to an endpoint-applied ordinary `def` closes at the `pair` argument and never compares `G.mk`. Changing that identical helper to `abbrev` restores `G.mk`. Moving pointwise algebra behind a named ordinary `def` closes at `RawPA.homGroup`. A literal zero coordinate reaches `TwoStep.mk` but its law comparison stops in the composite side of `Eq`; applying the zero morphism to an input reaches `Hom.toFun` and then `SH.zero`, bypassing the group record. Passing the zero morphism as the second argument to the ordinary pairing operation preserves the group comparison. A local `[ZM]` binder at the final declaration prevents proof abstraction because the application is then a variable.

## Commands

From `round6/`, with stock Lean 4.33.1:

```sh
LEAN_NUM_THREADS=1 timeout 3600 elan run leanprover/lean4:v4.33.1 lean -o Natural.olean Natural.lean
(cd controls && LEAN_NUM_THREADS=1 timeout 3600 elan run leanprover/lean4:v4.33.1 lean -o Regular.olean Regular.lean)
(cd harness && LEAN_PATH=.. LEAN_NUM_THREADS=1 timeout 3600 elan run leanprover/lean4:v4.33.1 lean ProbeNatural.lean)
(cd harness && LEAN_PATH=../controls LEAN_NUM_THREADS=1 timeout 3600 elan run leanprover/lean4:v4.33.1 lean ProbeRegular.lean)
```

For a declaration route, from `round6/` run:

```sh
observer=../../../../../../../hsf/observer-stage1
LEAN_NUM_THREADS=1 LEAN_SYSROOT=$observer \
LEAN_PATH=$observer/lib/lean \
LD_LIBRARY_PATH=$observer/lib/lean:$observer/lib \
DCC_NS_TARGET=ZeroDiagram.canonicalSection DCC_NS_TARGET_ONLY_ANATOMY=1 \
LEAN_DEFEQ_ANATOMY=trace DCC_HB_FRAME_PATH=candidate.frames.zst \
timeout 3600 $observer/bin/lean Natural.lean
python3 harness/route.py candidate.frames.zst 22 20
```

The observer build and stock Lean are separate tools; observer inclusive counts cannot be compared numerically with the stock HB table.

## Open Questions

- Can a fixed coordinate presentation retain a whole-record comparison for an independently useful reason? Both constructor cases here select the field directly.
- Can the zero-composite law statement alone expose the additive group laws without also using the zero map as an arrow argument? This example's law-only route stops before the right-hand zero map.
- Can the stable additive provider and zero-map interface be merged without losing the compound synthesized proof or the class-projection route? A direct local instance removes that proof difference.

This shows only that the mechanism can occur. It makes no further claim about the original DCC declaration.
