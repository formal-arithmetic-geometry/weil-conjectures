# Standalone amplification, Step 1

Stock Lean 4.33.1 (`819816b2`), `import Init`, one Lean thread. This report stops at Feedback 2. No multi-use family or 10M target was run. Source and harness files are in [amplify](amplify/). No source has `sorry`, a custom axiom, a manually mismatched proof, or an explicit equality of whole algebra records.

All stock HB values below are medians of at least three fresh checker processes after a throwaway comparison. `C` compares the complete `homGroup` applications in the actual product-projection endpoint context; `Z` compares their projected zeros. `P` compares the `f = zero` propositions. `H` checks the stored value, obtains its inferred type, and compares it once to the declared type. The probes force the result before reading `IO.getNumHeartbeats`. Nanoseconds are kernel comparison time, not whole-file wall time. Observer HB are from a separate instrumented Lean build and are shown only in observer columns.

## Feedback 1

The missing 1A cells use exactly the operands of the earlier calibration. `C` and `Z` are separate stock HB measurements; repeated fields occur only in this calibration.

| Laws | Direct C / Z | One transport C / Z | Two transports C / Z |
| ---: | ---: | ---: | ---: |
| 2 | 1,205 / 1,231 | 2,846 / 1,330 | 3,468 / 1,426 |
| 8 | 4,260 / 4,439 | **10,071 / 7,681** | 14,951 / 11,842 |
| 12 | 6,439 / 6,722 | **15,098 / 12,771** | 23,595 / 20,529 |

At 12 laws, the first transport adds 8,659 HB to C, close to the predicted multiplicative case (15,200) and far above the constant-increment prediction (8,080). The first C over 10k is eight laws with one transport. Its Z loses 2,390 HB, so the 10k threshold does not survive that projection. The 12-law one-transport and eight-law two-transport zeros remain above 10k. Those repeated law fields have no independent mathematical reason, so they were not substituted into the declaration.

With four distinct laws over additive maps, the connected source does retain the expensive group pair: C 11,327, Z 12,009, P 16,340, and Hslow 12,075. The observer's first costly constructor comparison is reached below `G.zero`, not through an explicit algebra-record equality. Its two `G.mk` visits are one 5,355-observer-HB comparison at distinct endpoints and one 1-observer-HB self-pair. The full expressions were captured and structurally checked against the stock probe; the paired hashes are `770539179` and `619200392`. Thus N is one costly outer pair, one quick return, and one distinct endpoint pair.

## Feedback 2

The smallest passing connected source is [Four.lean](amplify/Four.lean). It has a zero-preserving additive-map bundle (`map_zero`, `map_add`) and four pointwise conditions: `zero_add`, `add_assoc`, `add_comm`, and interchange. Interchange is the identity needed to prove that sums of additive maps preserve addition. The ordinary `def` head is [NamedFour.lean](amplify/controls/NamedFour.lean). The stronger source [Rich.lean](amplify/Rich.lean) adds negation and four distinct group identities; it has no calibration repeats. The natural transplants are [NaturalFour.lean](amplify/NaturalFour.lean) and [NaturalRich.lean](amplify/NaturalRich.lean). Their additive maps, product diagrams, zero composite, and canonical zero section remain explicit mathematical constructions.

| Source | C | Z | P (`f = 0`) | Hslow | Hfast | Haligned | Hslow median ms | Observer `G.mk` / root HB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Four | 11,327 | 12,009 | 16,340 | 12,075 | 81 | 10 | 0.969 | 5,355 / 5,874 |
| Rich | 26,156 | 27,201 | 33,976 | 26,904 | 81 | 10 | 2.105 | 12,360 / 12,879 |
| NaturalFour | 11,339 | 12,021 | see note | 16,339 | 63 | 8 | 1.349 | 5,355 / 7,341 |
| NaturalRich | 26,165 | 27,210 | see note | 33,307 | 63 | 8 | 2.697 | 12,360 / 14,797 |

The natural zero is embedded in a `TwoStep.zero_composite` equation; the natural `P` is not the same `Frag.law` proposition, so no `f = 0` number is substituted for it. Its C and Z probes use the captured `StableZero` proof terms and the actual product-projection endpoint expressions. Their constructor hashes match the observer pairs. Each natural trace also has one costly `G.mk` visit and one quick self-pair. Both heads in each source have the same automatically abstracted auxiliary proof in the inferred type. Replacing that auxiliary constant by its value in the harness makes the types structurally equal and reduces H to 10 or 8. The source contains no diagnostic checker call.

### Law Families

The table gives inclusive stock HB for the isolated projection of each proof field over the same endpoints. Fields are genuine conditions on the same carrier; the proof scripts are not padded. The operation-only control has the same zero and sum data with no group-law fields.

| Family / statement | Four | Rich |
| --- | ---: | ---: |
| Basic: `0 + x = x` | 2,809 | 3,929 |
| Basic: `x + 0 = x` | absent | 3,932 |
| Several arguments: `(x + y) + z = x + (y + z)` | 4,412 | 6,261 |
| Several arguments: `x + y = y + x` | 3,413 | 4,896 |
| Interacting sums: `(a+b)+(c+d) = (a+c)+(b+d)` | **5,416** | **7,630** |
| Interacting negation: `-(x+y) = -x + -y` | absent | **6,130** |
| `x + -x = 0`; `-(-x) = x` | absent | 4,336; 3,757 |

`G.add` alone costs 12,028 HB in Four because projecting it still demands the group comparison. A single applied `f + g` pair costs 1,518 HB. Its additive-map constructor includes `map_add`; that proof statement contains endpoint sums and is compared inside each law that mentions addition. On the stronger bundle a single sum pair costs 2,411 HB. This directly confirms that bundled morphism proof fields amplify law-statement comparisons. It shows that this mechanism can occur; it does not establish any further fact about the original DCC declaration.

### Layers And Controls

All function, zero-preserving, additive, and operation-only rows use the same four base law statements and endpoint context where those fields exist. `+ pair` is one applied sum on the bundled carrier. A dash means that no connected H was claimed for the isolated layer. `C exposed` is a diagnostic comparison after forcing a constructor and is never substituted for the defined C.

| Representation | C | Z | `+` pair | Hslow | First route result |
| --- | ---: | ---: | ---: | ---: | --- |
| Operations only, additive maps | 1,645 | 1,766 | 1,494 | 2,393 | No law statements |
| Plain functions | 2,860 | 3,542 | 624 | 3,613 | Function constructor only |
| Zero-preserving maps | 4,946 | 5,628 | 906 | 5,695 | `map_zero` closure |
| Additive maps, four laws | **11,327** | **12,009** | 1,518 | **12,075** | `map_add` closure survives |
| Additive maps, eight laws | 26,156 | 27,201 | 2,411 | 26,904 | Negation and sum proofs survive |
| Four laws, named `pointwise` head | 229 | 251 | 1,530 | 1,001 | Regular-head argument comparison closes early |
| One transparent wrapper transport | 28,716 | 16,357 | - | - | Transported laws add work; zero sheds some |
| Two wrapper transports | 30,280 | 16,469 | - | - | Second layer adds little at zero |
| Compatible pair via named group | 458 | 465 | 4,782 | - | Regular group head closes early; `C exposed` = 28,017 |

The compatible-pair control uses fixed additive maps `u : X₀ → X₁` and `v : Y₀ → Y₁`, two additive-map components, and a commuting-square proof. Sum closure uses `v.map_add` and each component's square. Its costly exposed comparison includes two component comparisons and the square, so much of its increase is component enumeration. Its actual C and Z are cheap because the regular `group` application compares arguments before exposing either component. The named-head control behaves the same way: a forced constructor still costs 11,181 HB, but the declaration never asks for that forced comparison. The wrapper transports are genuine changes of carrier along the one-field `Wrap` representation; their projected zeros lose most of the second-layer increment. None of these isolated controls is counted as a stronger connected result.

### Declaration Route

Observer counts here are inclusive instrumented-kernel HB, not raw stock HB. The Four declaration reaches one expensive group comparison through an ordinary map/zero request:

```text
Tag 5,834 -> leftAP 5,806 -> MC.tensorObj 5,781
  -> UF.obj 5,739 -> U 5,671 -> InnerF.map 5,582
  -> Frag.mk 5,539 -> G.zero 5,410 -> PA.proj 5,381
  -> G.mk 5,355 -> add_assoc statement 1,366; interchange statement 1,925
```

The natural route is `Section -> middleObjects -> DiagramFamily.middle -> reverseFamily -> TwoStep.mk -> pair -> ZM.zero -> G.zero -> PA.proj -> RawPA.homGroup -> G.mk`. The natural Four `G.mk` costs 5,355 observer HB. The fast heads stop at the ordinary `leftDP` or `middleObjectsDef` application. The first missing comparison in both named controls is the group/outer-definition constructor that those regular heads avoid.

### Smallest Passing Source

The complete source below is exactly [Four.lean](amplify/Four.lean).

```lean
import Init

namespace Minimal

universe u

structure Tag {α : Sort u} (x : α) : Type where
  token : Unit

def pack {α : Sort u} (x : α) : Tag x := ⟨()⟩

class Good (C : Type) : Prop where
  ok : True

def Base (R : Type) : Type := R
def Envelope (R : Type) : Type := R
instance instGood (R : Type) : Good (Base R) := ⟨trivial⟩

structure SH where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  interchange : ∀ a b c d,
    add (add a b) (add c d) = add (add a c) (add b d)

structure Hom (X Y : SH) where
  toFun : X.Carrier → Y.Carrier
  map_zero : toFun X.zero = Y.zero
  map_add : ∀ x y, toFun (X.add x y) = Y.add (toFun x) (toFun y)

theorem Hom.ext {X Y : SH} {f g : Hom X Y} (h : f.toFun = g.toFun) : f = g := by
  cases f with
  | mk f hz ha =>
    cases g with
    | mk g gz ga =>
      cases h
      rfl

structure G (A : Type) where
  zero : A
  add : A → A → A
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  interchange : ∀ a b c d,
    add (add a b) (add c d) = add (add a c) (add b d)

class PA where
  homGroup : (X Y : SH) → G (Hom X Y)

def pointwise (X Y : SH) : G (Hom X Y) where
  zero := ⟨fun _ ↦ Y.zero, rfl, fun _ _ ↦ (Y.zero_add Y.zero).symm⟩
  add f g := ⟨fun x ↦ Y.add (f.toFun x) (g.toFun x), by
    rw [f.map_zero, g.map_zero, Y.zero_add], by
    intro x y
    rw [f.map_add, g.map_add]
    exact Y.interchange (f.toFun x) (f.toFun y) (g.toFun x) (g.toFun y)⟩
  zero_add := by
    intro f
    apply Hom.ext
    funext x
    exact Y.zero_add (f.toFun x)
  add_assoc := by
    intro f g h
    apply Hom.ext
    funext x
    exact Y.add_assoc (f.toFun x) (g.toFun x) (h.toFun x)
  add_comm := by
    intro f g
    apply Hom.ext
    funext x
    exact Y.add_comm (f.toFun x) (g.toFun x)
  interchange := by
    intro f g h i
    apply Hom.ext
    funext x
    exact Y.interchange (f.toFun x) (g.toFun x) (h.toFun x) (i.toFun x)

instance instPABuild [Good (Base (Envelope Nat))] : PA where
  homGroup := pointwise

def paEval : PA where
  homGroup X Y := {
    zero := ⟨fun _ ↦ Y.zero, rfl, fun _ _ ↦ (Y.zero_add Y.zero).symm⟩
    add f g := ⟨fun x ↦ Y.add (f.toFun x) (g.toFun x), by
      rw [f.map_zero, g.map_zero, Y.zero_add], by
      intro x y
      rw [f.map_add, g.map_add]
      exact Y.interchange (f.toFun x) (f.toFun y) (g.toFun x) (g.toFun y)⟩
    zero_add := by
      intro f
      apply Hom.ext
      funext x
      exact Y.zero_add (f.toFun x)
    add_assoc := by
      intro f g h
      apply Hom.ext
      funext x
      exact Y.add_assoc (f.toFun x) (g.toFun x) (h.toFun x)
    add_comm := by
      intro f g
      apply Hom.ext
      funext x
      exact Y.add_comm (f.toFun x) (g.toFun x)
    interchange := by
      intro f g h i
      apply Hom.ext
      funext x
      exact Y.interchange (f.toFun x) (g.toFun x) (h.toFun x) (i.toFun x)
  }

class ZM where
  zero : (X Y : SH) → Hom X Y

instance instZM [p : PA] : ZM where
  zero X Y := (p.homGroup X Y).zero

structure CH [ZM] where
  X : Nat → SH

structure Frag (X Y : SH) where
  f : Hom X Y
  law : f = (paEval.homGroup X Y).zero

structure InnerF [ZM] where
  map : (K L : CH) → Frag (K.X 0) (L.X 1)

abbrev innerF [ZM] : InnerF := {
  map := fun K L ↦ ⟨(paEval.homGroup (K.X 0) (L.X 1)).zero, rfl⟩
}

structure UF [ZM] where
  obj : CH × CH → SH
  map : (p q : CH × CH) → Frag (p.1.X 0) (q.2.X 1)

abbrev U [ZM] : UF := {
  obj := fun p ↦ p.1.X 0
  map := fun p q ↦ innerF.map p.1 q.2
}

noncomputable def transform [ZM] (v : UF) : UF :=
  Classical.choice ⟨v⟩

class MC [ZM] where
  tensorObj : CH → CH → SH

noncomputable def mc [ZM] : MC where
  tensorObj := fun K Y ↦ (transform U).obj (K, Y)

structure Outer [ZM] (K : CH) where
  obj : CH → SH

abbrev leftAP [ZM] [m : MC] (K : CH) : Outer K :=
  ⟨fun Y ↦ m.tensorObj K Y⟩

def leftDP [ZM] [m : MC] (K : CH) : Outer K :=
  ⟨fun Y ↦ m.tensorObj K Y⟩

noncomputable def slow (K : CH) : Tag (leftAP (m := mc) K) :=
  pack (leftAP (m := mc) K)

noncomputable def fast (K : CH) : Tag (leftDP (m := mc) K) :=
  pack (leftDP (m := mc) K)

#print axioms Minimal.slow
#print axioms Minimal.fast

end Minimal
```

### Build And Limits

From `repro/amplify/`:

```sh
LEAN_NUM_THREADS=1 timeout 3600 ~/.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o Four.olean Four.lean
LEAN_NUM_THREADS=1 timeout 3600 ~/.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o Rich.olean Rich.lean
LEAN_NUM_THREADS=1 timeout 3600 ~/.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o NaturalFour.olean NaturalFour.lean
LEAN_NUM_THREADS=1 timeout 3600 ~/.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o NaturalRich.olean NaturalRich.lean
LEAN_NUM_THREADS=1 timeout 3600 ~/.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o Calibration.olean Calibration.lean
(cd controls && for f in *.lean; do LEAN_NUM_THREADS=1 timeout 3600 ~/.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o "${f%.lean}.olean" "$f"; done)
LEAN_PATH=. LEAN_NUM_THREADS=1 timeout 3600 ~/.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o Compatible.olean Compatible.lean
LEAN_PATH=. LEAN_NUM_THREADS=1 timeout 3600 ~/.elan/bin/elan run leanprover/lean4:v4.33.1 lean -o TransportFour.olean TransportFour.lean
(cd harness && for f in *.lean; do LEAN_PATH=..:../controls LEAN_NUM_THREADS=1 timeout 3600 ~/.elan/bin/elan run leanprover/lean4:v4.33.1 lean "$f"; done)
```

The four primary files compile under the default heartbeat limit; no `maxHeartbeats` override is needed. Their fresh whole-file stock wall times were 0.40, 0.60, 0.50, and 0.60 seconds in the command order above. `#print axioms` reports `Classical.choice, Quot.sound` for the connected slow/fast declarations, and `propext, Quot.sound` for each natural section head; these are Lean standard axioms. No other axiom was added. Every published file is below 5 MB. This run used at most two simultaneous Lean processes, well below the process, memory, and disk limits.

### Step 2 Proposal

Freeze the eight-law additive-map algebra and start with 1, 2, 4, and 8 uses under one final conversion. Compare repeated endpoints with one-coordinate and two-coordinate varying endpoints, and count actual costly `G.mk` visits before extrapolating. The current single-use gap is 26,823 HB (`26,904 - 81`), so full retention would suggest about 373 distinct comparisons for 10M, roughly a 20 × 20 layout. A conservative provisional range is 400-800 live pairs; the pilot must measure the slope and sharing before selecting a size. This is a proposed size, not a Step 2 result or a hard target.
