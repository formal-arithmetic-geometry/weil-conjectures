import Init

namespace ZeroDiagram

-- A pointed additive object, with the laws needed for pointwise maps.
structure SH where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  neg_add : ∀ x y, neg (add x y) = add (neg x) (neg y)
  add_neg : ∀ x, add x (neg x) = zero
  neg_zero : neg zero = zero
  neg_neg : ∀ x, neg (neg x) = x
  interchange : ∀ x y z w, add (add x y) (add z w) = add (add x z) (add y w)

-- Morphisms preserve the pointed additive structure.
structure Hom (X Y : SH) where
  toFun : X.Carrier → Y.Carrier
  map_zero : toFun X.zero = Y.zero
  map_add : ∀ x y, toFun (X.add x y) = Y.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (X.neg x) = Y.neg (toFun x)

theorem Hom.ext {X Y : SH} {f g : Hom X Y} (h : f.toFun = g.toFun) : f = g := by
  cases f with
  | mk f hf ha hn =>
    cases g with
    | mk g hg ga gn =>
      cases h
      rfl

def compose {X M Y : SH} (f : Hom X M) (g : Hom M Y) : Hom X Y :=
  ⟨fun x ↦ g.toFun (f.toFun x), by rw [f.map_zero, g.map_zero],
    by intro x y; rw [f.map_add, g.map_add],
    by intro x; rw [f.map_neg, g.map_neg]⟩

-- An additive structure on a type of morphisms.
structure G (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  neg_add : ∀ x y, neg (add x y) = add (neg x) (neg y)
  add_neg : ∀ x, add x (neg x) = zero
  neg_neg : ∀ x, neg (neg x) = x
  interchange : ∀ x y z w, add (add x y) (add z w) = add (add x z) (add y w)

-- Pointwise additive structures on all function spaces.
structure RawPA where
  homGroup : (X Y : SH) → G (Hom X Y)

-- Such a structure together with stability of its zero maps.
class PA (i : Nat) where
  homGroup : (X Y : SH) → G (Hom X Y)
  stable : ∀ (W X Y : SH) (f : Hom W X),
    compose f (homGroup X Y).zero = (homGroup W Y).zero

-- The pointwise construction, kept visible in the field.
def paEval : RawPA where
  homGroup X Y := {
    zero := ⟨fun _ ↦ Y.zero, rfl,
      fun _ _ ↦ (Y.zero_add Y.zero).symm,
      fun _ ↦ Y.neg_zero.symm⟩
    add f g := ⟨fun x ↦ Y.add (f.toFun x) (g.toFun x), by
      rw [f.map_zero, g.map_zero, Y.add_zero], by
      intro x y
      rw [f.map_add, g.map_add]
      exact Y.interchange (f.toFun x) (f.toFun y) (g.toFun x) (g.toFun y), by
      intro x
      rw [f.map_neg, g.map_neg, Y.neg_add]⟩
    neg f := ⟨fun x ↦ Y.neg (f.toFun x), by
      rw [f.map_zero, Y.neg_zero], by
      intro x y
      rw [f.map_add, Y.neg_add], by
      intro x
      rw [f.map_neg]⟩
    zero_add := by
      intro f
      apply Hom.ext
      funext x
      exact Y.zero_add (f.toFun x)
    add_zero := by
      intro f
      apply Hom.ext
      funext x
      exact Y.add_zero (f.toFun x)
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
    neg_add := by
      intro f g
      apply Hom.ext
      funext x
      exact Y.neg_add (f.toFun x) (g.toFun x)
    add_neg := by
      intro f
      apply Hom.ext
      funext x
      exact Y.add_neg (f.toFun x)
    neg_neg := by
      intro f
      apply Hom.ext
      funext x
      exact Y.neg_neg (f.toFun x)
    interchange := by
      intro f g h i
      apply Hom.ext
      funext x
      exact Y.interchange (f.toFun x) (g.toFun x) (h.toFun x) (i.toFun x)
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
    apply Hom.ext
    funext x
    calc
      (z X Y).toFun (f.toFun x) = Y.zero := PointwiseZero.eval_zero X Y (f.toFun x)
      _ = (z W Y).toFun x := (PointwiseZero.eval_zero W Y x).symm

-- Build the stable pointwise structure from the proved stability theorem.
instance instPABuild {i : Nat} [StableZero (zerosOf paEval)] : PA i where
  homGroup := paEval.homGroup
  stable := StableZero.precompose (z := zerosOf paEval)

-- The zero-morphism interface used by diagrams.
class ZM (i : Nat) where
  zero : (X Y : SH) → Hom X Y
  precompose : ∀ (W X Y : SH) (f : Hom W X), compose f (zero X Y) = zero W Y

instance instZM {i : Nat} [p : PA i] : ZM i where
  zero X Y := (p.homGroup X Y).zero
  precompose := p.stable

-- A three-object chain whose two arrows have zero composite.
structure CH (i : Nat) [ZM i] where
  X : Nat → SH
  d0 : Hom (X 0) (X 1)
  d1 : Hom (X 1) (X 2)
  zero_composite : compose d0 d1 = ZM.zero i (X 0) (X 2)

theorem CH.precompose_zero {i : Nat} [ZM i] (K : CH i) (W : SH) (f : Hom W (K.X 0)) :
    compose (compose f K.d0) K.d1 = ZM.zero i W (K.X 2) := by
  calc
    compose (compose f K.d0) K.d1 = compose f (compose K.d0 K.d1) := rfl
    _ = compose f (ZM.zero i (K.X 0) (K.X 2)) := by rw [K.zero_composite]
    _ = ZM.zero i W (K.X 2) := ZM.precompose W (K.X 0) (K.X 2) f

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

-- A two-step diagram with zero composite.
structure TwoStep (i : Nat) [ZM i] (X M Y : SH) where
  first : Hom X M
  second : Hom M Y
  zero_composite : compose first second = ZM.zero i X Y

-- A family of diagrams indexed by their two endpoint chains.
structure DiagramFamily (i : Nat) [ZM i] where
  middle : CH i × CH i → SH
  diagram : (p : CH i × CH i) → TwoStep i (p.1.X 0) (middle p) (p.2.X 1)

-- Present the middle object as X times Y.
abbrev forwardFamily {i : Nat} [ZM i] : DiagramFamily i := {
  middle := fun p ↦ product (p.1.X 0) (p.2.X 1)
  diagram := fun p ↦ {
    first := pair (identity (p.1.X 0)) (ZM.zero i (p.1.X 0) (p.2.X 1))
    second := ⟨fun q ↦ q.2, rfl, by intro _ _; rfl, by intro _; rfl⟩
    zero_composite := rfl
  }
}

-- Present the same endpoint data with coordinates in the other order.
abbrev reverseFamily {i : Nat} [ZM i] : DiagramFamily i := {
  middle := fun p ↦ product (p.2.X 1) (p.1.X 0)
  diagram := fun p ↦ {
    first := pair (ZM.zero i (p.1.X 0) (p.2.X 1)) (identity (p.1.X 0))
    second := ⟨fun q ↦ q.1, rfl, by intro _ _; rfl, by intro _; rfl⟩
    zero_composite := rfl
  }
}

def present {i : Nat} [ZM i] (reverseOrder : Bool) (forward reverse : DiagramFamily i) : DiagramFamily i :=
  if reverseOrder then reverse else forward

-- Fix the left chain to obtain a family of middle objects.
structure Outer (i : Nat) [ZM i] where
  obj : CH i → SH

-- A section chooses an element of every middle object.
structure Section {i : Nat} [ZM i] (T : Outer i) where
  value : ∀ Y : CH i, (T.obj Y).Carrier

-- Every family of pointed objects has its canonical zero section.
def zeroSection {i : Nat} [ZM i] (T : Outer i) : Section T :=
  ⟨fun Y ↦ (T.obj Y).zero⟩

abbrev middlePair (i : Nat) [ZM i] (order : Bool) (K L : CH i) : Outer i :=
  ⟨fun _ ↦ (present (i := i) order forwardFamily reverseFamily).middle (K, L)⟩
def middlePairDef (i : Nat) [ZM i] (order : Bool) (K L : CH i) : Outer i :=
  ⟨fun _ ↦ (present (i := i) order forwardFamily reverseFamily).middle (K, L)⟩
def zeroSlow1 (order : Bool) (K L : ∀ i, CH i) : Section (middlePair 0 order (K 0) (L 0)) := (zeroSection (middlePair 0 order (K 0) (L 0)))
def zeroFast1 (order : Bool) (K L : ∀ i, CH i) : Section (middlePairDef 0 order (K 0) (L 0)) := (zeroSection (middlePairDef 0 order (K 0) (L 0)))
def zeroSlow2 (order : Bool) (K L : ∀ i, CH i) : Section (middlePair 0 order (K 0) (L 0)) × Section (middlePair 1 order (K 1) (L 1)) := (zeroSection (middlePair 0 order (K 0) (L 0)), zeroSection (middlePair 1 order (K 1) (L 1)))
def zeroFast2 (order : Bool) (K L : ∀ i, CH i) : Section (middlePairDef 0 order (K 0) (L 0)) × Section (middlePairDef 1 order (K 1) (L 1)) := (zeroSection (middlePairDef 0 order (K 0) (L 0)), zeroSection (middlePairDef 1 order (K 1) (L 1)))
def zeroSlow4 (order : Bool) (K L : ∀ i, CH i) : Section (middlePair 0 order (K 0) (L 0)) × Section (middlePair 1 order (K 1) (L 1)) × Section (middlePair 2 order (K 2) (L 2)) × Section (middlePair 3 order (K 3) (L 3)) := (zeroSection (middlePair 0 order (K 0) (L 0)), zeroSection (middlePair 1 order (K 1) (L 1)), zeroSection (middlePair 2 order (K 2) (L 2)), zeroSection (middlePair 3 order (K 3) (L 3)))
def zeroFast4 (order : Bool) (K L : ∀ i, CH i) : Section (middlePairDef 0 order (K 0) (L 0)) × Section (middlePairDef 1 order (K 1) (L 1)) × Section (middlePairDef 2 order (K 2) (L 2)) × Section (middlePairDef 3 order (K 3) (L 3)) := (zeroSection (middlePairDef 0 order (K 0) (L 0)), zeroSection (middlePairDef 1 order (K 1) (L 1)), zeroSection (middlePairDef 2 order (K 2) (L 2)), zeroSection (middlePairDef 3 order (K 3) (L 3)))
def zeroSlow8 (order : Bool) (K L : ∀ i, CH i) : Section (middlePair 0 order (K 0) (L 0)) × Section (middlePair 1 order (K 1) (L 1)) × Section (middlePair 2 order (K 2) (L 2)) × Section (middlePair 3 order (K 3) (L 3)) × Section (middlePair 4 order (K 4) (L 4)) × Section (middlePair 5 order (K 5) (L 5)) × Section (middlePair 6 order (K 6) (L 6)) × Section (middlePair 7 order (K 7) (L 7)) := (zeroSection (middlePair 0 order (K 0) (L 0)), zeroSection (middlePair 1 order (K 1) (L 1)), zeroSection (middlePair 2 order (K 2) (L 2)), zeroSection (middlePair 3 order (K 3) (L 3)), zeroSection (middlePair 4 order (K 4) (L 4)), zeroSection (middlePair 5 order (K 5) (L 5)), zeroSection (middlePair 6 order (K 6) (L 6)), zeroSection (middlePair 7 order (K 7) (L 7)))
def zeroFast8 (order : Bool) (K L : ∀ i, CH i) : Section (middlePairDef 0 order (K 0) (L 0)) × Section (middlePairDef 1 order (K 1) (L 1)) × Section (middlePairDef 2 order (K 2) (L 2)) × Section (middlePairDef 3 order (K 3) (L 3)) × Section (middlePairDef 4 order (K 4) (L 4)) × Section (middlePairDef 5 order (K 5) (L 5)) × Section (middlePairDef 6 order (K 6) (L 6)) × Section (middlePairDef 7 order (K 7) (L 7)) := (zeroSection (middlePairDef 0 order (K 0) (L 0)), zeroSection (middlePairDef 1 order (K 1) (L 1)), zeroSection (middlePairDef 2 order (K 2) (L 2)), zeroSection (middlePairDef 3 order (K 3) (L 3)), zeroSection (middlePairDef 4 order (K 4) (L 4)), zeroSection (middlePairDef 5 order (K 5) (L 5)), zeroSection (middlePairDef 6 order (K 6) (L 6)), zeroSection (middlePairDef 7 order (K 7) (L 7)))
#print axioms zeroSlow8
end ZeroDiagram
