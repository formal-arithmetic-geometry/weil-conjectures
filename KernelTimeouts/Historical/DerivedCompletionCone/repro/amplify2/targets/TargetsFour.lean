import Init

namespace ZeroDiagram

-- A pointed additive object, with the laws needed for pointwise maps.
structure SH where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  interchange : ∀ x y z w, add (add x y) (add z w) = add (add x z) (add y w)

-- Morphisms preserve the pointed additive structure.
structure Hom (X Y : SH) where
  toFun : X.Carrier → Y.Carrier
  map_zero : toFun X.zero = Y.zero
  map_add : ∀ x y, toFun (X.add x y) = Y.add (toFun x) (toFun y)

theorem Hom.ext {X Y : SH} {f g : Hom X Y} (h : f.toFun = g.toFun) : f = g := by
  cases f with
  | mk f hf ha =>
    cases g with
    | mk g hg ga =>
      cases h
      rfl

def compose {X M Y : SH} (f : Hom X M) (g : Hom M Y) : Hom X Y :=
  ⟨fun x ↦ g.toFun (f.toFun x), by rw [f.map_zero, g.map_zero],
    by intro x y; rw [f.map_add, g.map_add]⟩

-- An additive structure on a type of morphisms.
structure G (A : Type) where
  zero : A
  add : A → A → A
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  interchange : ∀ x y z w, add (add x y) (add z w) = add (add x z) (add y w)

-- Pointwise additive structures on all function spaces.
structure RawPA where
  homGroup : (X Y : SH) → G (Hom X Y)

-- The pointwise construction, kept visible in the field.
def paEval : RawPA where
  homGroup X Y := {
    zero := ⟨fun _ ↦ Y.zero, rfl,
      fun _ _ ↦ (Y.zero_add Y.zero).symm⟩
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
  zero_add := by
    intro ⟨a, b⟩
    simp [X.zero_add, Y.zero_add]
  add_assoc := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    simp [X.add_assoc, Y.add_assoc]
  add_comm := by
    intro ⟨a, b⟩ ⟨c, d⟩
    simp [X.add_comm, Y.add_comm]
  interchange := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ ⟨g, h⟩
    simp [X.interchange, Y.interchange]

def identity (X : SH) : Hom X X := ⟨id, rfl, by intro _ _; rfl⟩

def pair {X A B : SH} (f : Hom X A) (g : Hom X B) : Hom X (product A B) :=
  ⟨fun x ↦ (f.toFun x, g.toFun x), by
      change (f.toFun X.zero, g.toFun X.zero) = (A.zero, B.zero)
      rw [f.map_zero, g.map_zero], by
      intro x y
      change (f.toFun (X.add x y), g.toFun (X.add x y)) =
        (A.add (f.toFun x) (f.toFun y), B.add (g.toFun x) (g.toFun y))
      rw [f.map_add, g.map_add]⟩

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
    second := ⟨fun q ↦ q.2, rfl, by intro _ _; rfl⟩
    zero_composite := rfl }

-- The same diagram with the coordinates in the other order.
abbrev reverseFamily (Y : SH) [ZM Y] : DiagramFamily Y where
  middle K := product Y K.A
  diagram K := {
    first := pair (ZM.zero K.A) (identity K.A)
    second := ⟨fun q ↦ q.1, rfl, by intro _ _; rfl⟩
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
