import Init

set_option maxHeartbeats 0

namespace Minimal

universe u


structure SH where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

structure Hom (X Y : SH) where
  toFun : X.Carrier → Y.Carrier

def compose {X M Y : SH} (f : Hom X M) (g : Hom M Y) : Hom X Y :=
  ⟨fun x ↦ g.toFun (f.toFun x)⟩

structure G (A : Type) where
  zero : A
  add : A → A → A
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

class PA where
  homGroup : (X Y : SH) → G (Hom X Y)
  stable : ∀ (W X Y : SH) (f : Hom W X),
    compose f (homGroup X Y).zero = (homGroup W Y).zero

def pointwise (X Y : SH) : G (Hom X Y) where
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

def paEval : PA where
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
  stable := by intro W X Y f; rfl

def zerosOf (p : PA) (X Y : SH) : Hom X Y := (p.homGroup X Y).zero

class PointwiseZero (z : (X Y : SH) → Hom X Y) : Prop where
  eval_zero : ∀ (X Y : SH) (x : X.Carrier), (z X Y).toFun x = Y.zero

instance : PointwiseZero (zerosOf paEval) where
  eval_zero := by intro X Y x; rfl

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

instance instPABuild [StableZero (zerosOf paEval)] : PA where
  homGroup := paEval.homGroup
  stable := StableZero.precompose (z := zerosOf paEval)

class ZM where
  zero : (X Y : SH) → Hom X Y
  precompose : ∀ (W X Y : SH) (f : Hom W X), compose f (zero X Y) = zero W Y

instance instZM [p : PA] : ZM where
  zero X Y := (p.homGroup X Y).zero
  precompose := p.stable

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

structure TwoStep [ZM] (X M Y : SH) where
  first : Hom X M
  second : Hom M Y
  zero_composite : compose first second = ZM.zero X Y

def forward [ZM] (X Y : SH) : TwoStep X (product X Y) Y where
  first := ⟨fun x ↦ (x, (ZM.zero X Y).toFun x)⟩
  second := ⟨fun p ↦ p.2⟩
  zero_composite := rfl

def reverse [ZM] (X Y : SH) : TwoStep X (product Y X) Y where
  first := ⟨fun x ↦ ((ZM.zero X Y).toFun x, x)⟩
  second := ⟨fun p ↦ p.1⟩
  zero_composite := rfl

structure DiagramFamily [ZM] where
  middle : CH × CH → SH
  diagram : (p : CH × CH) → TwoStep (p.1.X 0) (middle p) (p.2.X 1)

abbrev U [ZM] : DiagramFamily := {
  middle := fun p ↦ product (p.1.X 0) (p.2.X 1)
  diagram := fun p ↦ {
    first := pair (identity (p.1.X 0)) (ZM.zero (p.1.X 0) (p.2.X 1))
    second := ⟨fun q ↦ q.2⟩
    zero_composite := rfl
  }
}

abbrev V [ZM] : DiagramFamily := {
  middle := fun p ↦ product (p.2.X 1) (p.1.X 0)
  diagram := fun p ↦ {
    first := pair (ZM.zero (p.1.X 0) (p.2.X 1)) (identity (p.1.X 0))
    second := ⟨fun q ↦ q.1⟩
    zero_composite := rfl
  }
}

def present [ZM] (reverseOrder : Bool) (forward reverse : DiagramFamily) : DiagramFamily :=
  if reverseOrder then reverse else forward

class MC [ZM] where
  tensorObj : CH → CH → SH

def mc [ZM] (reverseOrder : Bool) : MC where
  tensorObj := fun K Y ↦ (present reverseOrder U V).middle (K, Y)

structure Outer [ZM] (K : CH) where
  obj : CH → SH

structure Section [ZM] {K : CH} (T : Outer K) where
  value : ∀ Y : CH, (T.obj Y).Carrier

def zeroSection [ZM] {K : CH} (T : Outer K) : Section T :=
  ⟨fun Y ↦ (T.obj Y).zero⟩

abbrev leftAP [ZM] [m : MC] (K : CH) : Outer K :=
  ⟨fun Y ↦ m.tensorObj K Y⟩

def leftDP [ZM] [m : MC] (K : CH) : Outer K :=
  ⟨fun Y ↦ m.tensorObj K Y⟩

def slow (reverseOrder : Bool) (K : CH) : Section (leftAP (m := mc reverseOrder) K) :=
  zeroSection (leftAP (m := mc reverseOrder) K)

def fast (reverseOrder : Bool) (K : CH) : Section (leftDP (m := mc reverseOrder) K) :=
  zeroSection (leftDP (m := mc reverseOrder) K)

def slowForward (K : CH) : Section (leftAP (m := mc false) K) :=
  zeroSection (leftAP (m := mc false) K)

def slowReverse (K : CH) : Section (leftAP (m := mc true) K) :=
  zeroSection (leftAP (m := mc true) K)

def fastForward (K : CH) : Section (leftDP (m := mc false) K) :=
  zeroSection (leftDP (m := mc false) K)

def fastReverse (K : CH) : Section (leftDP (m := mc true) K) :=
  zeroSection (leftDP (m := mc true) K)

#print axioms Minimal.slow
#print axioms Minimal.fast

end Minimal
