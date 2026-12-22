import Init

set_option maxHeartbeats 0

namespace Minimal

universe u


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

structure Hom (X Y : SH) where
  toFun : X.Carrier → Y.Carrier

structure G (A : Type) where
  zero : A
  add : A → A → A
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

class PA where
  homGroup : (X Y : SH) → G (Hom X Y)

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

instance instPABuild [Good (Base (Envelope Nat))] : PA where
  homGroup := pointwise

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

structure Section [ZM] {K : CH} (T : Outer K) where
  value : ∀ Y : CH, (T.obj Y).Carrier

def zeroSection [ZM] {K : CH} (T : Outer K) : Section T :=
  ⟨fun Y ↦ (T.obj Y).zero⟩

abbrev leftAP [ZM] [m : MC] (K : CH) : Outer K :=
  ⟨fun Y ↦ m.tensorObj K Y⟩

def leftDP [ZM] [m : MC] (K : CH) : Outer K :=
  ⟨fun Y ↦ m.tensorObj K Y⟩

noncomputable def slow (K : CH) : Section (leftAP (m := mc) K) :=
  zeroSection (leftAP (m := mc) K)

noncomputable def fast (K : CH) : Section (leftDP (m := mc) K) :=
  zeroSection (leftDP (m := mc) K)

#print axioms Minimal.slow
#print axioms Minimal.fast

end Minimal
