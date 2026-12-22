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

class PA where
  homGroup : (X Y : SH) → G (Hom X Y)

def paEval : PA where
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

def pointwise (X Y : SH) : G (Hom X Y) where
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

instance instPABuild [Good (Base (Envelope Nat))] : PA where
  homGroup := pointwise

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
