import Init

set_option maxHeartbeats 0

namespace Repro4

universe u

structure Tag {α : Sort u} (x : α) : Type where
  token : Unit

def pack {α : Sort u} (x : α) : Tag x := ⟨()⟩

class Good (C : Type) : Prop where
  ok : True

def Base (R : Type) : Type := R
def Envelope (R : Type) : Type := R

instance instGoodBase (R : Type) : Good (Base R) := ⟨trivial⟩

structure SH where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

structure Hom (X Y : SH) where
  toFun : X.Carrier → Y.Carrier

def comp {X M Y : SH} (f : Hom X M) (g : Hom M Y) : Hom X Y :=
  ⟨fun x ↦ g.toFun (f.toFun x)⟩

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
  d : (i : Nat) → Hom (X i) (X (i+1))
  d_comp : ∀ i, comp (d i) (d (i+1)) = ZM.zero (X i) (X (i+2))

def naturalGroup (K L : CH) : Tag (paEval.homGroup (K.X 0) (L.X 1)) :=
  pack (paEval.homGroup (K.X 0) (L.X 1))

def naturalZero (K L : CH) : Tag ((paEval.homGroup (K.X 0) (L.X 1)).zero) :=
  pack ((paEval.homGroup (K.X 0) (L.X 1)).zero)

def naturalLaw (K : CH) :
    Tag (comp (K.d 0) (K.d 1) = ZM.zero (K.X 0) (K.X 2)) :=
  pack (comp (K.d 0) (K.d 1) = ZM.zero (K.X 0) (K.X 2))

def naturalLawEval (K : CH) :
    Tag (comp (K.d 0) (K.d 1) = (paEval.homGroup (K.X 0) (K.X 2)).zero) :=
  pack (comp (K.d 0) (K.d 1) = (paEval.homGroup (K.X 0) (K.X 2)).zero)

structure Frag (X Y : SH) where
  f : Hom X Y
  law : f = (paEval.homGroup X Y).zero

def naturalFrag (K L : CH) :
    Tag (show Frag (K.X 0) (L.X 1) from
      ⟨(paEval.homGroup (K.X 0) (L.X 1)).zero, rfl⟩) :=
  pack (show Frag (K.X 0) (L.X 1) from
    ⟨(paEval.homGroup (K.X 0) (L.X 1)).zero, rfl⟩)

structure InnerF [ZM] where
  map : (K L : CH) → Frag (K.X 0) (L.X 1)

abbrev innerF [ZM] : InnerF := {
  map := fun K L ↦ ⟨(paEval.homGroup (K.X 0) (L.X 1)).zero, rfl⟩
}

def naturalMap (K L : CH) : Tag (innerF.map K L) :=
  pack (innerF.map K L)

#print axioms Repro4.naturalGroup
#print axioms Repro4.naturalZero
#print axioms Repro4.naturalLaw
#print axioms Repro4.naturalLawEval
#print axioms Repro4.naturalFrag
#print axioms Repro4.naturalMap

end Repro4
