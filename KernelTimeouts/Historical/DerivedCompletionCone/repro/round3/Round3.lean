import Init

set_option maxHeartbeats 0

namespace Repro3

universe u

structure Tag {α : Type u} (x : α) : Type where
  token : Unit

def pack {α : Type u} (x : α) : Tag x := ⟨()⟩

structure F (C : Type) where
  obj : C → C
  map : (x y : C) → Tag (obj x)

class Good (C : Type) : Prop where
  ok : True

def Base (R : Type) : Type := R
def Envelope (R : Type) : Type := R

instance instGoodBase (R : Type) : Good (Base R) := ⟨trivial⟩

class MC (C : Type) where
  tensorObj : C → C → C
  whiskerLeft : (K X Y : C) → Tag (tensorObj K X)

instance instMCNat [Good (Base (Envelope Nat))] : MC Nat where
  tensorObj := fun _ Y ↦ Y
  whiskerLeft := fun _ X _ ↦ pack X

structure Family (C : Type) where
  atObj : C → F C

def family {C : Type} (m : MC C) : Family C where
  atObj K := {
    obj := fun Y ↦ m.tensorObj K Y
    map := fun X Y ↦ m.whiskerLeft K X Y
  }

abbrev leftAP [m : MC Nat] (K : Nat) : F Nat := (family m).atObj K
def leftDP [m : MC Nat] (K : Nat) : F Nat := (family m).atObj K

def naturalAP (K : Nat) : Tag (leftAP K) := pack (leftAP K)
def naturalDP (K : Nat) : Tag (leftDP K) := pack (leftDP K)

structure SH where
  Carrier : Type

class PA where
  homCode : Nat

instance instPA [Good (Base (Envelope Nat))] : PA where
  homCode := 0

class ZM where
  zeroCode : Nat

instance instZM [PA] : ZM where
  zeroCode := PA.homCode

structure CH [ZM] where
  X : Nat → SH
  d : Nat → Nat

def projected (K : CH) : Tag (K.X 0) := pack (K.X 0)
def projectedPair (K L : CH) : Tag (K.X 0, L.X 1) :=
  pack (K.X 0, L.X 1)

class GoodTensor (C : Type) : Prop where
  ok : True

instance instGoodTensorBase (R : Type) : GoodTensor (Base R) := ⟨trivial⟩

class Tensor where
  obj : SH → SH → SH

instance instTensor [GoodTensor (Base (Envelope Nat))] : Tensor where
  obj := fun X _ ↦ X

def projectedTensor (K L : CH) : Tag (Tensor.obj (K.X 0) (L.X 1)) :=
  pack (Tensor.obj (K.X 0) (L.X 1))

def projectedTensorP1 [t : Tensor] (K L : CH) :
    Tag (Tensor.obj (K.X 0) (L.X 1)) :=
  pack (Tensor.obj (K.X 0) (L.X 1))

def projectedTensorP3 [z : ZM] (K L : CH) :
    Tag (Tensor.obj (K.X 0) (L.X 1)) :=
  pack (Tensor.obj (K.X 0) (L.X 1))

def projectedTensorAligned [z : ZM] [t : Tensor] (K L : CH) :
    Tag (Tensor.obj (K.X 0) (L.X 1)) :=
  pack (Tensor.obj (K.X 0) (L.X 1))

#print axioms Repro3.naturalAP
#print axioms Repro3.naturalDP
#print axioms Repro3.projected
#print axioms Repro3.projectedPair
#print axioms Repro3.projectedTensor
#print axioms Repro3.projectedTensorP1
#print axioms Repro3.projectedTensorP3
#print axioms Repro3.projectedTensorAligned

end Repro3
