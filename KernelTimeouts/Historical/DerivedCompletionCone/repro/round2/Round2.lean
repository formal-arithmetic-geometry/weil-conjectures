import Init

set_option maxHeartbeats 0

namespace Repro2

structure Tag {α : Type} (x : α) : Type where
  token : Unit

def pack {α : Type} (x : α) : Tag x := ⟨()⟩

structure F (C : Type) where
  obj : C → C
  map : (x y : C) → Tag (obj x)

class MC (C : Type) where
  tensorObj : C → C → C
  whiskerLeft : (K X Y : C) → Tag (tensorObj K X)

structure Family (C : Type) where
  atObj : C → F C

def family {C : Type} (m : MC C) : Family C where
  atObj K := {
    obj := fun Y ↦ m.tensorObj K Y
    map := fun X Y ↦ m.whiskerLeft K X Y
  }

def proofA : True := True.intro
def proofB : True := (fun h : True ↦ h) True.intro

def mc (p : True) : MC Nat := by
  let _ := p
  exact {
    tensorObj := Nat.add
    whiskerLeft := fun K X _ ↦ pack (K + X)
  }

abbrev leftAP [m : MC Nat] (K : Nat) : F Nat := (family m).atObj K
def leftDP [m : MC Nat] (K : Nat) : F Nat := (family m).atObj K

abbrev leftAI [m : MC Nat] (K : Nat) : F Nat := {
  obj := fun Y ↦ m.tensorObj K Y
  map := fun X Y ↦ m.whiskerLeft K X Y
}

def leftDI [m : MC Nat] (K : Nat) : F Nat := {
  obj := fun Y ↦ m.tensorObj K Y
  map := fun X Y ↦ m.whiskerLeft K X Y
}

def demoAP (K : Nat) : Tag (@leftAP (mc proofA) K) :=
  pack (@leftAP (mc proofB) K)

def demoDP (K : Nat) : Tag (@leftDP (mc proofA) K) :=
  pack (@leftDP (mc proofB) K)

def demoAI (K : Nat) : Tag (@leftAI (mc proofA) K) :=
  pack (@leftAI (mc proofB) K)

def demoDI (K : Nat) : Tag (@leftDI (mc proofA) K) :=
  pack (@leftDI (mc proofB) K)

def demoAligned (K : Nat) : Tag (@leftAP (mc proofA) K) :=
  pack (@leftAP (mc proofA) K)

#print axioms Repro2.demoAP
#print axioms Repro2.demoDP
#print axioms Repro2.demoAI
#print axioms Repro2.demoDI
#print axioms Repro2.demoAligned

end Repro2
