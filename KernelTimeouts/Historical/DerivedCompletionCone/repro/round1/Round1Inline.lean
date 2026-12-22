import Init

set_option maxHeartbeats 0

namespace Repro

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

structure PA where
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
def paBuild (p : True) : PA := by
  let _ := p
  exact ⟨pointwise⟩

def natSH : SH where
  Carrier := Nat
  zero := 0
  add := Nat.add
  zero_add := Nat.zero_add
  add_assoc := Nat.add_assoc

def proofA : True := True.intro
def proofB : True := (fun h : True ↦ h) True.intro

def endpoint (p : True) (X : SH) : SH := by
  let _ := p
  exact X

def endpointAltA (p : True) (X : SH) : SH := by
  let _ := p
  exact X

def endpointAltB (p : True) (X : SH) : SH := by
  let _ := p
  exact X

def groupA : G (Hom (endpoint proofA natSH) natSH) :=
  paEval.homGroup (endpoint proofA natSH) natSH

def groupB : G (Hom (endpoint proofB natSH) natSH) :=
  paEval.homGroup (endpoint proofB natSH) natSH

def receiverA : G (Hom natSH natSH) :=
  (paBuild proofA).homGroup natSH natSH

def receiverB : G (Hom natSH natSH) :=
  (paBuild proofB).homGroup natSH natSH

def combinedA : G (Hom (endpoint proofA natSH) natSH) :=
  (paBuild proofA).homGroup (endpoint proofA natSH) natSH

def combinedB : G (Hom (endpoint proofB natSH) natSH) :=
  (paBuild proofB).homGroup (endpoint proofB natSH) natSH

def alternateA : G (Hom (endpointAltA proofA natSH) natSH) :=
  paEval.homGroup (endpointAltA proofA natSH) natSH

def alternateB : G (Hom (endpointAltB proofB natSH) natSH) :=
  paEval.homGroup (endpointAltB proofB natSH) natSH

#print axioms Repro.groupA
#print axioms Repro.groupB
#print axioms Repro.receiverA
#print axioms Repro.receiverB
#print axioms Repro.combinedA
#print axioms Repro.combinedB
#print axioms Repro.alternateA
#print axioms Repro.alternateB

end Repro
