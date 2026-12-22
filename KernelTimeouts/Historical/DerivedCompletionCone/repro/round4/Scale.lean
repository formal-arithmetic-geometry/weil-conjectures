import Init

set_option maxHeartbeats 0

namespace Scale

structure SH where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

structure Hom (X Y : SH) where
  toFun : X.Carrier → Y.Carrier

structure G2 (A : Type) where
  zero : A
  add : A → A → A
  law0 : ∀ x, add zero x = x
  law1 : ∀ x y z, add (add x y) z = add x (add y z)

structure G4 (A : Type) extends G2 A where
  law2 : ∀ (_ : Fin 2) (x : A), add zero x = x
  law3 : ∀ (_ : Fin 3) (x y z : A), add (add x y) z = add x (add y z)

structure G8 (A : Type) extends G4 A where
  law4 : ∀ (_ : Fin 4) (x : A), add zero x = x
  law5 : ∀ (_ : Fin 5) (x y z : A), add (add x y) z = add x (add y z)
  law6 : ∀ (_ : Fin 6) (x : A), add zero x = x
  law7 : ∀ (_ : Fin 7) (x y z : A), add (add x y) z = add x (add y z)

structure G12 (A : Type) extends G8 A where
  law8 : ∀ (_ : Fin 8) (x : A), add zero x = x
  law9 : ∀ (_ : Fin 9) (x y z : A), add (add x y) z = add x (add y z)
  law10 : ∀ (_ : Fin 10) (x : A), add zero x = x
  law11 : ∀ (_ : Fin 11) (x y z : A), add (add x y) z = add x (add y z)

structure PA2 where
  homGroup : (X Y : SH) → G2 (Hom X Y)

structure PA4 where
  homGroup : (X Y : SH) → G4 (Hom X Y)

structure PA8 where
  homGroup : (X Y : SH) → G8 (Hom X Y)

structure PA12 where
  homGroup : (X Y : SH) → G12 (Hom X Y)

def pa2 : PA2 where
  homGroup X Y := {
    zero := ⟨fun _ ↦ Y.zero⟩
    add f g := ⟨fun x ↦ Y.add (f.toFun x) (g.toFun x)⟩
    law0 := by
      intro f
      cases f with
      | mk f =>
        congr 1
        funext x
        exact Y.zero_add (f x)
    law1 := by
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

def pa4 : PA4 where
  homGroup X Y := {
    zero := ⟨fun _ ↦ Y.zero⟩
    add f g := ⟨fun x ↦ Y.add (f.toFun x) (g.toFun x)⟩
    law0 := by
      intro f
      cases f with
      | mk f =>
        congr 1
        funext x
        exact Y.zero_add (f x)
    law1 := by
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
    law2 := by
      intro _ f
      cases f with
      | mk f =>
        congr 1
        funext x
        exact Y.zero_add (f x)
    law3 := by
      intro _ f g h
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

def pa8 : PA8 where
  homGroup X Y := {
    toG4 := pa4.homGroup X Y
    law4 := fun _ f ↦ (pa4.homGroup X Y).law0 f
    law5 := fun _ f g h ↦ (pa4.homGroup X Y).law1 f g h
    law6 := fun _ f ↦ (pa4.homGroup X Y).law0 f
    law7 := fun _ f g h ↦ (pa4.homGroup X Y).law1 f g h
  }

def pa12 : PA12 where
  homGroup X Y := {
    toG8 := pa8.homGroup X Y
    law8 := fun _ f ↦ (pa8.homGroup X Y).law0 f
    law9 := fun _ f g h ↦ (pa8.homGroup X Y).law1 f g h
    law10 := fun _ f ↦ (pa8.homGroup X Y).law0 f
    law11 := fun _ f g h ↦ (pa8.homGroup X Y).law1 f g h
  }

structure Wrap (A : Type) where
  val : A

abbrev transport {A : Type} (g : G2 A) : G2 (Wrap A) := {
  zero := ⟨g.zero⟩
  add := fun x y ↦ ⟨g.add x.val y.val⟩
  law0 := by
    intro x
    cases x with
    | mk x =>
      congr 1
      exact g.law0 x
  law1 := by
    intro x y z
    cases x with
    | mk x =>
      cases y with
      | mk y =>
        cases z with
        | mk z =>
          congr 1
          exact g.law1 x y z
}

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

def g2A := pa2.homGroup (endpoint proofA natSH) natSH
def g2B := pa2.homGroup (endpoint proofB natSH) natSH
def g4A := pa4.homGroup (endpoint proofA natSH) natSH
def g4B := pa4.homGroup (endpoint proofB natSH) natSH
def g8A := pa8.homGroup (endpoint proofA natSH) natSH
def g8B := pa8.homGroup (endpoint proofB natSH) natSH
def g12A := pa12.homGroup (endpoint proofA natSH) natSH
def g12B := pa12.homGroup (endpoint proofB natSH) natSH
def g2T1A := transport (pa2.homGroup (endpoint proofA natSH) natSH)
def g2T1B := transport (pa2.homGroup (endpoint proofB natSH) natSH)
def g2T2A := transport (transport (pa2.homGroup (endpoint proofA natSH) natSH))
def g2T2B := transport (transport (pa2.homGroup (endpoint proofB natSH) natSH))

#print axioms Scale.g2A
#print axioms Scale.g4A
#print axioms Scale.g8A
#print axioms Scale.g12A
#print axioms Scale.g2T1A
#print axioms Scale.g2T2A

end Scale
