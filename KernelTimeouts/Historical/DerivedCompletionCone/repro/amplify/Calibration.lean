import Init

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

abbrev transport8 {A : Type} (g : G8 A) : G8 (Wrap A) := {
  zero := ⟨g.zero⟩
  add := fun x y ↦ ⟨g.add x.val y.val⟩
  law0 := fun x ↦ congrArg Wrap.mk (g.law0 x.val)
  law1 := fun x y z ↦ congrArg Wrap.mk (g.law1 x.val y.val z.val)
  law2 := fun i x ↦ congrArg Wrap.mk (g.law2 i x.val)
  law3 := fun i x y z ↦ congrArg Wrap.mk (g.law3 i x.val y.val z.val)
  law4 := fun i x ↦ congrArg Wrap.mk (g.law4 i x.val)
  law5 := fun i x y z ↦ congrArg Wrap.mk (g.law5 i x.val y.val z.val)
  law6 := fun i x ↦ congrArg Wrap.mk (g.law6 i x.val)
  law7 := fun i x y z ↦ congrArg Wrap.mk (g.law7 i x.val y.val z.val)
}

abbrev transport12 {A : Type} (g : G12 A) : G12 (Wrap A) := {
  zero := ⟨g.zero⟩
  add := fun x y ↦ ⟨g.add x.val y.val⟩
  law0 := fun x ↦ congrArg Wrap.mk (g.law0 x.val)
  law1 := fun x y z ↦ congrArg Wrap.mk (g.law1 x.val y.val z.val)
  law2 := fun i x ↦ congrArg Wrap.mk (g.law2 i x.val)
  law3 := fun i x y z ↦ congrArg Wrap.mk (g.law3 i x.val y.val z.val)
  law4 := fun i x ↦ congrArg Wrap.mk (g.law4 i x.val)
  law5 := fun i x y z ↦ congrArg Wrap.mk (g.law5 i x.val y.val z.val)
  law6 := fun i x ↦ congrArg Wrap.mk (g.law6 i x.val)
  law7 := fun i x y z ↦ congrArg Wrap.mk (g.law7 i x.val y.val z.val)
  law8 := fun i x ↦ congrArg Wrap.mk (g.law8 i x.val)
  law9 := fun i x y z ↦ congrArg Wrap.mk (g.law9 i x.val y.val z.val)
  law10 := fun i x ↦ congrArg Wrap.mk (g.law10 i x.val)
  law11 := fun i x y z ↦ congrArg Wrap.mk (g.law11 i x.val y.val z.val)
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
def g8T1A := transport8 (pa8.homGroup (endpoint proofA natSH) natSH)
def g8T1B := transport8 (pa8.homGroup (endpoint proofB natSH) natSH)
def g8T2A := transport8 (transport8 (pa8.homGroup (endpoint proofA natSH) natSH))
def g8T2B := transport8 (transport8 (pa8.homGroup (endpoint proofB natSH) natSH))
def g12T1A := transport12 (pa12.homGroup (endpoint proofA natSH) natSH)
def g12T1B := transport12 (pa12.homGroup (endpoint proofB natSH) natSH)
def g12T2A := transport12 (transport12 (pa12.homGroup (endpoint proofA natSH) natSH))
def g12T2B := transport12 (transport12 (pa12.homGroup (endpoint proofB natSH) natSH))
def z8A := g8A.zero
def z8B := g8B.zero
def z2A := g2A.zero
def z2B := g2B.zero
def z2T1A := g2T1A.zero
def z2T1B := g2T1B.zero
def z2T2A := g2T2A.zero
def z2T2B := g2T2B.zero
def z12A := g12A.zero
def z12B := g12B.zero
def z8T1A := g8T1A.zero
def z8T1B := g8T1B.zero
def z8T2A := g8T2A.zero
def z8T2B := g8T2B.zero
def z12T1A := g12T1A.zero
def z12T1B := g12T1B.zero
def z12T2A := g12T2A.zero
def z12T2B := g12T2B.zero

#print axioms Scale.g2A
#print axioms Scale.g4A
#print axioms Scale.g8A
#print axioms Scale.g12A
#print axioms Scale.g2T1A
#print axioms Scale.g2T2A

end Scale
